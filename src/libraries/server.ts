/**
 * @author Eltik. Credit to CORS proxy by Rob Wu.
 * @description Proxies m3u8 files.
 * @license MIT
 */

import dotenv from "dotenv";
dotenv.config();

import httpProxy from "http-proxy";
import https from "node:https";
import http, { Server } from "node:http";
import net from "node:net";
import url from "node:url";
import { getProxyForUrl } from "proxy-from-env";
import { readFileSync, mkdtempSync, rmdirSync, unlinkSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { execFile } from "node:child_process";
import { Readable } from "node:stream";
import { promisify } from "node:util";
import colors from "colors";
import axios from "axios";
import { XMLParser, XMLBuilder } from "fast-xml-parser";
import crypto from "node:crypto";
import zlib from "node:zlib";

function withCORS(headers, request) {
    headers["access-control-allow-origin"] = "*";
    const corsMaxAge = request.corsAnywhereRequestState.corsMaxAge;
    if (request.method === "OPTIONS" && corsMaxAge) {
        headers["access-control-max-age"] = corsMaxAge;
    }
    if (request.headers["access-control-request-method"]) {
        headers["access-control-allow-methods"] = request.headers["access-control-request-method"];
        delete request.headers["access-control-request-method"];
    }
    if (request.headers["access-control-request-headers"]) {
        headers["access-control-allow-headers"] = request.headers["access-control-request-headers"];
        delete request.headers["access-control-request-headers"];
    }

    headers["access-control-expose-headers"] = Object.keys(headers).join(",");

    return headers;
}

function proxyRequest(req, res, proxy) {
    const location = req.corsAnywhereRequestState.location;
    req.url = location.path;

    const proxyOptions = {
        changeOrigin: false,
        prependPath: false,
        target: location,
        headers: {
            host: location.host,
        },
        // HACK: Get hold of the proxyReq object, because we need it later.
        // https://github.com/nodejitsu/node-http-proxy/blob/v1.11.1/lib/http-proxy/passes/web-incoming.js#L144
        buffer: {
            pipe: function (proxyReq) {
                const proxyReqOn = proxyReq.on;
                // Intercepts the handler that connects proxyRes to res.
                // https://github.com/nodejitsu/node-http-proxy/blob/v1.11.1/lib/http-proxy/passes/web-incoming.js#L146-L158
                proxyReq.on = function (eventName, listener) {
                    if (eventName !== "response") {
                        return proxyReqOn.call(this, eventName, listener);
                    }
                    return proxyReqOn.call(this, "response", function (proxyRes) {
                        if (onProxyResponse(proxy, proxyReq, proxyRes, req, res)) {
                            try {
                                listener(proxyRes);
                            } catch (err) {
                                // Wrap in try-catch because an error could occur:
                                // "RangeError: Invalid status code: 0"
                                // https://github.com/Rob--W/cors-anywhere/issues/95
                                // https://github.com/nodejitsu/node-http-proxy/issues/1080

                                // Forward error (will ultimately emit the 'error' event on our proxy object):
                                // https://github.com/nodejitsu/node-http-proxy/blob/v1.11.1/lib/http-proxy/passes/web-incoming.js#L134
                                proxyReq.emit("error", err);
                            }
                        }
                    });
                };
                return req.pipe(proxyReq);
            },
        },
    };

    const proxyThroughUrl = req.corsAnywhereRequestState.getProxyForUrl(location.href);
    if (proxyThroughUrl) {
        proxyOptions.target = proxyThroughUrl;
        (proxyOptions as any).toProxy = true;
        // If a proxy URL was set, req.url must be an absolute URL. Then the request will not be sent
        // directly to the proxied URL, but through another proxy.
        req.url = location.href;
    }

    // Start proxying the request
    try {
        proxy.web(req, res, proxyOptions);
    } catch (err) {
        console.error(err);
        console.log(proxy);
        //proxy.emit('error', err, req, res);
    }
}

function onProxyResponse(proxy, proxyReq, proxyRes, req, res) {
    const requestState = req.corsAnywhereRequestState;

    const statusCode = proxyRes.statusCode;

    if (!requestState.redirectCount_) {
        res.setHeader("x-request-url", requestState.location.href);
    }
    // Handle redirects
    if (statusCode === 301 || statusCode === 302 || statusCode === 303 || statusCode === 307 || statusCode === 308) {
        let locationHeader = proxyRes.headers.location;
        let parsedLocation;
        if (locationHeader) {
            locationHeader = url.resolve(requestState.location.href, locationHeader);
            parsedLocation = parseURL(locationHeader);
        }
        if (parsedLocation) {
            if (statusCode === 301 || statusCode === 302 || statusCode === 303) {
                // Exclude 307 & 308, because they are rare, and require preserving the method + request body
                requestState.redirectCount_ = requestState.redirectCount_ + 1 || 1;
                if (requestState.redirectCount_ <= requestState.maxRedirects) {
                    // Handle redirects within the server, because some clients (e.g. Android Stock Browser)
                    // cancel redirects.
                    // Set header for debugging purposes. Do not try to parse it!
                    res.setHeader("X-CORS-Redirect-" + requestState.redirectCount_, statusCode + " " + locationHeader);

                    req.method = "GET";
                    req.headers["content-length"] = "0";
                    delete req.headers["content-type"];
                    requestState.location = parsedLocation;

                    // Remove all listeners (=reset events to initial state)
                    req.removeAllListeners();

                    // Remove the error listener so that the ECONNRESET "error" that
                    // may occur after aborting a request does not propagate to res.
                    // https://github.com/nodejitsu/node-http-proxy/blob/v1.11.1/lib/http-proxy/passes/web-incoming.js#L134
                    proxyReq.removeAllListeners("error");
                    proxyReq.once("error", function catchAndIgnoreError() {});
                    proxyReq.abort();

                    // Initiate a new proxy request.
                    proxyRequest(req, res, proxy);
                    return false;
                }
            }
            proxyRes.headers.location = requestState.proxyBaseUrl + "/" + locationHeader;
        }
    }

    // Strip cookies
    delete proxyRes.headers["set-cookie"];
    delete proxyRes.headers["set-cookie2"];

    proxyRes.headers["x-final-url"] = requestState.location.href;
    withCORS(proxyRes.headers, req);
    return true;
}

function parseURL(req_url) {
    const match = req_url.match(/^(?:(https?:)?\/\/)?(([^\/?]+?)(?::(\d{0,5})(?=[\/?]|$))?)([\/?][\S\s]*|$)/i);
    //                              ^^^^^^^          ^^^^^^^^      ^^^^^^^                ^^^^^^^^^^^^
    //                            1:protocol       3:hostname     4:port                 5:path + query string
    //                                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    //                                            2:host
    if (!match) {
        return null;
    }
    if (!match[1]) {
        if (/^https?:/i.test(req_url)) {
            // The pattern at top could mistakenly parse "http:///" as host="http:" and path=///.
            return null;
        }
        // Scheme is omitted.
        if (req_url.lastIndexOf("//", 0) === -1) {
            // "//" is omitted.
            req_url = "//" + req_url;
        }
        req_url = (match[4] === "443" ? "https:" : "http:") + req_url;
    }
    const parsed = url.parse(req_url);
    if (!parsed.hostname) {
        // "http://:1/" and "http:/notenoughslashes" could end up here.
        return null;
    }
    return parsed;
}

function getHandler(options, proxy) {
    const corsAnywhere = {
        handleInitialRequest: null, // Function that may handle the request instead, by returning a truthy value.
        getProxyForUrl: getProxyForUrl, // Function that specifies the proxy to use
        maxRedirects: 5, // Maximum number of redirects to be followed.
        originBlacklist: [], // Requests from these origins will be blocked.
        originWhitelist: [], // If non-empty, requests not from an origin in this list will be blocked.
        checkRateLimit: null, // Function that may enforce a rate-limit by returning a non-empty string.
        redirectSameOrigin: false, // Redirect the client to the requested URL for same-origin requests.
        requireHeader: null, // Require a header to be set?
        removeHeaders: [], // Strip these request headers.
        setHeaders: {}, // Set these request headers.
        corsMaxAge: 0, // If set, an Access-Control-Max-Age header with this value (in seconds) will be added.
    };

    Object.keys(corsAnywhere).forEach(function (option) {
        if (Object.prototype.hasOwnProperty.call(options, option)) {
            corsAnywhere[option] = options[option];
        }
    });

    // Convert corsAnywhere.requireHeader to an array of lowercase header names, or null.
    if (corsAnywhere.requireHeader) {
        if (typeof corsAnywhere.requireHeader === "string") {
            (corsAnywhere as any).requireHeader = [(corsAnywhere as any).requireHeader.toLowerCase()];
        } else if (!Array.isArray(corsAnywhere.requireHeader) || (corsAnywhere as any).requireHeader.length === 0) {
            corsAnywhere.requireHeader = null;
        } else {
            corsAnywhere.requireHeader = (corsAnywhere.requireHeader as any).map(function (headerName) {
                return headerName.toLowerCase();
            });
        }
    }
    const hasRequiredHeaders = function (headers) {
        return (
            !corsAnywhere.requireHeader ||
            (corsAnywhere.requireHeader as any).some(function (headerName) {
                return Object.hasOwnProperty.call(headers, headerName);
            })
        );
    };

    return function (req, res) {
        req.corsAnywhereRequestState = {
            getProxyForUrl: corsAnywhere.getProxyForUrl,
            maxRedirects: corsAnywhere.maxRedirects,
            corsMaxAge: corsAnywhere.corsMaxAge,
        };

        const cors_headers = withCORS({}, req);
        if (req.method === "OPTIONS") {
            // Pre-flight request. Reply successfully:
            res.writeHead(200, cors_headers);
            res.end();
            return;
        }

        const location = parseURL(req.url.slice(1));

        if (corsAnywhere.handleInitialRequest && (corsAnywhere as any).handleInitialRequest(req, res, location)) {
            return;
        }

        if (!location) {
            // Special case http:/notenoughslashes, because new users of the library frequently make the
            // mistake of putting this application behind a server/router that normalizes the URL.
            // See https://github.com/Rob--W/cors-anywhere/issues/238#issuecomment-629638853
            if (/^\/https?:\/[^/]/i.test(req.url)) {
                res.writeHead(400, "Missing slash", cors_headers);
                res.end("The URL is invalid: two slashes are needed after the http(s):.");
                return;
            }
            // Invalid API call. Show how to correctly use the API
            res.end(readFileSync(join(__dirname, "../index.html")));
            return;
        }

        if (location.host === "iscorsneeded") {
            // Is CORS needed? This path is provided so that API consumers can test whether it's necessary
            // to use CORS. The server's reply is always No, because if they can read it, then CORS headers
            // are not necessary.
            res.writeHead(200, { "Content-Type": "text/plain" });
            res.end("no");
            return;
        }

        if ((Number(location.port) ?? 0) > 65535) {
            // Port is higher than 65535
            res.writeHead(400, "Invalid port", cors_headers);
            res.end("Port number too large: " + location.port);
            return;
        }

        function isValidHostName(hostname) {
            const regexp =
                /\.(?:AAA|AARP|ABARTH|ABB|ABBOTT|ABBVIE|ABC|ABLE|ABOGADO|ABUDHABI|AC|ACADEMY|ACCENTURE|ACCOUNTANT|ACCOUNTANTS|ACO|ACTOR|AD|ADAC|ADS|ADULT|AE|AEG|AERO|AETNA|AF|AFAMILYCOMPANY|AFL|AFRICA|AG|AGAKHAN|AGENCY|AI|AIG|AIRBUS|AIRFORCE|AIRTEL|AKDN|AL|ALFAROMEO|ALIBABA|ALIPAY|ALLFINANZ|ALLSTATE|ALLY|ALSACE|ALSTOM|AM|AMAZON|AMERICANEXPRESS|AMERICANFAMILY|AMEX|AMFAM|AMICA|AMSTERDAM|ANALYTICS|ANDROID|ANQUAN|ANZ|AO|AOL|APARTMENTS|APP|APPLE|AQ|AQUARELLE|AR|ARAB|ARAMCO|ARCHI|ARMY|ARPA|ART|ARTE|AS|ASDA|ASIA|ASSOCIATES|AT|ATHLETA|ATTORNEY|AU|AUCTION|AUDI|AUDIBLE|AUDIO|AUSPOST|AUTHOR|AUTO|AUTOS|AVIANCA|AW|AWS|AX|AXA|AZ|AZURE|BA|BABY|BAIDU|BANAMEX|BANANAREPUBLIC|BAND|BANK|BAR|BARCELONA|BARCLAYCARD|BARCLAYS|BAREFOOT|BARGAINS|BASEBALL|BASKETBALL|BAUHAUS|BAYERN|BB|BBC|BBT|BBVA|BCG|BCN|BD|BE|BEATS|BEAUTY|BEER|BENTLEY|BERLIN|BEST|BESTBUY|BET|BF|BG|BH|BHARTI|BI|BIBLE|BID|BIKE|BING|BINGO|BIO|BIZ|BJ|BLACK|BLACKFRIDAY|BLOCKBUSTER|BLOG|BLOOMBERG|BLUE|BM|BMS|BMW|BN|BNPPARIBAS|BO|BOATS|BOEHRINGER|BOFA|BOM|BOND|BOO|BOOK|BOOKING|BOSCH|BOSTIK|BOSTON|BOT|BOUTIQUE|BOX|BR|BRADESCO|BRIDGESTONE|BROADWAY|BROKER|BROTHER|BRUSSELS|BS|BT|BUDAPEST|BUGATTI|BUILD|BUILDERS|BUSINESS|BUY|BUZZ|BV|BW|BY|BZ|BZH|CA|CAB|CAFE|CAL|CALL|CALVINKLEIN|CAM|CAMERA|CAMP|CANCERRESEARCH|CANON|CAPETOWN|CAPITAL|CAPITALONE|CAR|CARAVAN|CARDS|CARE|CAREER|CAREERS|CARS|CASA|CASE|CASH|CASINO|CAT|CATERING|CATHOLIC|CBA|CBN|CBRE|CBS|CC|CD|CENTER|CEO|CERN|CF|CFA|CFD|CG|CH|CHANEL|CHANNEL|CHARITY|CHASE|CHAT|CHEAP|CHINTAI|CHRISTMAS|CHROME|CHURCH|CI|CIPRIANI|CIRCLE|CISCO|CITADEL|CITI|CITIC|CITY|CITYEATS|CK|CL|CLAIMS|CLEANING|CLICK|CLINIC|CLINIQUE|CLOTHING|CLOUD|CLUB|CLUBMED|CM|CN|CO|COACH|CODES|COFFEE|COLLEGE|COLOGNE|COM|COMCAST|COMMBANK|COMMUNITY|COMPANY|COMPARE|COMPUTER|COMSEC|CONDOS|CONSTRUCTION|CONSULTING|CONTACT|CONTRACTORS|COOKING|COOKINGCHANNEL|COOL|COOP|CORSICA|COUNTRY|COUPON|COUPONS|COURSES|CPA|CR|CREDIT|CREDITCARD|CREDITUNION|CRICKET|CROWN|CRS|CRUISE|CRUISES|CSC|CU|CUISINELLA|CV|CW|CX|CY|CYMRU|CYOU|CZ|DABUR|DAD|DANCE|DATA|DATE|DATING|DATSUN|DAY|DCLK|DDS|DE|DEAL|DEALER|DEALS|DEGREE|DELIVERY|DELL|DELOITTE|DELTA|DEMOCRAT|DENTAL|DENTIST|DESI|DESIGN|DEV|DHL|DIAMONDS|DIET|DIGITAL|DIRECT|DIRECTORY|DISCOUNT|DISCOVER|DISH|DIY|DJ|DK|DM|DNP|DO|DOCS|DOCTOR|DOG|DOMAINS|DOT|DOWNLOAD|DRIVE|DTV|DUBAI|DUCK|DUNLOP|DUPONT|DURBAN|DVAG|DVR|DZ|EARTH|EAT|EC|ECO|EDEKA|EDU|EDUCATION|EE|EG|EMAIL|EMERCK|ENERGY|ENGINEER|ENGINEERING|ENTERPRISES|EPSON|EQUIPMENT|ER|ERICSSON|ERNI|ES|ESQ|ESTATE|ET|ETISALAT|EU|EUROVISION|EUS|EVENTS|EXCHANGE|EXPERT|EXPOSED|EXPRESS|EXTRASPACE|FAGE|FAIL|FAIRWINDS|FAITH|FAMILY|FAN|FANS|FARM|FARMERS|FASHION|FAST|FEDEX|FEEDBACK|FERRARI|FERRERO|FI|FIAT|FIDELITY|FIDO|FILM|FINAL|FINANCE|FINANCIAL|FIRE|FIRESTONE|FIRMDALE|FISH|FISHING|FIT|FITNESS|FJ|FK|FLICKR|FLIGHTS|FLIR|FLORIST|FLOWERS|FLY|FM|FO|FOO|FOOD|FOODNETWORK|FOOTBALL|FORD|FOREX|FORSALE|FORUM|FOUNDATION|FOX|FR|FREE|FRESENIUS|FRL|FROGANS|FRONTDOOR|FRONTIER|FTR|FUJITSU|FUJIXEROX|FUN|FUND|FURNITURE|FUTBOL|FYI|GA|GAL|GALLERY|GALLO|GALLUP|GAME|GAMES|GAP|GARDEN|GAY|GB|GBIZ|GD|GDN|GE|GEA|GENT|GENTING|GEORGE|GF|GG|GGEE|GH|GI|GIFT|GIFTS|GIVES|GIVING|GL|GLADE|GLASS|GLE|GLOBAL|GLOBO|GM|GMAIL|GMBH|GMO|GMX|GN|GODADDY|GOLD|GOLDPOINT|GOLF|GOO|GOODYEAR|GOOG|GOOGLE|GOP|GOT|GOV|GP|GQ|GR|GRAINGER|GRAPHICS|GRATIS|GREEN|GRIPE|GROCERY|GROUP|GS|GT|GU|GUARDIAN|GUCCI|GUGE|GUIDE|GUITARS|GURU|GW|GY|HAIR|HAMBURG|HANGOUT|HAUS|HBO|HDFC|HDFCBANK|HEALTH|HEALTHCARE|HELP|HELSINKI|HERE|HERMES|HGTV|HIPHOP|HISAMITSU|HITACHI|HIV|HK|HKT|HM|HN|HOCKEY|HOLDINGS|HOLIDAY|HOMEDEPOT|HOMEGOODS|HOMES|HOMESENSE|HONDA|HORSE|HOSPITAL|HOST|HOSTING|HOT|HOTELES|HOTELS|HOTMAIL|HOUSE|HOW|HR|HSBC|HT|HU|HUGHES|HYATT|HYUNDAI|IBM|ICBC|ICE|ICU|ID|IE|IEEE|IFM|IKANO|IL|IM|IMAMAT|IMDB|IMMO|IMMOBILIEN|IN|INC|INDUSTRIES|INFINITI|INFO|ING|INK|INSTITUTE|INSURANCE|INSURE|INT|INTERNATIONAL|INTUIT|INVESTMENTS|IO|IPIRANGA|IQ|IR|IRISH|IS|ISMAILI|IST|ISTANBUL|IT|ITAU|ITV|IVECO|JAGUAR|JAVA|JCB|JE|JEEP|JETZT|JEWELRY|JIO|JLL|JM|JMP|JNJ|JO|JOBS|JOBURG|JOT|JOY|JP|JPMORGAN|JPRS|JUEGOS|JUNIPER|KAUFEN|KDDI|KE|KERRYHOTELS|KERRYLOGISTICS|KERRYPROPERTIES|KFH|KG|KH|KI|KIA|KIM|KINDER|KINDLE|KITCHEN|KIWI|KM|KN|KOELN|KOMATSU|KOSHER|KP|KPMG|KPN|KR|KRD|KRED|KUOKGROUP|KW|KY|KYOTO|KZ|LA|LACAIXA|LAMBORGHINI|LAMER|LANCASTER|LANCIA|LAND|LANDROVER|LANXESS|LASALLE|LAT|LATINO|LATROBE|LAW|LAWYER|LB|LC|LDS|LEASE|LECLERC|LEFRAK|LEGAL|LEGO|LEXUS|LGBT|LI|LIDL|LIFE|LIFEINSURANCE|LIFESTYLE|LIGHTING|LIKE|LILLY|LIMITED|LIMO|LINCOLN|LINDE|LINK|LIPSY|LIVE|LIVING|LIXIL|LK|LLC|LLP|LOAN|LOANS|LOCKER|LOCUS|LOFT|LOL|LONDON|LOTTE|LOTTO|LOVE|LPL|LPLFINANCIAL|LR|LS|LT|LTD|LTDA|LU|LUNDBECK|LUXE|LUXURY|LV|LY|MA|MACYS|MADRID|MAIF|MAISON|MAKEUP|MAN|MANAGEMENT|MANGO|MAP|MARKET|MARKETING|MARKETS|MARRIOTT|MARSHALLS|MASERATI|MATTEL|MBA|MC|MCKINSEY|MD|ME|MED|MEDIA|MEET|MELBOURNE|MEME|MEMORIAL|MEN|MENU|MERCKMSD|MG|MH|MIAMI|MICROSOFT|MIL|MINI|MINT|MIT|MITSUBISHI|MK|ML|MLB|MLS|MM|MMA|MN|MO|MOBI|MOBILE|MODA|MOE|MOI|MOM|MONASH|MONEY|MONSTER|MORMON|MORTGAGE|MOSCOW|MOTO|MOTORCYCLES|MOV|MOVIE|MP|MQ|MR|MS|MSD|MT|MTN|MTR|MU|MUSEUM|MUTUAL|MV|MW|MX|MY|MZ|NA|NAB|NAGOYA|NAME|NATIONWIDE|NATURA|NAVY|NBA|NC|NE|NEC|NET|NETBANK|NETFLIX|NETWORK|NEUSTAR|NEW|NEWS|NEXT|NEXTDIRECT|NEXUS|NF|NFL|NG|NGO|NHK|NI|NICO|NIKE|NIKON|NINJA|NISSAN|NISSAY|NL|NO|NOKIA|NORTHWESTERNMUTUAL|NORTON|NOW|NOWRUZ|NOWTV|NP|NR|NRA|NRW|NTT|NU|NYC|NZ|OBI|OBSERVER|OFF|OFFICE|OKINAWA|OLAYAN|OLAYANGROUP|OLDNAVY|OLLO|OM|OMEGA|ONE|ONG|ONL|ONLINE|ONYOURSIDE|OOO|OPEN|ORACLE|ORANGE|ORG|ORGANIC|ORIGINS|OSAKA|OTSUKA|OTT|OVH|PA|PAGE|PANASONIC|PARIS|PARS|PARTNERS|PARTS|PARTY|PASSAGENS|PAY|PCCW|PE|PET|PF|PFIZER|PG|PH|PHARMACY|PHD|PHILIPS|PHONE|PHOTO|PHOTOGRAPHY|PHOTOS|PHYSIO|PICS|PICTET|PICTURES|PID|PIN|PING|PINK|PIONEER|PIZZA|PK|PL|PLACE|PLAY|PLAYSTATION|PLUMBING|PLUS|PM|PN|PNC|POHL|POKER|POLITIE|PORN|POST|PR|PRAMERICA|PRAXI|PRESS|PRIME|PRO|PROD|PRODUCTIONS|PROF|PROGRESSIVE|PROMO|PROPERTIES|PROPERTY|PROTECTION|PRU|PRUDENTIAL|PS|PT|PUB|PW|PWC|PY|QA|QPON|QUEBEC|QUEST|QVC|RACING|RADIO|RAID|RE|READ|REALESTATE|REALTOR|REALTY|RECIPES|RED|REDSTONE|REDUMBRELLA|REHAB|REISE|REISEN|REIT|RELIANCE|REN|RENT|RENTALS|REPAIR|REPORT|REPUBLICAN|REST|RESTAURANT|REVIEW|REVIEWS|REXROTH|RICH|RICHARDLI|RICOH|RIL|RIO|RIP|RMIT|RO|ROCHER|ROCKS|RODEO|ROGERS|ROOM|RS|RSVP|RU|RUGBY|RUHR|RUN|RW|RWE|RYUKYU|SA|SAARLAND|SAFE|SAFETY|SAKURA|SALE|SALON|SAMSCLUB|SAMSUNG|SANDVIK|SANDVIKCOROMANT|SANOFI|SAP|SARL|SAS|SAVE|SAXO|SB|SBI|SBS|SC|SCA|SCB|SCHAEFFLER|SCHMIDT|SCHOLARSHIPS|SCHOOL|SCHULE|SCHWARZ|SCIENCE|SCJOHNSON|SCOT|SD|SE|SEARCH|SEAT|SECURE|SECURITY|SEEK|SELECT|SENER|SERVICES|SES|SEVEN|SEW|SEX|SEXY|SFR|SG|SH|SHANGRILA|SHARP|SHAW|SHELL|SHIA|SHIKSHA|SHOES|SHOP|SHOPPING|SHOUJI|SHOW|SHOWTIME|SI|SILK|SINA|SINGLES|SITE|SJ|SK|SKI|SKIN|SKY|SKYPE|SL|SLING|SM|SMART|SMILE|SN|SNCF|SO|SOCCER|SOCIAL|SOFTBANK|SOFTWARE|SOHU|SOLAR|SOLUTIONS|SONG|SONY|SOY|SPA|SPACE|SPORT|SPOT|SPREADBETTING|SR|SRL|SS|ST|STADA|STAPLES|STAR|STATEBANK|STATEFARM|STC|STCGROUP|STOCKHOLM|STORAGE|STORE|STREAM|STUDIO|STUDY|STYLE|SU|SUCKS|SUPPLIES|SUPPLY|SUPPORT|SURF|SURGERY|SUZUKI|SV|SWATCH|SWIFTCOVER|SWISS|SX|SY|SYDNEY|SYSTEMS|SZ|TAB|TAIPEI|TALK|TAOBAO|TARGET|TATAMOTORS|TATAR|TATTOO|TAX|TAXI|TC|TCI|TD|TDK|TEAM|TECH|TECHNOLOGY|TEL|TEMASEK|TENNIS|TEVA|TF|TG|TH|THD|THEATER|THEATRE|TIAA|TICKETS|TIENDA|TIFFANY|TIPS|TIRES|TIROL|TJ|TJMAXX|TJX|TK|TKMAXX|TL|TM|TMALL|TN|TO|TODAY|TOKYO|TOOLS|TOP|TORAY|TOSHIBA|TOTAL|TOURS|TOWN|TOYOTA|TOYS|TR|TRADE|TRADING|TRAINING|TRAVEL|TRAVELCHANNEL|TRAVELERS|TRAVELERSINSURANCE|TRUST|TRV|TT|TUBE|TUI|TUNES|TUSHU|TV|TVS|TW|TZ|UA|UBANK|UBS|UG|UK|UNICOM|UNIVERSITY|UNO|UOL|UPS|US|UY|UZ|VA|VACATIONS|VANA|VANGUARD|VC|VE|VEGAS|VENTURES|VERISIGN|VERSICHERUNG|VET|VG|VI|VIAJES|VIDEO|VIG|VIKING|VILLAS|VIN|VIP|VIRGIN|VISA|VISION|VIVA|VIVO|VLAANDEREN|VN|VODKA|VOLKSWAGEN|VOLVO|VOTE|VOTING|VOTO|VOYAGE|VU|VUELOS|WALES|WALMART|WALTER|WANG|WANGGOU|WATCH|WATCHES|WEATHER|WEATHERCHANNEL|WEBCAM|WEBER|WEBSITE|WED|WEDDING|WEIBO|WEIR|WF|WHOSWHO|WIEN|WIKI|WILLIAMHILL|WIN|WINDOWS|WINE|WINNERS|WME|WOLTERSKLUWER|WOODSIDE|WORK|WORKS|WORLD|WOW|WS|WTC|WTF|XBOX|XEROX|XFINITY|XIHUAN|XIN|XN--11B4C3D|XN--1CK2E1B|XN--1QQW23A|XN--2SCRJ9C|XN--30RR7Y|XN--3BST00M|XN--3DS443G|XN--3E0B707E|XN--3HCRJ9C|XN--3OQ18VL8PN36A|XN--3PXU8K|XN--42C2D9A|XN--45BR5CYL|XN--45BRJ9C|XN--45Q11C|XN--4DBRK0CE|XN--4GBRIM|XN--54B7FTA0CC|XN--55QW42G|XN--55QX5D|XN--5SU34J936BGSG|XN--5TZM5G|XN--6FRZ82G|XN--6QQ986B3XL|XN--80ADXHKS|XN--80AO21A|XN--80AQECDR1A|XN--80ASEHDB|XN--80ASWG|XN--8Y0A063A|XN--90A3AC|XN--90AE|XN--90AIS|XN--9DBQ2A|XN--9ET52U|XN--9KRT00A|XN--B4W605FERD|XN--BCK1B9A5DRE4C|XN--C1AVG|XN--C2BR7G|XN--CCK2B3B|XN--CCKWCXETD|XN--CG4BKI|XN--CLCHC0EA0B2G2A9GCD|XN--CZR694B|XN--CZRS0T|XN--CZRU2D|XN--D1ACJ3B|XN--D1ALF|XN--E1A4C|XN--ECKVDTC9D|XN--EFVY88H|XN--FCT429K|XN--FHBEI|XN--FIQ228C5HS|XN--FIQ64B|XN--FIQS8S|XN--FIQZ9S|XN--FJQ720A|XN--FLW351E|XN--FPCRJ9C3D|XN--FZC2C9E2C|XN--FZYS8D69UVGM|XN--G2XX48C|XN--GCKR3F0F|XN--GECRJ9C|XN--GK3AT1E|XN--H2BREG3EVE|XN--H2BRJ9C|XN--H2BRJ9C8C|XN--HXT814E|XN--I1B6B1A6A2E|XN--IMR513N|XN--IO0A7I|XN--J1AEF|XN--J1AMH|XN--J6W193G|XN--JLQ480N2RG|XN--JLQ61U9W7B|XN--JVR189M|XN--KCRX77D1X4A|XN--KPRW13D|XN--KPRY57D|XN--KPUT3I|XN--L1ACC|XN--LGBBAT1AD8J|XN--MGB9AWBF|XN--MGBA3A3EJT|XN--MGBA3A4F16A|XN--MGBA7C0BBN0A|XN--MGBAAKC7DVF|XN--MGBAAM7A8H|XN--MGBAB2BD|XN--MGBAH1A3HJKRD|XN--MGBAI9AZGQP6J|XN--MGBAYH7GPA|XN--MGBBH1A|XN--MGBBH1A71E|XN--MGBC0A9AZCG|XN--MGBCA7DZDO|XN--MGBCPQ6GPA1A|XN--MGBERP4A5D4AR|XN--MGBGU82A|XN--MGBI4ECEXP|XN--MGBPL2FH|XN--MGBT3DHD|XN--MGBTX2B|XN--MGBX4CD0AB|XN--MIX891F|XN--MK1BU44C|XN--MXTQ1M|XN--NGBC5AZD|XN--NGBE9E0A|XN--NGBRX|XN--NODE|XN--NQV7F|XN--NQV7FS00EMA|XN--NYQY26A|XN--O3CW4H|XN--OGBPF8FL|XN--OTU796D|XN--P1ACF|XN--P1AI|XN--PGBS0DH|XN--PSSY2U|XN--Q7CE6A|XN--Q9JYB4C|XN--QCKA1PMC|XN--QXA6A|XN--QXAM|XN--RHQV96G|XN--ROVU88B|XN--RVC1E0AM3E|XN--S9BRJ9C|XN--SES554G|XN--T60B56A|XN--TCKWE|XN--TIQ49XQYJ|XN--UNUP4Y|XN--VERMGENSBERATER-CTB|XN--VERMGENSBERATUNG-PWB|XN--VHQUV|XN--VUQ861B|XN--W4R85EL8FHU5DNRA|XN--W4RS40L|XN--WGBH1C|XN--WGBL6A|XN--XHQ521B|XN--XKC2AL3HYE2A|XN--XKC2DL3A5EE0H|XN--Y9A3AQ|XN--YFRO4I67O|XN--YGBI2AMMX|XN--ZFR164B|XXX|XYZ|YACHTS|YAHOO|YAMAXUN|YANDEX|YE|YODOBASHI|YOGA|YOKOHAMA|YOU|YOUTUBE|YT|YUN|ZA|ZAPPOS|ZARA|ZERO|ZIP|ZM|ZONE|ZUERICH|ZW)$/i;
            return !!(regexp.test(hostname) || net.isIPv4(hostname) || net.isIPv6(hostname));
        }

        if (!/^\/https?:/.test(req.url) && !isValidHostName(location.hostname)) {
            // Don't even try to proxy invalid hosts (such as /favicon.ico, /robots.txt)

            const uri = new URL(req.url ?? web_server_url, "http://localhost:3000");
            if (uri.pathname === "/m3u8-proxy") {
                let headers = {};
                try {
                    headers = JSON.parse(uri.searchParams.get("headers") ?? "{}");
                } catch (e: any) {
                    res.writeHead(500);
                    res.end(e.message);
                    return;
                }
                const url = uri.searchParams.get("url");
                const client = uri.searchParams.get("client");
                return proxyM3U8(url ?? "", headers, client, req, res);
            } else if (uri.pathname === "/ts-proxy") {
                let headers = {};
                try {
                    headers = JSON.parse(uri.searchParams.get("headers") ?? "{}");
                } catch (e: any) {
                    res.writeHead(500);
                    res.end(e.message);
                    return;
                }
                const url = uri.searchParams.get("url");
                const client = uri.searchParams.get("client");
                return proxyTs(url ?? "", headers, client, req, res);
            } else if (uri.pathname === "/mpd-proxy") {
                let headers = {};
                try {
                    headers = JSON.parse(uri.searchParams.get("headers") ?? "{}");
                } catch (e: any) {
                    res.writeHead(500);
                    res.end(e.message);
                    return;
                }
                const url = uri.searchParams.get("url");
                const client = uri.searchParams.get("client");
                return proxyMPD(url ?? "", headers, client, req, res);
            } else if (uri.pathname === "/segment-proxy") {
                let headers = {};
                try {
                    headers = JSON.parse(uri.searchParams.get("headers") ?? "{}");
                } catch (e: any) {
                    res.writeHead(500);
                    res.end(e.message);
                    return;
                }
                const url = uri.searchParams.get("url");
                const client = uri.searchParams.get("client");
                return proxySegment(url ?? "", headers, client, req, res);
            } else if (uri.pathname === "/version" || uri.pathname === "/version/") {
                res.writeHead(200, {
                    "content-type": "application/json",
                    "access-control-allow-origin": "*",
                    "cache-control": "no-store",
                });
                res.end(JSON.stringify({ version: PROXY_VERSION }));
                return;
            } else if (uri.pathname === "/") {
                return res.end(readFileSync(join(__dirname, "../index.html")));
            } else {
                res.writeHead(404, "Invalid host", cors_headers);
                res.end("Invalid host: " + location.hostname);
                return;
            }
        }

        if (!hasRequiredHeaders(req.headers)) {
            res.writeHead(400, "Header required", cors_headers);
            res.end("Missing required request header. Must specify one of: " + corsAnywhere.requireHeader);
            return;
        }

        const origin = req.headers.origin || "";
        if ((corsAnywhere.originBlacklist as any[]).indexOf(origin) >= 0) {
            res.writeHead(403, "Forbidden", cors_headers);
            res.end('The origin "' + origin + '" was blacklisted by the operator of this proxy.');
            return;
        }

        if (corsAnywhere.originWhitelist.length && (corsAnywhere.originWhitelist as any[]).indexOf(origin) === -1) {
            res.writeHead(403, "Forbidden", cors_headers);
            res.end('The origin "' + origin + '" was not whitelisted by the operator of this proxy.');
            return;
        }

        const rateLimitMessage = corsAnywhere.checkRateLimit && (corsAnywhere as any).checkRateLimit(origin);
        if (rateLimitMessage) {
            res.writeHead(429, "Too Many Requests", cors_headers);
            res.end('The origin "' + origin + '" has sent too many requests.\n' + rateLimitMessage);
            return;
        }

        if (corsAnywhere.redirectSameOrigin && origin && location.href[origin.length] === "/" && location.href.lastIndexOf(origin, 0) === 0) {
            // Send a permanent redirect to offload the server. Badly coded clients should not waste our resources.
            cors_headers.vary = "origin";
            cors_headers["cache-control"] = "private";
            cors_headers.location = location.href;
            res.writeHead(301, "Please use a direct request", cors_headers);
            res.end();
            return;
        }

        const isRequestedOverHttps = req.connection.encrypted || /^\s*https/.test(req.headers["x-forwarded-proto"]);
        const proxyBaseUrl = (isRequestedOverHttps ? "https://" : "http://") + req.headers.host;

        corsAnywhere.removeHeaders.forEach(function (header) {
            delete req.headers[header];
        });

        Object.keys(corsAnywhere.setHeaders).forEach(function (header) {
            req.headers[header] = corsAnywhere.setHeaders[header];
        });

        req.corsAnywhereRequestState.location = location;
        req.corsAnywhereRequestState.proxyBaseUrl = proxyBaseUrl;

        proxyRequest(req, res, proxy);
    };
}

// Create server with default and given values
// Creator still needs to call .listen()
function createServer(options) {
    options = options || {};

    // Default options:
    const httpProxyOptions = {
        xfwd: true, // Append X-Forwarded-* headers
        secure: process.env.NODE_TLS_REJECT_UNAUTHORIZED !== "0",
    };
    // Allow user to override defaults and add own options
    if (options.httpProxyOptions) {
        Object.keys(options.httpProxyOptions).forEach(function (option) {
            httpProxyOptions[option] = options.httpProxyOptions[option];
        });
    }

    const proxyServer = httpProxy.createServer(httpProxyOptions);
    const requestHandler = getHandler(options, proxyServer);
    let server: Server;
    if (options.httpsOptions) {
        server = https.createServer(options.httpsOptions, requestHandler);
    } else {
        server = http.createServer(requestHandler);
    }

    // When the server fails, just show a 404 instead of Internal server error
    proxyServer.on("error", function (err, req, res) {
        if (res.headersSent) {
            // This could happen when a protocol error occurs when an error occurs
            // after the headers have been received (and forwarded). Do not write
            // the headers because it would generate an error.
            // Prior to Node 13.x, the stream would have ended.
            // As of Node 13.x, we must explicitly close it.
            if (res.writableEnded === false) {
                res.end();
            }
            return;
        }

        // When the error occurs after setting headers but before writing the response,
        // then any previously set headers must be removed.
        const headerNames = res.getHeaderNames ? res.getHeaderNames() : Object.keys(res._headers || {});
        headerNames.forEach(function (name) {
            res.removeHeader(name);
        });

        res.writeHead(404, { "Access-Control-Allow-Origin": "*" });
        res.end("Not found because of proxy error: " + err);
    });

    return server;
}

const host = process.env.HOST || "192.168.1.40";
const port = process.env.PORT || 8080;
const web_server_url = process.env.PUBLIC_URL || `http://${host}:${port}`;

/** Version of the segment-decoding pipeline.
 *
 *  It is baked into every proxy URL the playlist rewriters emit (`&v=<ver>`).
 *  Why: segment responses were (and by other builds still are) cacheable for a
 *  long time (the CDN itself sends `cache-control: max-age=31536000`, which the
 *  stock proxyTs relays verbatim; older FLYA builds also served passthrough with
 *  `max-age=86400`). A browser that once loaded a stream with an older build can
 *  therefore hold RAW image bytes (BMP/WebP) cached under a ts-proxy URL and keep
 *  feeding them to hls.js forever, no matter what the server returns today. That
 *  produces exactly the "bufferAddCodecError: audio/mpeg;codecs=mp4a.40.2" error.
 *  Changing the URL defeats every stale cache entry at once — bump this constant
 *  whenever decoding behaviour changes. */
const PROXY_VERSION = "9";

/** Cache-busting query suffix appended to every rewritten proxy URL. */
const PROXY_VERSION_QS = `&v=${PROXY_VERSION}`;

/**
 * Figures out the base URL that gets baked into rewritten manifests and playlists:
 * 1. PUBLIC_URL, if set (explicit override — only needed when the proxy runs behind
 *    a reverse proxy and is reachable under a different public address);
 * 2. otherwise whatever host the client actually used to reach us (the Host header),
 *    so playback automatically works via 127.0.0.1, localhost, a LAN IP or a domain
 *    without any configuration.
 */
function getProxyBaseUrl(req: http.IncomingMessage): string {
    if (process.env.PUBLIC_URL) {
        return web_server_url;
    }
    const hostHeader = req?.headers?.host;
    if (hostHeader) {
        const conn: any = req.connection ?? req.socket;
        const isHttps = conn?.encrypted || /^\s*https/.test(String(req.headers["x-forwarded-proto"] ?? ""));
        return `${isHttps ? "https" : "http"}://${hostHeader}`;
    }
    return web_server_url;
}

export default function server() {
    const originBlacklist = parseEnvList(process.env.CORSANYWHERE_BLACKLIST);
    const originWhitelist = parseEnvList(process.env.CORSANYWHERE_WHITELIST);
    function parseEnvList(env) {
        if (!env) {
            return [];
        }
        return env.split(",");
    }

    createServer({
        originBlacklist: originBlacklist,
        originWhitelist: originWhitelist,
        requireHeader: [],
        checkRateLimit: createRateLimitChecker(process.env.CORSANYWHERE_RATELIMIT),
        removeHeaders: [
            "cookie",
            "cookie2",
            // Strip Heroku-specific headers
            "x-request-start",
            "x-request-id",
            "via",
            "connect-time",
            "total-route-time",
            // Other Heroku added debug headers
            // 'x-forwarded-for',
            // 'x-forwarded-proto',
            // 'x-forwarded-port',
        ],
        redirectSameOrigin: true,
        httpProxyOptions: {
            // Do not add X-Forwarded-For, etc. headers, because Heroku already adds it.
            xfwd: false,
        },
    }).listen(port, Number(host), function () {
        console.log(colors.green("Server running on ") + colors.blue(`${web_server_url}`));
        console.log(colors.green("Segment decoder build: ") + colors.blue(`v${PROXY_VERSION} (FLYA WebP + FLYX BMP/PNG + p1 tokens)`));
        // FLYA (TokPixelPlayback) segments can only be decoded when sharp loads.
        // Say so loudly at boot: a broken sharp install silently breaks playback
        // for FLYA streams ("bufferAddCodecError audio/mpeg;codecs=mp4a.40.2" in the player).
        try {
            loadSharp();
            console.log(colors.green("FLYA segment decoder ready ") + colors.blue("(sharp ok)"));
        } catch (e: any) {
            console.error(colors.red("FLYA segment decoder UNAVAILABLE: ") + (e?.message ?? e));
        }
    });
}

function createRateLimitChecker(CORSANYWHERE_RATELIMIT) {
    // Configure rate limit. The following format is accepted for CORSANYWHERE_RATELIMIT:
    // <max requests per period> <period in minutes> <non-ratelimited hosts>
    // where <non-ratelimited hosts> is a space-separated list of strings or regexes (/.../) that
    // matches the whole host (ports have to be listed explicitly if applicable).
    // <period in minutes> cannot be zero.
    //
    // Examples:
    // - Allow any origin to make one request per 5 minutes:
    //   1 5
    //
    // - Allow example.com to make an unlimited number of requests, and the others 1 per 5 minutes.
    //   1 5 example.com
    //
    // - Allow example.com, or any subdomain to make any number of requests and block the rest:
    //   0 1 /(.*\.)?example\.com/
    //
    // - Allow example.com and www.example.com, and block the rest:
    //   0 1 example.com www.example.com
    const rateLimitConfig = /^(\d+) (\d+)(?:\s*$|\s+(.+)$)/.exec(CORSANYWHERE_RATELIMIT);
    if (!rateLimitConfig) {
        // No rate limit by default.
        return function checkRateLimit() {};
    }
    const maxRequestsPerPeriod = parseInt(rateLimitConfig[1]);
    const periodInMinutes = parseInt(rateLimitConfig[2]);
    let unlimitedPattern: any = rateLimitConfig[3]; // Will become a RegExp or void.
    if (unlimitedPattern) {
        const unlimitedPatternParts: string[] = [];
        unlimitedPattern
            .trim()
            .split(/\s+/)
            .forEach(function (unlimitedHost, i) {
                const startsWithSlash = unlimitedHost.charAt(0) === "/";
                const endsWithSlash = unlimitedHost.slice(-1) === "/";
                if (startsWithSlash || endsWithSlash) {
                    if (unlimitedHost.length === 1 || !startsWithSlash || !endsWithSlash) {
                        throw new Error("Invalid CORSANYWHERE_RATELIMIT. Regex at index " + i + ' must start and end with a slash ("/").');
                    }
                    unlimitedHost = unlimitedHost.slice(1, -1);
                    // Throws if the pattern is invalid.
                    new RegExp(unlimitedHost);
                } else {
                    // Just escape RegExp characters even though they cannot appear in a host name.
                    // The only actual important escape is the dot.
                    unlimitedHost = unlimitedHost.replace(/[$()*+.?[\\\]^{|}]/g, "\\$&");
                }
                unlimitedPatternParts.push(unlimitedHost);
            });
        unlimitedPattern = new RegExp("^(?:" + unlimitedPatternParts.join("|") + ")$", "i");
    }

    let accessedHosts = Object.create(null);
    setInterval(function () {
        accessedHosts = Object.create(null);
    }, periodInMinutes * 60000);

    const rateLimitMessage = "The number of requests is limited to " + maxRequestsPerPeriod + (periodInMinutes === 1 ? " per minute" : " per " + periodInMinutes + " minutes") + ". " + "Please self-host CORS Anywhere if you need more quota. " + "See https://github.com/Rob--W/cors-anywhere#demo-server";

    return function checkRateLimit(origin) {
        const host = origin.replace(/^[\w\-]+:\/\//i, "");
        if (unlimitedPattern && unlimitedPattern.test(host)) {
            return;
        }
        let count = accessedHosts[host] || 0;
        ++count;
        if (count > maxRequestsPerPeriod) {
            return rateLimitMessage;
        }
        accessedHosts[host] = count;
    };
}

/**
 * Upstream fetch through the system `curl` binary (opt-in via the `client=curl`
 * query param). Cloudflare-style bot detection fingerprints Node's TLS handshake
 * (JA3) and blocks axios/Node even with a browser User-Agent, while curl's
 * TLS fingerprint passes. Mirrors axios behaviour: follows redirects,
 * decompresses text responses, and either throws on >=400 (relay=false, like
 * proxyM3U8/proxyMPD) or returns the upstream status (relay=true, like
 * proxyTs/proxySegment).
 */
const execFileAsync = promisify(execFile);

const CURL_DEFAULT_UA =
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36";

interface CurlFetchResult {
    status: number;
    headers: Record<string, string>;
    body: Buffer;
    finalUrl: string;
}

async function curlFetch(url: string, headers: Record<string, string> = {}, opts: { method?: string; encoding?: "compressed" | "identity"; timeoutSec?: number; relay?: boolean; maxBuffer?: number } = {}): Promise<CurlFetchResult> {
    const method = opts.method ?? "GET";
    const tmpDir = mkdtempSync(join(tmpdir(), "jef-proxy-curl-"));
    const headerFile = join(tmpDir, "headers.txt");
    try {
        const args = [
            "-sS", "-L", "--max-redirs", "5", "--max-time", String(opts.timeoutSec ?? 60),
            "-D", headerFile, "-o", "-",
            "-w", "\n__STATUS__%{http_code}\n__URL__%{url_effective}",
        ];
        if (method === "HEAD") {
            args.push("-I");
        } else {
            args.push("-X", method);
        }
        if (opts.encoding === "identity") {
            args.push("-H", "Accept-Encoding: identity");
        } else {
            args.push("--compressed");
        }
        const finalHeaders: Record<string, string> = { "User-Agent": CURL_DEFAULT_UA, ...headers };
        for (const [k, v] of Object.entries(finalHeaders)) {
            args.push("-H", `${k}: ${v}`);
        }
        args.push(url);
        const result: any = await execFileAsync("curl", args, {
            encoding: "buffer",
            maxBuffer: opts.maxBuffer ?? 256 * 1024 * 1024,
        });
        const stdout: Buffer = result.stdout;
        const marker = stdout.lastIndexOf(Buffer.from("\n__STATUS__"));
        if (marker < 0) throw new Error("curl fetch failed: no status marker in output");
        const body = stdout.subarray(0, marker);
        const tail = stdout.subarray(marker).toString("latin1");
        const status = parseInt(tail.slice("\n__STATUS__".length, "\n__STATUS__".length + 3), 10);
        const urlMatch = tail.match(/__URL__(\S+)/);
        const finalUrl = urlMatch?.[1] ?? url;
        // -D dumps the headers of every response seen while following redirects;
        // the final response's headers are the last block in the file.
        const blocks = readFileSync(headerFile, "latin1").split("\r\n\r\n").filter((b) => b.trim() !== "");
        const headerBlock = blocks.length ? blocks[blocks.length - 1] : "";
        const responseHeaders: Record<string, string> = {};
        for (const line of headerBlock.split(/\r\n/)) {
            const idx = line.indexOf(":");
            if (idx > 0) responseHeaders[line.slice(0, idx).trim().toLowerCase()] = line.slice(idx + 1).trim();
        }
        if (!opts.relay && status >= 400) {
            throw new Error(`Request failed with status code ${status}`);
        }
        return { status, headers: responseHeaders, body, finalUrl };
    } finally {
        try {
            unlinkSync(headerFile);
        } catch {
            // best effort cleanup
        }
        try {
            rmdirSync(tmpDir);
        } catch {
            // best effort cleanup
        }
    }
}

/**
 * @description Proxies m3u8 files and replaces the content to point to the proxy.
 * @param headers JSON headers
 * @param client optional "curl" to fetch the upstream via the curl binary
 * @param res Server response object
 */
export async function proxyM3U8(url: string, headers: any, client: string | null, req, res: http.ServerResponse) {
    // Bake in the host the client actually used (127.0.0.1, localhost, LAN IP,
    // domain, ...) unless PUBLIC_URL explicitly overrides it.
    const proxy_base_url = getProxyBaseUrl(req);
    // Carry the client=curl choice into every rewritten URL so the whole chain
    // (master -> quality playlists -> segments) uses the same upstream client.
    const rewriteQS = (client ? `&client=${encodeURIComponent(client)}` : "") + PROXY_VERSION_QS;
    let response: any;
    if (client === "curl") {
        response = await curlFetch(url, headers, { encoding: "compressed" }).catch((err) => {
            res.writeHead(500);
            res.end(err.message);
            return null;
        });
    } else {
        response = await axios(url, {
            headers: headers,
        }).catch((err) => {
            res.writeHead(500);
            res.end(err.message);
            return null;
        });
    }
    if (!response) {
        return;
    }

    const m3u8 = client === "curl" ? response.body.toString("utf8") : response.data;
    if (m3u8.includes("RESOLUTION=")) {
        // Deals with the master m3u8 and replaces all sub-m3u8 files (quality m3u8 files basically) to use the m3u8 proxy.
        // So if there is 360p, 480p, etc. Instead, the URL's of those m3u8 files will be replaced with the proxy URL.
        const lines = m3u8.split("\n");
        const newLines: string[] = [];
        for (const line of lines) {
            if (line.startsWith("#")) {
                if (line.startsWith("#EXT-X-KEY:")) {
                    const newLine = line.replace(/URI="([^"]+)"/, (match, keyUri) => {
                        const absoluteKeyUrl = new URL(keyUri, url).href;
                        const proxiedUrl = `${proxy_base_url}/ts-proxy?url=${encodeURIComponent(absoluteKeyUrl)}&headers=${encodeURIComponent(JSON.stringify(headers))}${rewriteQS}`;
                        return `URI="${proxiedUrl}"`;
                    });
                    newLines.push(newLine);
                } else if (line.startsWith("#EXT-X-MAP:")) {
                    const newLine = line.replace(/URI="([^"]+)"/, (match, mapUri) => {
                        const absoluteMapUrl = new URL(mapUri, url).href;
                        const proxiedUrl = `${proxy_base_url}/ts-proxy?url=${encodeURIComponent(absoluteMapUrl)}&headers=${encodeURIComponent(JSON.stringify(headers))}${rewriteQS}`;
                        return `URI="${proxiedUrl}"`;
                    });
                    newLines.push(newLine);
                } else if (line.startsWith("#EXT-X-MEDIA:") && line.includes('URI="')) {
                    const newLine = line.replace(/URI="([^"]+)"/, (match, relativeUri) => {
                        const absoluteUri = new URL(relativeUri, url).href;
                        return `URI="${proxy_base_url}/m3u8-proxy?url=${encodeURIComponent(absoluteUri)}&headers=${encodeURIComponent(JSON.stringify(headers))}${rewriteQS}"`;
                    });
                    newLines.push(newLine);
                } else {
                    newLines.push(line);
                }
            } else {
                const uri = new URL(line, url);
                newLines.push(`${proxy_base_url + "/m3u8-proxy?url=" + encodeURIComponent(uri.href) + "&headers=" + encodeURIComponent(JSON.stringify(headers)) + rewriteQS}`);
            }
        }

        ["Access-Control-Allow-Origin", "Access-Control-Allow-Methods", "Access-Control-Allow-Headers", "Access-Control-Max-Age", "Access-Control-Allow-Credentials", "Access-Control-Expose-Headers", "Access-Control-Request-Method", "Access-Control-Request-Headers", "Origin", "Vary", "Referer", "Server", "x-cache", "via", "x-amz-cf-pop", "x-amz-cf-id"].map((header) => res.removeHeader(header));

        // You need these headers so that the client recognizes the response as an m3u8.
        res.setHeader("Content-Type", "application/vnd.apple.mpegurl");
        res.setHeader("Access-Control-Allow-Origin", "*");
        res.setHeader("Access-Control-Allow-Headers", "*");
        res.setHeader("Access-Control-Allow-Methods", "*");
        res.setHeader("Cache-Control", "no-store");
        res.setHeader("X-Ts-Proxy-Version", PROXY_VERSION);

        res.end(newLines.join("\n"));
        return;
    } else {
        // Deals with each individual quality. Replaces the TS files with the proxy URL.
        const lines = m3u8.split("\n");
        const newLines: string[] = [];
        for (const line of lines) {
            if (line.startsWith("#")) {
                if (line.startsWith("#EXT-X-KEY:")) {
                    const newLine = line.replace(/URI="([^"]+)"/, (match, keyUri) => {
                        const absoluteKeyUrl = new URL(keyUri, url).href;
                        const proxiedUrl = `${proxy_base_url}/ts-proxy?url=${encodeURIComponent(absoluteKeyUrl)}&headers=${encodeURIComponent(JSON.stringify(headers))}${rewriteQS}`;
                        return `URI="${proxiedUrl}"`;
                    });
                    newLines.push(newLine);
                } else if (line.startsWith("#EXT-X-MAP:")) {
                    const newLine = line.replace(/URI="([^"]+)"/, (match, mapUri) => {
                        const absoluteMapUrl = new URL(mapUri, url).href;
                        const proxiedUrl = `${proxy_base_url}/ts-proxy?url=${encodeURIComponent(absoluteMapUrl)}&headers=${encodeURIComponent(JSON.stringify(headers))}${rewriteQS}`;
                        return `URI="${proxiedUrl}"`;
                    });
                    newLines.push(newLine);
                } else {
                    newLines.push(line);
                }
            } else {
                const uri = new URL(line, url);
                newLines.push(`${proxy_base_url}${"/ts-proxy?url=" + encodeURIComponent(uri.href) + "&headers=" + encodeURIComponent(JSON.stringify(headers)) + rewriteQS}`);
            }
        }

        // Removes headers that are not needed for the client.
        ["Access-Control-Allow-Origin", "Access-Control-Allow-Methods", "Access-Control-Allow-Headers", "Access-Control-Max-Age", "Access-Control-Allow-Credentials", "Access-Control-Expose-Headers", "Access-Control-Request-Method", "Access-Control-Request-Headers", "Origin", "Vary", "Referer", "Server", "x-cache", "via", "x-amz-cf-pop", "x-amz-cf-id"].map((header) => res.removeHeader(header));

        // You need these headers so that the client recognizes the response as an m3u8.
        res.setHeader("Content-Type", "application/vnd.apple.mpegurl");
        res.setHeader("Access-Control-Allow-Origin", "*");
        res.setHeader("Access-Control-Allow-Headers", "*");
        res.setHeader("Access-Control-Allow-Methods", "*");
        res.setHeader("Cache-Control", "no-store");
        res.setHeader("X-Ts-Proxy-Version", PROXY_VERSION);

        res.end(newLines.join("\n"));
        return;
    }
}

/* ------------------------------------------------------------------------- *
 * FLYA ("TokPixelPlayback") segment decoding
 *
 * Some streams (e.g. tok.1x2.space playlists) do not serve video segments
 * directly: every segment URL 302-redirects to an image CDN that answers with
 * a WebP picture. The actual MPEG-TS payload is carried in the ALPHA channel
 * of that WebP, flat row-major:
 *
 *   alpha[0..3]     "FLYA" magic
 *   alpha[4..7]     0 (reserved)
 *   alpha[8..11]    u32 BE = 12 + tsLength  ("payload" length)
 *   alpha[12..43]   SHA-256(payload)
 *   alpha[44..]     payload = 12-byte fake JPEG SOI/JFIF prefix + MPEG-TS (0x47 sync, 188-byte packets)
 *
 * ts-proxy therefore fetches the upstream segment (following redirects),
 * sniffs the body, and when it is a FLYA WebP it decodes the alpha plane,
 * verifies the SHA-256, strips the 12-byte prefix and serves real MPEG-TS as
 * video/mp2t. Players need no modification at all.
 * ------------------------------------------------------------------------- */

const FLYA_CACHE_MAX_BYTES = Number(process.env.FLYA_CACHE_MB || 64) * 1024 * 1024;
const flyiaSegmentCache = new Map<string, Buffer>();
const flyiaInflight = new Map<string, Promise<Buffer>>();
let flyiaSegmentCacheBytes = 0;

function flyiaCacheGet(key: string): Buffer | undefined {
    const hit = flyiaSegmentCache.get(key);
    if (hit) {
        // Refresh recency (Map preserves insertion order).
        flyiaSegmentCache.delete(key);
        flyiaSegmentCache.set(key, hit);
    }
    return hit;
}

function flyiaCacheSet(key: string, value: Buffer): void {
    if (value.length > FLYA_CACHE_MAX_BYTES) {
        return;
    }
    const existing = flyiaSegmentCache.get(key);
    if (existing) {
        flyiaSegmentCacheBytes -= existing.length;
        flyiaSegmentCache.delete(key);
    }
    flyiaSegmentCache.set(key, value);
    flyiaSegmentCacheBytes += value.length;
    while (flyiaSegmentCacheBytes > FLYA_CACHE_MAX_BYTES) {
        const oldest = flyiaSegmentCache.keys().next().value;
        if (oldest === undefined) {
            break;
        }
        const evicted = flyiaSegmentCache.get(oldest);
        flyiaSegmentCache.delete(oldest);
        flyiaSegmentCacheBytes -= evicted?.length ?? 0;
    }
}

// Limit simultaneous FLYA decodes: each one holds the WebP + alpha + TS buffers in memory.
// On small VPSes 20 parallel decodes can spike RSS by hundreds of MB; queueing fixes that.
const FLYA_MAX_CONCURRENT_DECODES = Number(process.env.FLYA_CONCURRENCY || 2);
let flyiaActiveDecodes = 0;
const flyiaDecodeQueue: Array<() => void> = [];

async function withDecodeSlot<T>(fn: () => Promise<T>): Promise<T> {
    if (flyiaActiveDecodes >= FLYA_MAX_CONCURRENT_DECODES) {
        await new Promise<void>((resolve) => flyiaDecodeQueue.push(resolve));
    }
    flyiaActiveDecodes++;
    try {
        return await fn();
    } finally {
        flyiaActiveDecodes--;
        const next = flyiaDecodeQueue.shift();
        if (next) {
            next();
        }
    }
}

function isWebp(buffer: Buffer): boolean {
    return buffer.length >= 12 && buffer.toString("latin1", 0, 4) === "RIFF" && buffer.toString("latin1", 8, 12) === "WEBP";
}

function isBmp(buffer: Buffer): boolean {
    return buffer.length >= 2 && buffer[0] === 0x42 && buffer[1] === 0x4d; // "BM"
}

function isPng(buffer: Buffer): boolean {
    return buffer.length >= 8 && buffer[0] === 0x89 && buffer[1] === 0x50 && buffer[2] === 0x4e && buffer[3] === 0x47 && buffer[4] === 0x0d && buffer[5] === 0x0a && buffer[6] === 0x1a && buffer[7] === 0x0a;
}

/* ------------------------------------------------------------------------- *
 * FLYX ("pixel") segment transport
 *
 * Newer segments from the same CDN are not WebP at all: the upstream answers
 * with a plain 24-bit BMP (or an 8-bit RGB/RGBA PNG). When those images are
 * decoded and the pixels are read row by row top-down (BGR->RGB for BMP), the
 * resulting RGB byte stream is:
 *
 *   rgb[0..3]    "FLYX" magic
 *   rgb[4..11]   u64 BE = payload length
 *   rgb[12..]    payload = raw MPEG-TS (0x47 sync, 188-byte packets)
 *
 * (This mirrors the TokPixelPlayback player's own decoder so the proxy serves
 * the same MPEG-TS the player would have produced in the browser.)
 * ------------------------------------------------------------------------- */

function flyxPixelsToTs(rgb: Buffer): Buffer {
    if (rgb.length < 12 || rgb.toString("latin1", 0, 4) !== "FLYX") {
        throw new Error("Image has no FLYX media marker");
    }
    const hi = rgb.readUInt32BE(4);
    const lo = rgb.readUInt32BE(8);
    const length = hi * 0x100000000 + lo;
    if (!Number.isSafeInteger(length) || length > rgb.length - 12) {
        throw new Error("Invalid FLYX length");
    }
    return Buffer.from(rgb.subarray(12, 12 + length));
}

function decodeFlyxBmp(bmp: Buffer): Buffer {
    if (bmp.length < 54) {
        throw new Error("Incomplete BMP");
    }
    const fileSize = bmp.readUInt32LE(2);
    const pixelOffset = bmp.readUInt32LE(10);
    if (pixelOffset < 54 || fileSize <= pixelOffset || fileSize > bmp.length) {
        throw new Error("Invalid BMP length");
    }
    const width = bmp.readInt32LE(18);
    const rawHeight = bmp.readInt32LE(22);
    const height = Math.abs(rawHeight);
    const planes = bmp.readUInt16LE(26);
    const bpp = bmp.readUInt16LE(28);
    const compression = bmp.readUInt32LE(30);
    const stride = Math.floor((width * 3 + 3) / 4) * 4;
    if (width < 1 || height < 1 || planes !== 1 || bpp !== 24 || compression !== 0) {
        throw new Error("Invalid 24-bit BMP");
    }
    // Same limit the TokPixelPlayback player enforces: the pixel area may not
    // exceed the declared file size (minus header) nor 256 MiB.
    const limit = Math.min(fileSize - pixelOffset, 256 * 1024 * 1024);
    if (stride * height > limit) {
        throw new Error("Incomplete BMP");
    }
    const rgb = Buffer.allocUnsafe(width * height * 3);
    let out = 0;
    for (let y = 0; y < height; y++) {
        const srcRow = rawHeight > 0 ? height - 1 - y : y;
        let p = pixelOffset + srcRow * stride;
        for (let x = 0; x < width; x++, p += 3) {
            rgb[out++] = bmp[p + 2]; // R
            rgb[out++] = bmp[p + 1]; // G
            rgb[out++] = bmp[p]; // B
        }
    }
    return flyxPixelsToTs(rgb);
}

function decodeFlyxPng(png: Buffer): Buffer {
    // Straight 8-bit RGB (color type 2) or RGBA (color type 6), non-interlaced.
    if (png.length < 8) {
        throw new Error("Incomplete PNG");
    }
    let offset = 8;
    let width = 0;
    let height = 0;
    let colorType = -1;
    let seenIend = false;
    const idat: Buffer[] = [];
    while (offset + 12 <= png.length) {
        const chunkLength = png.readUInt32BE(offset);
        const chunkEnd = offset + 12 + chunkLength;
        if (chunkEnd > png.length) {
            throw new Error("Incomplete PNG");
        }
        const type = png.toString("latin1", offset + 4, offset + 8);
        if (type === "IHDR") {
            width = png.readUInt32BE(offset + 8);
            height = png.readUInt32BE(offset + 12);
            const bitDepth = png[offset + 16];
            colorType = png[offset + 17];
            const compression = png[offset + 18];
            const filter = png[offset + 19];
            const interlace = png[offset + 20];
            if (bitDepth !== 8 || (colorType !== 2 && colorType !== 6) || compression !== 0 || filter !== 0 || interlace !== 0) {
                throw new Error("Unsupported pixel PNG format");
            }
        } else if (type === "IDAT") {
            idat.push(png.subarray(offset + 8, offset + 8 + chunkLength));
        } else if (type === "IEND") {
            seenIend = true;
            break;
        }
        offset = chunkEnd;
    }
    if (!seenIend) {
        throw new Error("PNG has no IEND");
    }
    const bpp = colorType === 2 ? 3 : 4;
    const lineBytes = width * bpp;
    const expected = (lineBytes + 1) * height;
    if (!width || !height || expected > 0x100 * 0x400 * 0x400) {
        throw new Error("PNG too large");
    }
    const inflated = zlib.inflateSync(Buffer.concat(idat), { maxOutputLength: expected });
    if (inflated.length !== expected) {
        throw new Error("Incomplete pixel data");
    }
    const rgb = Buffer.allocUnsafe(width * height * 3);
    let prev = Buffer.alloc(lineBytes);
    let cur = Buffer.alloc(lineBytes);
    const paeth = (a: number, b: number, c: number) => {
        const pa = Math.abs(b - c);
        const pb = Math.abs(a - c);
        const pc = Math.abs(a + b - 2 * c);
        return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
    };
    let out = 0;
    for (let y = 0; y < height; y++) {
        const base = y * (lineBytes + 1);
        const filterType = inflated[base];
        if (filterType > 4) {
            throw new Error("Unknown PNG filter");
        }
        for (let x = 0; x < lineBytes; x++) {
            const raw = inflated[base + 1 + x];
            const left = x >= bpp ? cur[x - bpp] : 0;
            const up = prev[x];
            const upLeft = x >= bpp ? prev[x - bpp] : 0;
            cur[x] = (raw + (filterType === 0 ? 0 : filterType === 1 ? left : filterType === 2 ? up : filterType === 3 ? (left + up) >> 1 : paeth(left, up, upLeft))) & 0xff;
        }
        for (let x = 0; x < lineBytes; x += bpp) {
            rgb[out++] = cur[x];
            rgb[out++] = cur[x + 1];
            rgb[out++] = cur[x + 2];
        }
        [prev, cur] = [cur, prev];
    }
    return flyxPixelsToTs(rgb);
}

/** Decodes any supported pixel transport (FLYA WebP, FLYX BMP, FLYX PNG) to MPEG-TS. */
async function decodeImageTransport(body: Buffer): Promise<Buffer> {
    if (isWebp(body)) {
        return decodeFlyiaWebp(body);
    }
    if (isBmp(body)) {
        return decodeFlyxBmp(body);
    }
    if (isPng(body)) {
        return decodeFlyxPng(body);
    }
    throw new Error("Unsupported image segment format");
}

function flyiaAlphaToTs(alpha: Buffer): Buffer {
    if (alpha.length < 56 || alpha.toString("latin1", 0, 4) !== "FLYA") {
        throw new Error("WebP has no FLYA alpha marker");
    }
    const payloadLength = alpha.readUInt32BE(8);
    if (payloadLength < 12 || 44 + payloadLength > alpha.length) {
        throw new Error("Invalid FLYA length");
    }
    const payload = alpha.subarray(44, 44 + payloadLength);
    const expected = alpha.subarray(12, 44);
    const actual = crypto.createHash("sha256").update(payload).digest();
    if (!actual.equals(expected)) {
        throw new Error("FLYA checksum mismatch");
    }
    for (let offset = 12; offset < payload.length; offset += 188) {
        if (payload[offset] !== 0x47) {
            throw new Error("Invalid FLYA transport packet");
        }
    }
    return payload.subarray(12); // strip the 12-byte fake-JPEG prefix -> pure MPEG-TS
}

// Loaded lazily so a missing/incompatible sharp install can never crash the whole proxy:
// only FLYA WebP segments need it; every other route keeps working without it.
function loadSharp(): any {
    try {
        // eslint-disable-next-line @typescript-eslint/no-var-requires
        const sharp = require("sharp");
        // Memory profile for small VPSes: no libvips operation cache, single decode
        // thread (segments decode fine serially), sequential reads.
        try {
            sharp.cache(false);
            sharp.concurrency(1);
        } catch {
            // older sharp builds may not expose these; ignore
        }
        return sharp;
    } catch (e: any) {
        throw new Error("sharp is not installed - run 'npm i sharp' to enable FLYA (TokPixelPlayback) segment decoding (" + (e?.message ?? e) + ")");
    }
}

async function decodeFlyiaWebp(webp: Buffer): Promise<Buffer> {
    const sharp = loadSharp();
    // extractChannel(3) = the alpha plane only: 1 byte/pixel instead of 4, bit-exact
    // (verified against the reference PIL decode of the same segments).
    const { data, info } = await sharp(webp, { sequentialRead: true }).extractChannel(3).raw().toBuffer({ resolveWithObject: true });
    if (info.channels !== 1 || data.length !== info.width * info.height) {
        throw new Error("Unexpected alpha channel layout");
    }
    return flyiaAlphaToTs(data);
}

function readAtLeast(stream: NodeJS.ReadableStream, minBytes: number): Promise<Buffer | null> {
    // Reads just enough of a stream to sniff the magic bytes; the rest stays
    // untouched so normal segments can be piped through exactly like before.
    return new Promise((resolve, reject) => {
        const chunks: Buffer[] = [];
        let size = 0;
        const cleanup = () => {
            stream.removeListener("data", onData);
            stream.removeListener("end", onEnd);
            stream.removeListener("error", onError);
        };
        const onData = (chunk: Buffer) => {
            chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
            size += chunk.length;
            if (size >= minBytes) {
                cleanup();
                stream.pause();
                resolve(Buffer.concat(chunks));
            }
        };
        const onEnd = () => {
            cleanup();
            resolve(chunks.length ? Buffer.concat(chunks) : null);
        };
        const onError = (err: Error) => {
            cleanup();
            reject(err);
        };
        stream.on("data", onData);
        stream.on("end", onEnd);
        stream.on("error", onError);
    });
}

async function bufferStream(stream: NodeJS.ReadableStream): Promise<Buffer> {
    const chunks: Buffer[] = [];
    for await (const chunk of stream as any) {
        chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
    }
    return Buffer.concat(chunks);
}

function sendTsSegment(res: http.ServerResponse, ts: Buffer, req?: any): void {
    res.writeHead(200, {
        "content-type": "video/mp2t",
        "content-length": ts.length,
        "access-control-allow-origin": "*",
        "access-control-allow-methods": "*",
        "access-control-allow-headers": "*",
        "cache-control": "public, max-age=86400",
        "accept-ranges": "none",
        "x-ts-proxy-version": PROXY_VERSION,
    });
    if (req?.method === "HEAD") {
        res.end();
        return;
    }
    res.end(ts);
}

/** Headers for non-FLYA pass-through: same header contract as the original proxyTs
 *  (content-type forced to video/mp2t, CORS *), minus hop-by-hop headers, and
 *  cache-control no-store so browsers never keep stale segment bytes (live playlists
 *  reuse segment URLs with changing content).
 *  `keepContentType` is used for images that are genuinely not the FLYA transport:
 *  those must NOT be labelled video/mp2t, because handing raw image bytes to hls.js
 *  labelled as a video segment is what produces the cryptic
 *  "bufferAddCodecError: audio/mpeg;codecs=mp4a.40.2" in the player (hls.js falls
 *  back to its MP3 demuxer on arbitrary bytes). */
function passthroughHeaders(upstreamHeaders: any, keepContentType = false): Record<string, any> {
    const out: Record<string, any> = {};
    for (const [name, value] of Object.entries(upstreamHeaders ?? {})) {
        const key = name.toLowerCase();
        if (["connection", "keep-alive", "proxy-authenticate", "proxy-authorization", "te", "trailer", "transfer-encoding", "upgrade"].includes(key)) {
            continue;
        }
        out[key] = value;
    }
    if (!keepContentType) {
        out["content-type"] = "video/mp2t";
    }
    out["access-control-allow-origin"] = "*";
    out["access-control-allow-methods"] = "*";
    out["access-control-allow-headers"] = "*";
    out["cache-control"] = "no-store";
    out["x-ts-proxy-version"] = PROXY_VERSION;
    return out;
}

function sendPassthroughStream(res: http.ServerResponse, status: number, upstreamHeaders: any, head: Buffer | null, stream: NodeJS.ReadableStream, req?: any): void {
    res.writeHead(status, passthroughHeaders(upstreamHeaders));
    if (req?.method === "HEAD") {
        (stream as any).destroy?.();
        res.end();
        return;
    }
    if (head && head.length) {
        res.write(head);
    }
    stream.pipe(res);
}

function sendPassthroughBody(res: http.ServerResponse, status: number, upstreamHeaders: any, body: Buffer, req?: any, keepContentType = false): void {
    res.writeHead(status, passthroughHeaders(upstreamHeaders, keepContentType));
    if (req?.method === "HEAD") {
        res.end();
        return;
    }
    res.end(body);
}

/* ------------------------------------------------------------------------- *
 * p1 segment-token decryption (TokPixelPlayback scheme, "pixel playlist key")
 *
 * In this scheme the media playlist no longer lists the real segment URLs
 * directly: every segment line is an opaque token
 *
 *     https://<host>/content/p1.<base64url(12-byte IV ‖ ciphertext ‖ 16-byte GCM tag)>
 *
 * The AES-256-GCM key is NOT stored in the playlist. The player obtains it from
 * the playlist fetch and replays it to segment fetches in the Accept header:
 *
 *     Accept: ..., pixel=<base64url(32-byte key)>
 *
 * so the proxy's segment request arrives with the same headers object that the
 * playlist rewrite captured (the client's `headers` JSON param), i.e. the
 * "accept" entry carries `pixel=…` when the player sends one.
 *
 * Decrypting a p1 token with that key yields the real segment URL (an absolute
 * https URL pointing at the image CDN, e.g. p19-ad-site-sign-sg.tiktokcdn.com)
 * — which is then fetched, sniffed, and decoded exactly like a normal segment
 * (FLYX BMP / FLYX PNG / FLYA WebP transport) by the rest of proxyTs.
 *
 * Design constraints:
 *  - Only URLs whose path is /content/p1.<token> are touched. Everything else is
 *    returned UNCHANGED, so non-xpass streams and every other proxy route keep
 *    behaving exactly as before (no behaviour change, no extra requests).
 *  - p2.* (the other observed name) is a pass-through URL and is NOT decrypted.
 *  - No key / bad key → the error is caught in proxyTs, logged as
 *    "p1 segment decrypt error", and a 502 is returned — never a fetch of a URL
 *    that could not be understood.
 *  - The decrypted URL is sanity-checked (must be an absolute https URL) before
 *    it is used, so a malformed token can never make the proxy fetch something
 *    unexpected.
 * ------------------------------------------------------------------------- */

/** Decodes base64url (no padding needed; standard base64 chars are tolerated too). */
function base64UrlToBuffer(value: string): Buffer {
    const b64 = value.replace(/-/g, "+").replace(/_/g, "/");
    return Buffer.from(b64 + "=".repeat((4 - (b64.length % 4)) % 4), "base64");
}

/**
 * Extracts the 32-byte AES key from the `pixel=` parameter of the Accept header.
 * `headers` is the JSON headers object captured from the client request (keys
 * are matched case-insensitively because JSON objects have no case folding).
 */
function pixelKeyFromHeaders(headers: any): Buffer {
    const acceptKey = Object.keys(headers ?? {}).find((k) => k.toLowerCase() === "accept");
    const accept = acceptKey ? String(headers[acceptKey] ?? "") : "";
    const match = accept.match(/pixel=([A-Za-z0-9_-]+)/);
    if (!match) {
        throw new Error("Missing pixel playlist key");
    }
    const key = base64UrlToBuffer(match[1]);
    if (key.length !== 32) {
        throw new Error("Invalid pixel key length");
    }
    return key;
}

/**
 * If `url` is a p1 segment token (/content/p1.<token>), decrypts it with the
 * pixel key from `headers` and returns the real upstream URL. Any other URL is
 * returned exactly as received (this function is the only place the p1 scheme
 * is recognised).
 *
 * Token layout: base64url( IV(12) ‖ ciphertext(n) ‖ GCM tag(16) )  — AES-256-GCM.
 */
function decryptP1Url(url: string, headers: any): string {
    let parsed: URL;
    try {
        parsed = new URL(url);
    } catch {
        return url; // not a URL we understand: leave the upstream code to deal with it
    }

    const match = parsed.pathname.match(/^\/content\/p1\.([A-Za-z0-9_-]+)$/);
    if (!match) {
        return url; // not a p1 token (p2.*, normal segments, keys, maps, ...)
    }

    // A real token is ciphertext of a full CDN URL, so it is far longer than
    // IV+tag (28 bytes). Anything shorter cannot be a token — most likely some
    // unrelated site that happens to have a /content/p1.<x> path — so leave the
    // URL untouched rather than failing the request with "decrypt error".
    const raw = base64UrlToBuffer(match[1]);
    if (raw.length <= 12 + 16) {
        return url;
    }

    const decipher = crypto.createDecipheriv("aes-256-gcm", pixelKeyFromHeaders(headers), raw.subarray(0, 12));
    decipher.setAuthTag(raw.subarray(raw.length - 16));
    const plain = Buffer.concat([decipher.update(raw.subarray(12, raw.length - 16)), decipher.final()]);
    const text = plain.toString("utf8");

    let real: URL;
    try {
        real = new URL(text, parsed);
    } catch {
        throw new Error("Invalid p1 segment URL");
    }
    if (real.protocol !== "https:" || real.username || real.password) {
        throw new Error("Invalid p1 segment URL");
    }
    return real.href;
}

/**
 * @description Proxies TS files. Behaviour is unchanged for everything that is not a
 *              FLYA WebP / FLYX BMP/PNG (TokPixelPlayback transport): upstream
 *              status/content-type is relayed and bytes are streamed straight through.
 *              When the upstream turns out to be a FLYA WebP / FLYX BMP/PNG segment its
 *              payload is decoded into MPEG-TS, cached (FLYA_CACHE_MB, default 64) and
 *              served as video/mp2t.
 *
 *              p1 segments: a `url` whose path is /content/p1.<token> is an encrypted
 *              segment reference (see decryptP1Url above). It is decrypted first, with
 *              the pixel key from the `accept` header, and the real upstream URL is
 *              fetched instead. Any other URL skips this step and behaves exactly as it
 *              always did. If decryption fails (missing/wrong key, corrupt token) the
 *              request is answered with 502 and logged as "p1 segment decrypt error".
 * @param headers JSON headers
 * @param req Client request object
 * @param res Server response object
 */
export async function proxyTs(url: string, headers: any, client: string | null, req, res: http.ServerResponse) {
    // p1 segments carry the real upstream URL as an AES-256-GCM token. Decrypt it
    // (no-op for any URL that is not /content/p1.<token>); a failure here is a
    // client/key problem, not an upstream one, so it is answered immediately.
    try {
        url = decryptP1Url(url, headers);
    } catch (e: any) {
        console.error("p1 segment decrypt error:", e?.message ?? e);
        if (!res.headersSent) {
            res.writeHead(502, { "access-control-allow-origin": "*" });
            res.end("Bad gateway: " + (e?.message ?? "p1 decrypt failed"));
        } else if (!res.writableEnded) {
            res.end();
        }
        return null;
    }

    const cacheKey = `${url}\n${JSON.stringify(headers ?? {})}`;

    const cached = flyiaCacheGet(cacheKey);
    if (cached) {
        return sendTsSegment(res, cached, req);
    }

    try {
        // Follow the 302 to the image CDN server-side; relay non-2xx like the old code did.
        let response: any;
        if (client === "curl") {
            response = await curlFetch(url, {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/80.0.3987.132 Safari/537.36",
                ...headers,
            }, { encoding: "identity", relay: true, maxBuffer: 256 * 1024 * 1024 });
        } else {
            response = await axios.get(url, {
                headers: {
                    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/80.0.3987.132 Safari/537.36",
                    ...headers,
                },
                responseType: "stream",
                maxRedirects: 5,
                validateStatus: () => true,
                decompress: false,
            });
        }

        const status: number = response.status ?? 502;
        const stream: NodeJS.ReadableStream = client === "curl" ? Readable.from(response.body) : (response.data as NodeJS.ReadableStream);
        stream.on?.("error", () => {
            if (!res.writableEnded) {
                res.end();
            }
        });

        // Sniff the first bytes only. Everything that is not a pixel-transport image
        // keeps streaming through with the original latency profile (no buffering,
        // no caching).
        const head = await readAtLeast(stream, 12);

        if (head && (isWebp(head) || isBmp(head) || isPng(head))) {
            // Pixel transport (FLYA WebP alpha / FLYX BMP / FLYX PNG): buffer the
            // body, decode to MPEG-TS, cache. Concurrent requests share one decode.
            let ownBody: Buffer | null = null;
            let work = flyiaInflight.get(cacheKey);
            if (!work) {
                work = (async () => {
                    ownBody = Buffer.concat([head ?? Buffer.alloc(0), await bufferStream(stream)]);
                    return withDecodeSlot(() => decodeImageTransport(ownBody!));
                })().finally(() => flyiaInflight.delete(cacheKey));
                flyiaInflight.set(cacheKey, work);
            } else {
                (stream as any).destroy?.();
            }
            try {
                const ts = await work;
                flyiaCacheSet(cacheKey, ts);
                return sendTsSegment(res, ts, req);
            } catch (e: any) {
                const msg = String(e?.message ?? "");
                // A plain image (valid WebP/BMP/PNG but not carrying a transport
                // marker: no FLYA alpha plane / no FLYX pixel header) is relayed
                // as-is, with its real content-type so nothing downstream mistakes
                // it for playable video.
                const isNotTransportImage = msg.includes("FLYA alpha marker") || msg.includes("Cannot extract channel") || msg.includes("no FLYX media marker");
                if (ownBody && isNotTransportImage) {
                    return sendPassthroughBody(res, status, response.headers, ownBody, req, true);
                }
                // Everything else (sharp missing/crashed, corrupt FLYA/FLYX, wrong
                // BMP/PNG variant) is a server-side failure. NEVER relay the raw
                // image here: served as video/mp2t it reaches hls.js as garbage
                // bytes, whose MP3 probe false-positives on them and the player dies
                // with the misleading "bufferAddCodecError: audio/mpeg;codecs=mp4a.40.2".
                throw e;
            }
        }

        return sendPassthroughStream(res, status, response.headers, head, stream, req);
    } catch (e: any) {
        console.error("ts-proxy upstream error:", e?.message ?? e);
        if (!res.headersSent) {
            res.writeHead(502, { "access-control-allow-origin": "*" });
            res.end("Bad gateway: " + (e?.message ?? "unknown error"));
        } else if (!res.writableEnded) {
            res.end();
        }
        return null;
    }
}

/* ------------------------------------------------------------------------- *
 * MPD (DASH) proxying
 * ------------------------------------------------------------------------- */

const mpdXmlParser = new XMLParser({
    preserveOrder: true,
    ignoreAttributes: false,
    attributeNamePrefix: "@_",
    parseTagValue: false,
    parseAttributeValue: false,
    trimValues: true,
    commentPropName: "#comment",
});

const mpdXmlBuilder = new XMLBuilder({
    preserveOrder: true,
    ignoreAttributes: false,
    attributeNamePrefix: "@_",
    format: false,
    suppressEmptyNode: true,
    commentPropName: "#comment",
});

/** Elements whose attributes hold (possibly relative) URLs, resolved against the base URL of the element they live in. */
const MPD_URL_ATTRS: Record<string, string[]> = {
    SegmentURL: ["media", "index"],
    Initialization: ["sourceURL"],
    RepresentationIndex: ["sourceURL"],
};

/** Elements that can carry their own <BaseURL> (and, except for MPD itself, a SegmentTemplate). */
const MPD_STRUCTURAL_ELEMENTS = ["MPD", "Period", "AdaptationSet", "Representation"];

/** Everything the URL rewriters need to generate proxy URLs: origin headers + the base
 *  URL of this proxy as the client sees it (so manifests work from any host). */
type MpdRewriteContext = { headers: any; proxyBase: string; client: string | null };

/**
 * DASH URL-template tokens: $RepresentationID$, $Number$, $Time$, $Bandwidth$,
 * $SubNumber$ — each optionally carrying a printf-style format tag such as %05d —
 * plus the escaped dollar $$. These must reach the player VERBATIM so it can
 * substitute them: percent-encoding any part of them (e.g. %05d -> %2505d, or
 * $ -> %24) makes the token unrecognizable, so the player would request the
 * literal token string as a filename and the origin would 404.
 */
function encodeTemplateUrl(templateUrl: string): string {
    const tokenRegex = /\$(?:RepresentationID|Number|Time|Bandwidth|SubNumber)(?:%0\d+d)?\$|\$\$/g;
    let out = "";
    let lastIndex = 0;
    let match;
    while ((match = tokenRegex.exec(templateUrl)) !== null) {
        out += encodeURIComponent(templateUrl.slice(lastIndex, match.index));
        out += match[0]; // keep $Token$ / $Token%0Nd$ / $$ verbatim for the player
        lastIndex = match.index + match[0].length;
    }
    out += encodeURIComponent(templateUrl.slice(lastIndex));
    return out;
}

function proxiedSegmentUrl(absoluteUrl: string, ctx: MpdRewriteContext, isTemplate = false): string {
    const encoded = isTemplate ? encodeTemplateUrl(absoluteUrl) : encodeURIComponent(absoluteUrl);
    return `${ctx.proxyBase}/segment-proxy?url=${encoded}&headers=${encodeURIComponent(JSON.stringify(ctx.headers))}${ctx.client ? `&client=${encodeURIComponent(ctx.client)}` : ""}${PROXY_VERSION_QS}`;
}

function proxiedMpdUrl(absoluteUrl: string, ctx: MpdRewriteContext): string {
    return `${ctx.proxyBase}/mpd-proxy?url=${encodeURIComponent(absoluteUrl)}&headers=${encodeURIComponent(JSON.stringify(ctx.headers))}${ctx.client ? `&client=${encodeURIComponent(ctx.client)}` : ""}${PROXY_VERSION_QS}`;
}

function mpdTagOf(node: any): string | null {
    const key = Object.keys(node).find((k) => k !== ":@");
    return key ?? null;
}

function mpdAttrsOf(node: any): Record<string, any> {
    if (!node[":@"]) {
        node[":@"] = {};
    }
    return node[":@"];
}

function mpdGetText(node: any): string | null {
    const tag = mpdTagOf(node);
    if (!tag || !Array.isArray(node[tag])) {
        return null;
    }
    for (const child of node[tag]) {
        if (child && typeof child["#text"] === "string" && child["#text"].trim() !== "") {
            return child["#text"];
        }
    }
    return null;
}

function mpdSetText(node: any, value: string): void {
    const tag = mpdTagOf(node);
    if (!tag) {
        return;
    }
    for (const child of node[tag]) {
        if (child && typeof child["#text"] === "string") {
            child["#text"] = value;
            return;
        }
    }
    node[tag].unshift({ "#text": value });
}

function mpdFindChild(children: any[], tag: string): any | null {
    for (const node of children) {
        if (mpdTagOf(node) === tag) {
            return node;
        }
    }
    return null;
}

/**
 * Resolves the effective base URL of the element owning `children`:
 * its first <BaseURL> child resolved against `parentBase`.
 * (A <Location> is only a reload hint for players, not a base URL, so it is
 * deliberately not part of the chain.)
 */
function mpdResolveBase(children: any[], parentBase: string): string {
    const baseURL = mpdFindChild(children, "BaseURL");
    const baseURLText = baseURL && mpdGetText(baseURL);
    if (baseURLText) {
        try {
            return new URL(baseURLText, parentBase).href;
        } catch {}
    }
    return parentBase;
}

/** Rewrites the media/initialization templates of a SegmentTemplate used by a Representation. */
function rewriteSegmentTemplate(templateNode: any, base: string, ctx: MpdRewriteContext, fallbackTemplate: any | null): void {
    const attrs = mpdAttrsOf(templateNode);
    const fallbackAttrs = fallbackTemplate ? fallbackTemplate[":@"] ?? {} : {};
    for (const attr of ["media", "initialization"]) {
        const value = attrs["@_" + attr] ?? fallbackAttrs["@_" + attr];
        if (typeof value === "string" && value) {
            try {
                attrs["@_" + attr] = proxiedSegmentUrl(new URL(value, base).href, ctx, true);
            } catch {}
        }
    }
}

/** Inserts a cloned SegmentTemplate into a Representation at a schema-friendly position. */
function mpdInsertTemplate(kids: any[], templateNode: any): void {
    let index = 0;
    while (index < kids.length) {
        const tag = mpdTagOf(kids[index]);
        if (tag === "#text" || tag === "#comment" || tag === "BaseURL" || tag === "SubRepresentation") {
            index++;
        } else {
            break;
        }
    }
    kids.splice(index, 0, templateNode);
}

/**
 * Walks the parsed MPD tree and rewrites every URL so playback traffic goes
 * through this proxy.
 *
 * @param children          child nodes of the element being processed
 * @param parentBase        effective base URL of the parent element (used to resolve
 *                          this element's own <BaseURL>/<Location> text)
 * @param ownerBase         effective base URL of the element that owns `children`
 * @param ctx               origin headers + this proxy's base URL as the client sees it
 * @param inheritedTemplate nearest <SegmentTemplate> at this level or above (unrewritten)
 */
function processMpdChildren(children: any[], parentBase: string, ownerBase: string, ctx: MpdRewriteContext, inheritedTemplate: any | null): void {
    for (const node of children) {
        const tag = mpdTagOf(node);
        if (!tag || tag === "#text" || tag === "#comment") {
            continue;
        }
        const kids: any[] = Array.isArray(node[tag]) ? node[tag] : [];

        if (tag === "BaseURL") {
            // Resolves against the parent's base (per the DASH base URL chain).
            const text = mpdGetText(node);
            if (text) {
                try {
                    mpdSetText(node, proxiedSegmentUrl(new URL(text, parentBase).href, ctx));
                } catch {}
            }
            continue;
        }

        if (tag === "Location") {
            const text = mpdGetText(node);
            if (text) {
                try {
                    mpdSetText(node, proxiedMpdUrl(new URL(text, parentBase).href, ctx));
                } catch {}
            }
            continue;
        }

        if (tag === "UTCTiming") {
            const attrs = mpdAttrsOf(node);
            const scheme = String(attrs["@_schemeIdUri"] ?? "");
            if (/^urn:mpeg:dash:utc:http/i.test(scheme) && attrs["@_value"]) {
                try {
                    attrs["@_value"] = proxiedSegmentUrl(new URL(attrs["@_value"], ownerBase).href, ctx);
                } catch {}
            }
            continue;
        }

        if (MPD_STRUCTURAL_ELEMENTS.includes(tag)) {
            const subBase = mpdResolveBase(kids, ownerBase);
            const ownTemplate = mpdFindChild(kids, "SegmentTemplate");
            const effectiveTemplate = ownTemplate ?? inheritedTemplate;

            if (tag === "Representation" && effectiveTemplate) {
                if (ownTemplate) {
                    rewriteSegmentTemplate(ownTemplate, subBase, ctx, inheritedTemplate);
                } else {
                    // The template was declared higher up (Period/AdaptationSet) but
                    // its URLs resolve against THIS representation's base URL (which
                    // may include a <BaseURL> of its own). Clone it down here,
                    // rewritten, so the clone takes precedence over the original.
                    const clone = JSON.parse(JSON.stringify(effectiveTemplate));
                    rewriteSegmentTemplate(clone, subBase, ctx, null);
                    mpdInsertTemplate(kids, clone);
                }
            }

            processMpdChildren(kids, ownerBase, subBase, ctx, effectiveTemplate);
            continue;
        }

        // Any other element: rewrite URL attributes against the owning element's base.
        const urlAttrs = MPD_URL_ATTRS[tag];
        if (urlAttrs) {
            const attrs = mpdAttrsOf(node);
            for (const attr of urlAttrs) {
                const value = attrs["@_" + attr];
                if (typeof value === "string" && value) {
                    try {
                        attrs["@_" + attr] = proxiedSegmentUrl(new URL(value, ownerBase).href, ctx);
                    } catch {}
                }
            }
        }

        processMpdChildren(kids, parentBase, ownerBase, ctx, inheritedTemplate);
    }
}

/**
 * @description Proxies MPD (DASH manifest) files and rewrites all URLs so that
 *              segments, initialization segments and everything else are fetched
 *              through this proxy.
 * @param headers JSON headers
 * @param res Server response object
 */
export async function proxyMPD(url: string, headers: any, client: string | null, req, res: http.ServerResponse) {
    const ctx: MpdRewriteContext = { headers: headers, proxyBase: getProxyBaseUrl(req), client: client };
    let response: any;
    if (client === "curl") {
        response = await curlFetch(url, headers, { encoding: "compressed" }).catch((err) => {
            const message = err?.message ?? "Failed to fetch MPD";
            if (!res.headersSent) {
                res.writeHead(502);
            }
            res.end(message);
            return null;
        });
    } else {
        response = await axios
            .get(url, {
                headers: headers,
                responseType: "text",
                transformResponse: [(data: any) => data],
            })
            .catch((err) => {
                const message = err?.response ? `Upstream responded with status ${err.response.status}` : err?.message ?? "Failed to fetch MPD";
                if (!res.headersSent) {
                    res.writeHead(502);
                }
                res.end(message);
                return null;
            });
    }
    if (!response) {
        return;
    }

    // Use the final URL after redirects as the base for resolving relative URLs.
    const finalUrl: string = client === "curl" ? response.finalUrl || url : response.request?.res?.responseUrl || url;
    const mpd: string = client === "curl" ? response.body.toString("utf8") : response.data;

    let doc: any;
    try {
        doc = mpdXmlParser.parse(mpd);
    } catch (e: any) {
        res.writeHead(502);
        res.end("Failed to parse MPD: " + e.message);
        return;
    }

    try {
        processMpdChildren(doc, finalUrl, finalUrl, ctx, null);
    } catch (e: any) {
        res.writeHead(500);
        res.end("Failed to rewrite MPD: " + e.message);
        return;
    }

    const output = mpdXmlBuilder.build(doc);

    // Removes headers that are not needed for the client.
    ["Access-Control-Allow-Origin", "Access-Control-Allow-Methods", "Access-Control-Allow-Headers", "Access-Control-Max-Age", "Access-Control-Allow-Credentials", "Access-Control-Expose-Headers", "Access-Control-Request-Method", "Access-Control-Request-Headers", "Origin", "Vary", "Referer", "Server", "x-cache", "via", "x-amz-cf-pop", "x-amz-cf-id"].map((header) => res.removeHeader(header));

    // You need these headers so that the client recognizes the response as an MPD.
    res.setHeader("Content-Type", "application/dash+xml");
    res.setHeader("Access-Control-Allow-Origin", "*");
    res.setHeader("Access-Control-Allow-Headers", "*");
    res.setHeader("Access-Control-Allow-Methods", "*");

    res.end(output);
}

/**
 * @description Proxies DASH segments (init .mp4, media .m4s, webm, vtt, ...).
 *              Unlike ts-proxy it keeps the upstream Content-Type and forwards
 *              Range requests, both of which DASH players rely on.
 * @param headers JSON headers
 * @param req Client request object
 * @param res Server response object
 */
export async function proxySegment(url: string, headers: any, client: string | null, req, res: http.ServerResponse) {
    const forceHTTPS = url.startsWith("https://");
    const uri = new URL(url);

    const requestHeaders: Record<string, string> = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/80.0.3987.132 Safari/537.36",
        ...headers,
    };
    // DASH makes heavy use of byte ranges (SegmentBase indexRange, mediaRange, ...).
    if (req.headers.range) {
        requestHeaders["Range"] = req.headers.range as string;
    }

    if (client === "curl") {
        try {
            const result = await curlFetch(url, requestHeaders, {
                method: req.method ?? "GET",
                encoding: "identity",
                relay: true,
                timeoutSec: 120,
                maxBuffer: 256 * 1024 * 1024,
            });
            const outHeaders: Record<string, string> = { ...result.headers };
            if (!outHeaders["content-type"]) {
                outHeaders["content-type"] = "application/octet-stream";
            }
            outHeaders["access-control-allow-origin"] = "*";
            outHeaders["access-control-allow-methods"] = "*";
            outHeaders["access-control-allow-headers"] = "*";
            res.writeHead(result.status ?? 200, outHeaders);
            if (req.method === "HEAD") {
                res.end();
            } else {
                res.end(result.body);
            }
        } catch (e: any) {
            console.error("segment-proxy upstream error:", e?.message ?? e);
            if (!res.headersSent) {
                res.writeHead(502);
                res.end("Bad gateway: " + (e?.message ?? e));
            } else if (!res.writableEnded) {
                res.end();
            }
        }
        return;
    }

    const options = {
        hostname: uri.hostname,
        port: uri.port || undefined,
        path: uri.pathname + uri.search,
        method: req.method,
        headers: requestHeaders,
    };

    const transport = forceHTTPS ? https : http;

    try {
        const proxy = transport.request(options, (r) => {
            // Keep the upstream Content-Type (video/mp4 for init segments,
            // video/iso.segment for .m4s, text/vtt for subtitles, ...).
            if (!r.headers["content-type"]) {
                r.headers["content-type"] = "application/octet-stream";
            }
            r.headers["access-control-allow-origin"] = "*";
            r.headers["access-control-allow-methods"] = "*";
            r.headers["access-control-allow-headers"] = "*";

            res.writeHead(r.statusCode ?? 200, r.headers);
            r.pipe(res, { end: true });
        });

        proxy.on("error", (err) => {
            console.error("segment-proxy upstream error:", err.message);
            if (!res.headersSent) {
                res.writeHead(502);
                res.end("Bad gateway: " + err.message);
            } else if (!res.writableEnded) {
                res.end();
            }
        });

        req.pipe(proxy, { end: true });
    } catch (e: any) {
        res.writeHead(500);
        res.end(e.message);
        return null;
    }
}
