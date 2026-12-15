import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1260 (r : Model) : Yes (asgn r) (seeds 1260) :=
  moveClause r 1260 (sparseMask 0x30903e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq498 r) rfl
  (fun x : q498 r => r.q.back 2 9 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩) h1

theorem seed1261 (r : Model) : Yes (asgn r) (seeds 1261) :=
  moveClause r 1261 (sparseMask 0x86030f) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 ((r.q.sub 2 10 h0))

theorem seed1262 (r : Model) : Yes (asgn r) (seeds 1262) :=
  moveClause r 1262 (sparseMask 0x30f03e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq499 r) rfl
  r.q.asymm 2 10 h0 h1

theorem seed1263 (r : Model) : Yes (asgn r) (seeds 1263) :=
  moveClause r 1263 (sparseMask 0x8c03e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq500 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1264 (r : Model) : Yes (asgn r) (seeds 1264) :=
  moveClause r 1264 (sparseMask 0x12c03e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq500 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed1265 (r : Model) : Yes (asgn r) (seeds 1265) :=
  moveClause r 1265 (sparseMask 0x8b012b03e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq500 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1266 (r : Model) : Yes (asgn r) (seeds 1266) :=
  moveClause r 1266 (sparseMask 0x9003e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq501 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1267 (r : Model) : Yes (asgn r) (seeds 1267) :=
  moveClause r 1267 (sparseMask 0x15803e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq501 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed1268 (r : Model) : Yes (asgn r) (seeds 1268) :=
  moveClause r 1268 (sparseMask 0x8f015703e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq501 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1269 (r : Model) : Yes (asgn r) (seeds 1269) :=
  moveClause r 1269 (sparseMask 0x9403e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq502 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1270 (r : Model) : Yes (asgn r) (seeds 1270) :=
  moveClause r 1270 (sparseMask 0x17e03e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq502 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed1271 (r : Model) : Yes (asgn r) (seeds 1271) :=
  moveClause r 1271 (sparseMask 0x93017d03ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq502 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1272 (r : Model) : Yes (asgn r) (seeds 1272) :=
  moveClause r 1272 (sparseMask 0x9803eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq503 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1273 (r : Model) : Yes (asgn r) (seeds 1273) :=
  moveClause r 1273 (sparseMask 0x19e03eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq503 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed1274 (r : Model) : Yes (asgn r) (seeds 1274) :=
  moveClause r 1274 (sparseMask 0x97019d03ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq503 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1275 (r : Model) : Yes (asgn r) (seeds 1275) :=
  moveClause r 1275 (sparseMask 0x9c03ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq504 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1276 (r : Model) : Yes (asgn r) (seeds 1276) :=
  moveClause r 1276 (sparseMask 0x1b803ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq504 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed1277 (r : Model) : Yes (asgn r) (seeds 1277) :=
  moveClause r 1277 (sparseMask 0x9b01b703ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq504 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1278 (r : Model) : Yes (asgn r) (seeds 1278) :=
  moveClause r 1278 (sparseMask 0x3ed03ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq505 r) rfl
  let h1 := neg h (eq504 r) rfl
  h0.1 h1

theorem seed1279 (r : Model) : Yes (asgn r) (seeds 1279) :=
  moveClause r 1279 (sparseMask 0x3eb03ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq505 r) rfl
  let h1 := neg h (eq503 r) rfl
  h0.2.1 h1

theorem seed1280 (r : Model) : Yes (asgn r) (seeds 1280) :=
  moveClause r 1280 (sparseMask 0x3e903ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq505 r) rfl
  let h1 := neg h (eq502 r) rfl
  h0.2.2.1 h1

theorem seed1281 (r : Model) : Yes (asgn r) (seeds 1281) :=
  moveClause r 1281 (sparseMask 0x3e703ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq505 r) rfl
  let h1 := neg h (eq501 r) rfl
  h0.2.2.2.1 h1

theorem seed1282 (r : Model) : Yes (asgn r) (seeds 1282) :=
  moveClause r 1282 (sparseMask 0x3e503ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq505 r) rfl
  let h1 := neg h (eq500 r) rfl
  h0.2.2.2.2 h1

theorem seed1283 (r : Model) : Yes (asgn r) (seeds 1283) :=
  moveClause r 1283 (sparseMask 0x3e603e803ea03ec03ee03f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq505 r) rfl
  let h1 := pos h (eq504 r) rfl
  let h2 := pos h (eq503 r) rfl
  let h3 := pos h (eq502 r) rfl
  let h4 := pos h (eq501 r) rfl
  let h5 := pos h (eq500 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1284 (r : Model) : Yes (asgn r) (seeds 1284) :=
  moveClause r 1284 (sparseMask 0x30f03f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := pos h (eq505 r) rfl
  h1 ⟨(fun x : q504 r => r.q.forward 2 10 9 h0 x.1 x.2),(fun x : q503 r => r.q.forward 2 10 8 h0 x.1 x.2),(fun x : q502 r => r.q.forward 2 10 7 h0 x.1 x.2),(fun x : q501 r => r.q.forward 2 10 6 h0 x.1 x.2),(fun x : q500 r => r.q.forward 2 10 5 h0 x.1 x.2)⟩

theorem seed1285 (r : Model) : Yes (asgn r) (seeds 1285) :=
  moveClause r 1285 (sparseMask 0xa800a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 (swap r 3 0 (r.q.sub 3 0 h0))

theorem seed1286 (r : Model) : Yes (asgn r) (seeds 1286) :=
  moveClause r 1286 (sparseMask 0xa500a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := neg h (eq84 r) rfl
  r.q.asymm 3 0 h0 h1

theorem seed1287 (r : Model) : Yes (asgn r) (seeds 1287) :=
  moveClause r 1287 (sparseMask 0x3003f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq506 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.1

theorem seed1288 (r : Model) : Yes (asgn r) (seeds 1288) :=
  moveClause r 1288 (sparseMask 0xc603f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq506 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2

theorem seed1289 (r : Model) : Yes (asgn r) (seeds 1289) :=
  moveClause r 1289 (sparseMask 0x2f00c503f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq506 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := neg h (eq100 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1290 (r : Model) : Yes (asgn r) (seeds 1290) :=
  moveClause r 1290 (sparseMask 0x3a03f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq507 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.1

theorem seed1291 (r : Model) : Yes (asgn r) (seeds 1291) :=
  moveClause r 1291 (sparseMask 0xca03f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq507 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed1292 (r : Model) : Yes (asgn r) (seeds 1292) :=
  moveClause r 1292 (sparseMask 0x3900c903f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq507 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1293 (r : Model) : Yes (asgn r) (seeds 1293) :=
  moveClause r 1293 (sparseMask 0x4403f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq508 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.1

theorem seed1294 (r : Model) : Yes (asgn r) (seeds 1294) :=
  moveClause r 1294 (sparseMask 0xce03f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq508 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed1295 (r : Model) : Yes (asgn r) (seeds 1295) :=
  moveClause r 1295 (sparseMask 0x4300cd03f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq508 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1296 (r : Model) : Yes (asgn r) (seeds 1296) :=
  moveClause r 1296 (sparseMask 0x4e03f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq509 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed1297 (r : Model) : Yes (asgn r) (seeds 1297) :=
  moveClause r 1297 (sparseMask 0xd203f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq509 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed1298 (r : Model) : Yes (asgn r) (seeds 1298) :=
  moveClause r 1298 (sparseMask 0x4d00d103f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq509 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1299 (r : Model) : Yes (asgn r) (seeds 1299) :=
  moveClause r 1299 (sparseMask 0x5803f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq510 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed1300 (r : Model) : Yes (asgn r) (seeds 1300) :=
  moveClause r 1300 (sparseMask 0xd603f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq510 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed1301 (r : Model) : Yes (asgn r) (seeds 1301) :=
  moveClause r 1301 (sparseMask 0x5700d503fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq510 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1302 (r : Model) : Yes (asgn r) (seeds 1302) :=
  moveClause r 1302 (sparseMask 0x6203fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq511 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed1303 (r : Model) : Yes (asgn r) (seeds 1303) :=
  moveClause r 1303 (sparseMask 0xda03fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq511 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed1304 (r : Model) : Yes (asgn r) (seeds 1304) :=
  moveClause r 1304 (sparseMask 0x6100d903fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq511 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1305 (r : Model) : Yes (asgn r) (seeds 1305) :=
  moveClause r 1305 (sparseMask 0x3fb03fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq511 r) rfl
  h0.1 h1

theorem seed1306 (r : Model) : Yes (asgn r) (seeds 1306) :=
  moveClause r 1306 (sparseMask 0x3f903fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq510 r) rfl
  h0.2.1 h1

theorem seed1307 (r : Model) : Yes (asgn r) (seeds 1307) :=
  moveClause r 1307 (sparseMask 0x3f703fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq509 r) rfl
  h0.2.2.1 h1

theorem seed1308 (r : Model) : Yes (asgn r) (seeds 1308) :=
  moveClause r 1308 (sparseMask 0x3f503fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq508 r) rfl
  h0.2.2.2.1 h1

theorem seed1309 (r : Model) : Yes (asgn r) (seeds 1309) :=
  moveClause r 1309 (sparseMask 0x3f303fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq507 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1310 (r : Model) : Yes (asgn r) (seeds 1310) :=
  moveClause r 1310 (sparseMask 0x3f103fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq512 r) rfl
  let h1 := neg h (eq506 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1311 (r : Model) : Yes (asgn r) (seeds 1311) :=
  moveClause r 1311 (sparseMask 0x3f203f403f603f803fa03fc03fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq512 r) rfl
  let h1 := pos h (eq511 r) rfl
  let h2 := pos h (eq510 r) rfl
  let h3 := pos h (eq509 r) rfl
  let h4 := pos h (eq508 r) rfl
  let h5 := pos h (eq507 r) rfl
  let h6 := pos h (eq506 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1312 (r : Model) : Yes (asgn r) (seeds 1312) :=
  moveClause r 1312 (sparseMask 0xa903fe) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := pos h (eq512 r) rfl
  h1 ⟨(fun x : q511 r => r.q.forward 3 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q510 r => r.q.forward 3 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q509 r => r.q.forward 3 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q508 r => r.q.forward 3 0 7 h0 x.2 (swap r 0 7 x.1)),(fun x : q507 r => r.q.forward 3 0 6 h0 x.2 (swap r 0 6 x.1)),(fun x : q506 r => r.q.forward 3 0 5 h0 x.2 (swap r 0 5 x.1))⟩

theorem seed1313 (r : Model) : Yes (asgn r) (seeds 1313) :=
  moveClause r 1313 (sparseMask 0x3ff0401) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq513 r) rfl
  h0.1 h1

theorem seed1314 (r : Model) : Yes (asgn r) (seeds 1314) :=
  moveClause r 1314 (sparseMask 0xac0401) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed1315 (r : Model) : Yes (asgn r) (seeds 1315) :=
  moveClause r 1315 (sparseMask 0xab04000402) (by decide +kernel) fun h =>
  let h0 := pos h (eq514 r) rfl
  let h1 := pos h (eq513 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1316 (r : Model) : Yes (asgn r) (seeds 1316) :=
  moveClause r 1316 (sparseMask 0x80403) (by decide +kernel) fun h =>
  let h0 := neg h (eq515 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed1317 (r : Model) : Yes (asgn r) (seeds 1317) :=
  moveClause r 1317 (sparseMask 0x4020403) (by decide +kernel) fun h =>
  let h0 := neg h (eq515 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.2

theorem seed1318 (r : Model) : Yes (asgn r) (seeds 1318) :=
  moveClause r 1318 (sparseMask 0x704010404) (by decide +kernel) fun h =>
  let h0 := pos h (eq515 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq514 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1319 (r : Model) : Yes (asgn r) (seeds 1319) :=
  moveClause r 1319 (sparseMask 0x4050407) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq516 r) rfl
  h0.1 h1

theorem seed1320 (r : Model) : Yes (asgn r) (seeds 1320) :=
  moveClause r 1320 (sparseMask 0xb00407) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed1321 (r : Model) : Yes (asgn r) (seeds 1321) :=
  moveClause r 1321 (sparseMask 0xaf04060408) (by decide +kernel) fun h =>
  let h0 := pos h (eq517 r) rfl
  let h1 := pos h (eq516 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1322 (r : Model) : Yes (asgn r) (seeds 1322) :=
  moveClause r 1322 (sparseMask 0xe0409) (by decide +kernel) fun h =>
  let h0 := neg h (eq518 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed1323 (r : Model) : Yes (asgn r) (seeds 1323) :=
  moveClause r 1323 (sparseMask 0x4080409) (by decide +kernel) fun h =>
  let h0 := neg h (eq518 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.2

theorem seed1324 (r : Model) : Yes (asgn r) (seeds 1324) :=
  moveClause r 1324 (sparseMask 0xd0407040a) (by decide +kernel) fun h =>
  let h0 := pos h (eq518 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq517 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1325 (r : Model) : Yes (asgn r) (seeds 1325) :=
  moveClause r 1325 (sparseMask 0x40b040d) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq519 r) rfl
  h0.1 h1

theorem seed1326 (r : Model) : Yes (asgn r) (seeds 1326) :=
  moveClause r 1326 (sparseMask 0xb4040d) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed1327 (r : Model) : Yes (asgn r) (seeds 1327) :=
  moveClause r 1327 (sparseMask 0xb3040c040e) (by decide +kernel) fun h =>
  let h0 := pos h (eq520 r) rfl
  let h1 := pos h (eq519 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1328 (r : Model) : Yes (asgn r) (seeds 1328) :=
  moveClause r 1328 (sparseMask 0x14040f) (by decide +kernel) fun h =>
  let h0 := neg h (eq521 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed1329 (r : Model) : Yes (asgn r) (seeds 1329) :=
  moveClause r 1329 (sparseMask 0x40e040f) (by decide +kernel) fun h =>
  let h0 := neg h (eq521 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1330 (r : Model) : Yes (asgn r) (seeds 1330) :=
  moveClause r 1330 (sparseMask 0x13040d0410) (by decide +kernel) fun h =>
  let h0 := pos h (eq521 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1331 (r : Model) : Yes (asgn r) (seeds 1331) :=
  moveClause r 1331 (sparseMask 0x4110413) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq522 r) rfl
  h0.1 h1

theorem seed1332 (r : Model) : Yes (asgn r) (seeds 1332) :=
  moveClause r 1332 (sparseMask 0xb80413) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed1333 (r : Model) : Yes (asgn r) (seeds 1333) :=
  moveClause r 1333 (sparseMask 0xb704120414) (by decide +kernel) fun h =>
  let h0 := pos h (eq523 r) rfl
  let h1 := pos h (eq522 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1334 (r : Model) : Yes (asgn r) (seeds 1334) :=
  moveClause r 1334 (sparseMask 0x1a0415) (by decide +kernel) fun h =>
  let h0 := neg h (eq524 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed1335 (r : Model) : Yes (asgn r) (seeds 1335) :=
  moveClause r 1335 (sparseMask 0x4140415) (by decide +kernel) fun h =>
  let h0 := neg h (eq524 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1336 (r : Model) : Yes (asgn r) (seeds 1336) :=
  moveClause r 1336 (sparseMask 0x1904130416) (by decide +kernel) fun h =>
  let h0 := pos h (eq524 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1337 (r : Model) : Yes (asgn r) (seeds 1337) :=
  moveClause r 1337 (sparseMask 0x4170419) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq525 r) rfl
  h0.1 h1

theorem seed1338 (r : Model) : Yes (asgn r) (seeds 1338) :=
  moveClause r 1338 (sparseMask 0xbc0419) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed1339 (r : Model) : Yes (asgn r) (seeds 1339) :=
  moveClause r 1339 (sparseMask 0xbb0418041a) (by decide +kernel) fun h =>
  let h0 := pos h (eq526 r) rfl
  let h1 := pos h (eq525 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1340 (r : Model) : Yes (asgn r) (seeds 1340) :=
  moveClause r 1340 (sparseMask 0x20041b) (by decide +kernel) fun h =>
  let h0 := neg h (eq527 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed1341 (r : Model) : Yes (asgn r) (seeds 1341) :=
  moveClause r 1341 (sparseMask 0x41a041b) (by decide +kernel) fun h =>
  let h0 := neg h (eq527 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1342 (r : Model) : Yes (asgn r) (seeds 1342) :=
  moveClause r 1342 (sparseMask 0x1f0419041c) (by decide +kernel) fun h =>
  let h0 := pos h (eq527 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1343 (r : Model) : Yes (asgn r) (seeds 1343) :=
  moveClause r 1343 (sparseMask 0x41d041f) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq528 r) rfl
  h0.1 h1

theorem seed1344 (r : Model) : Yes (asgn r) (seeds 1344) :=
  moveClause r 1344 (sparseMask 0xc0041f) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed1345 (r : Model) : Yes (asgn r) (seeds 1345) :=
  moveClause r 1345 (sparseMask 0xbf041e0420) (by decide +kernel) fun h =>
  let h0 := pos h (eq529 r) rfl
  let h1 := pos h (eq528 r) rfl
  let h2 := neg h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1346 (r : Model) : Yes (asgn r) (seeds 1346) :=
  moveClause r 1346 (sparseMask 0x260421) (by decide +kernel) fun h =>
  let h0 := neg h (eq530 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed1347 (r : Model) : Yes (asgn r) (seeds 1347) :=
  moveClause r 1347 (sparseMask 0x4200421) (by decide +kernel) fun h =>
  let h0 := neg h (eq530 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1348 (r : Model) : Yes (asgn r) (seeds 1348) :=
  moveClause r 1348 (sparseMask 0x25041f0422) (by decide +kernel) fun h =>
  let h0 := pos h (eq530 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1349 (r : Model) : Yes (asgn r) (seeds 1349) :=
  moveClause r 1349 (sparseMask 0x4210423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq530 r) rfl
  h0.1 h1

theorem seed1350 (r : Model) : Yes (asgn r) (seeds 1350) :=
  moveClause r 1350 (sparseMask 0x41b0423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq527 r) rfl
  h0.2.1 h1

theorem seed1351 (r : Model) : Yes (asgn r) (seeds 1351) :=
  moveClause r 1351 (sparseMask 0x4150423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq524 r) rfl
  h0.2.2.1 h1

theorem seed1352 (r : Model) : Yes (asgn r) (seeds 1352) :=
  moveClause r 1352 (sparseMask 0x40f0423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq521 r) rfl
  h0.2.2.2.1 h1

theorem seed1353 (r : Model) : Yes (asgn r) (seeds 1353) :=
  moveClause r 1353 (sparseMask 0x4090423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq518 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1354 (r : Model) : Yes (asgn r) (seeds 1354) :=
  moveClause r 1354 (sparseMask 0x4030423) (by decide +kernel) fun h =>
  let h0 := neg h (eq531 r) rfl
  let h1 := neg h (eq515 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1355 (r : Model) : Yes (asgn r) (seeds 1355) :=
  moveClause r 1355 (sparseMask 0x404040a04100416041c04220424) (by decide +kernel) fun h =>
  let h0 := pos h (eq531 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq521 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1356 (r : Model) : Yes (asgn r) (seeds 1356) :=
  moveClause r 1356 (sparseMask 0xa90424) (by decide +kernel) fun h =>
  let h0 := neg h (eq86 r) rfl
  let h1 := pos h (eq531 r) rfl
  h1 ⟨(fun x : q530 r => r.q.back 3 0 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q527 r => r.q.back 3 0 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q524 r => r.q.back 3 0 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q521 r => r.q.back 3 0 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩),(fun x : q518 r => r.q.back 3 0 6 h0 x.1 ⟨(swap r 3 6 x.2.2),x.2.1⟩),(fun x : q515 r => r.q.back 3 0 5 h0 x.1 ⟨(swap r 3 5 x.2.2),x.2.1⟩)⟩

theorem seed1357 (r : Model) : Yes (asgn r) (seeds 1357) :=
  moveClause r 1357 (sparseMask 0x2280229) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 (swap r 3 1 (r.q.sub 3 1 h0))

theorem seed1358 (r : Model) : Yes (asgn r) (seeds 1358) :=
  moveClause r 1358 (sparseMask 0x2250229) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq276 r) rfl
  r.q.asymm 3 1 h0 h1

theorem seed1359 (r : Model) : Yes (asgn r) (seeds 1359) :=
  moveClause r 1359 (sparseMask 0xa0425) (by decide +kernel) fun h =>
  let h0 := neg h (eq532 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.1

theorem seed1360 (r : Model) : Yes (asgn r) (seeds 1360) :=
  moveClause r 1360 (sparseMask 0xc60425) (by decide +kernel) fun h =>
  let h0 := neg h (eq532 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2

theorem seed1361 (r : Model) : Yes (asgn r) (seeds 1361) :=
  moveClause r 1361 (sparseMask 0x900c50426) (by decide +kernel) fun h =>
  let h0 := pos h (eq532 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := neg h (eq100 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1362 (r : Model) : Yes (asgn r) (seeds 1362) :=
  moveClause r 1362 (sparseMask 0x100427) (by decide +kernel) fun h =>
  let h0 := neg h (eq533 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.1

theorem seed1363 (r : Model) : Yes (asgn r) (seeds 1363) :=
  moveClause r 1363 (sparseMask 0xca0427) (by decide +kernel) fun h =>
  let h0 := neg h (eq533 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed1364 (r : Model) : Yes (asgn r) (seeds 1364) :=
  moveClause r 1364 (sparseMask 0xf00c90428) (by decide +kernel) fun h =>
  let h0 := pos h (eq533 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1365 (r : Model) : Yes (asgn r) (seeds 1365) :=
  moveClause r 1365 (sparseMask 0x160429) (by decide +kernel) fun h =>
  let h0 := neg h (eq534 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.1

theorem seed1366 (r : Model) : Yes (asgn r) (seeds 1366) :=
  moveClause r 1366 (sparseMask 0xce0429) (by decide +kernel) fun h =>
  let h0 := neg h (eq534 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed1367 (r : Model) : Yes (asgn r) (seeds 1367) :=
  moveClause r 1367 (sparseMask 0x1500cd042a) (by decide +kernel) fun h =>
  let h0 := pos h (eq534 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1368 (r : Model) : Yes (asgn r) (seeds 1368) :=
  moveClause r 1368 (sparseMask 0x1c042b) (by decide +kernel) fun h =>
  let h0 := neg h (eq535 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed1369 (r : Model) : Yes (asgn r) (seeds 1369) :=
  moveClause r 1369 (sparseMask 0xd2042b) (by decide +kernel) fun h =>
  let h0 := neg h (eq535 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed1370 (r : Model) : Yes (asgn r) (seeds 1370) :=
  moveClause r 1370 (sparseMask 0x1b00d1042c) (by decide +kernel) fun h =>
  let h0 := pos h (eq535 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1371 (r : Model) : Yes (asgn r) (seeds 1371) :=
  moveClause r 1371 (sparseMask 0x22042d) (by decide +kernel) fun h =>
  let h0 := neg h (eq536 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed1372 (r : Model) : Yes (asgn r) (seeds 1372) :=
  moveClause r 1372 (sparseMask 0xd6042d) (by decide +kernel) fun h =>
  let h0 := neg h (eq536 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed1373 (r : Model) : Yes (asgn r) (seeds 1373) :=
  moveClause r 1373 (sparseMask 0x2100d5042e) (by decide +kernel) fun h =>
  let h0 := pos h (eq536 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1374 (r : Model) : Yes (asgn r) (seeds 1374) :=
  moveClause r 1374 (sparseMask 0x28042f) (by decide +kernel) fun h =>
  let h0 := neg h (eq537 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed1375 (r : Model) : Yes (asgn r) (seeds 1375) :=
  moveClause r 1375 (sparseMask 0xda042f) (by decide +kernel) fun h =>
  let h0 := neg h (eq537 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed1376 (r : Model) : Yes (asgn r) (seeds 1376) :=
  moveClause r 1376 (sparseMask 0x2700d90430) (by decide +kernel) fun h =>
  let h0 := pos h (eq537 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1377 (r : Model) : Yes (asgn r) (seeds 1377) :=
  moveClause r 1377 (sparseMask 0x42f0431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq537 r) rfl
  h0.1 h1

theorem seed1378 (r : Model) : Yes (asgn r) (seeds 1378) :=
  moveClause r 1378 (sparseMask 0x42d0431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq536 r) rfl
  h0.2.1 h1

theorem seed1379 (r : Model) : Yes (asgn r) (seeds 1379) :=
  moveClause r 1379 (sparseMask 0x42b0431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq535 r) rfl
  h0.2.2.1 h1

theorem seed1380 (r : Model) : Yes (asgn r) (seeds 1380) :=
  moveClause r 1380 (sparseMask 0x4290431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq534 r) rfl
  h0.2.2.2.1 h1

theorem seed1381 (r : Model) : Yes (asgn r) (seeds 1381) :=
  moveClause r 1381 (sparseMask 0x4270431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq533 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1382 (r : Model) : Yes (asgn r) (seeds 1382) :=
  moveClause r 1382 (sparseMask 0x4250431) (by decide +kernel) fun h =>
  let h0 := neg h (eq538 r) rfl
  let h1 := neg h (eq532 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1383 (r : Model) : Yes (asgn r) (seeds 1383) :=
  moveClause r 1383 (sparseMask 0x4260428042a042c042e04300432) (by decide +kernel) fun h =>
  let h0 := pos h (eq538 r) rfl
  let h1 := pos h (eq537 r) rfl
  let h2 := pos h (eq536 r) rfl
  let h3 := pos h (eq535 r) rfl
  let h4 := pos h (eq534 r) rfl
  let h5 := pos h (eq533 r) rfl
  let h6 := pos h (eq532 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1384 (r : Model) : Yes (asgn r) (seeds 1384) :=
  moveClause r 1384 (sparseMask 0x2290432) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := pos h (eq538 r) rfl
  h1 ⟨(fun x : q537 r => r.q.forward 3 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q536 r => r.q.forward 3 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q535 r => r.q.forward 3 1 8 h0 x.2 (swap r 1 8 x.1)),(fun x : q534 r => r.q.forward 3 1 7 h0 x.2 (swap r 1 7 x.1)),(fun x : q533 r => r.q.forward 3 1 6 h0 x.2 (swap r 1 6 x.1)),(fun x : q532 r => r.q.forward 3 1 5 h0 x.2 (swap r 1 5 x.1))⟩

theorem seed1385 (r : Model) : Yes (asgn r) (seeds 1385) :=
  moveClause r 1385 (sparseMask 0x2e0433) (by decide +kernel) fun h =>
  let h0 := neg h (eq539 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed1386 (r : Model) : Yes (asgn r) (seeds 1386) :=
  moveClause r 1386 (sparseMask 0x4020433) (by decide +kernel) fun h =>
  let h0 := neg h (eq539 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.2

theorem seed1387 (r : Model) : Yes (asgn r) (seeds 1387) :=
  moveClause r 1387 (sparseMask 0x2d04010434) (by decide +kernel) fun h =>
  let h0 := pos h (eq539 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq514 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1388 (r : Model) : Yes (asgn r) (seeds 1388) :=
  moveClause r 1388 (sparseMask 0x380435) (by decide +kernel) fun h =>
  let h0 := neg h (eq540 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed1389 (r : Model) : Yes (asgn r) (seeds 1389) :=
  moveClause r 1389 (sparseMask 0x4080435) (by decide +kernel) fun h =>
  let h0 := neg h (eq540 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.2

theorem seed1390 (r : Model) : Yes (asgn r) (seeds 1390) :=
  moveClause r 1390 (sparseMask 0x3704070436) (by decide +kernel) fun h =>
  let h0 := pos h (eq540 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq517 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1391 (r : Model) : Yes (asgn r) (seeds 1391) :=
  moveClause r 1391 (sparseMask 0x420437) (by decide +kernel) fun h =>
  let h0 := neg h (eq541 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed1392 (r : Model) : Yes (asgn r) (seeds 1392) :=
  moveClause r 1392 (sparseMask 0x40e0437) (by decide +kernel) fun h =>
  let h0 := neg h (eq541 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.2

theorem seed1393 (r : Model) : Yes (asgn r) (seeds 1393) :=
  moveClause r 1393 (sparseMask 0x41040d0438) (by decide +kernel) fun h =>
  let h0 := pos h (eq541 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq520 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1394 (r : Model) : Yes (asgn r) (seeds 1394) :=
  moveClause r 1394 (sparseMask 0x4c0439) (by decide +kernel) fun h =>
  let h0 := neg h (eq542 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed1395 (r : Model) : Yes (asgn r) (seeds 1395) :=
  moveClause r 1395 (sparseMask 0x4140439) (by decide +kernel) fun h =>
  let h0 := neg h (eq542 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1396 (r : Model) : Yes (asgn r) (seeds 1396) :=
  moveClause r 1396 (sparseMask 0x4b0413043a) (by decide +kernel) fun h =>
  let h0 := pos h (eq542 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1397 (r : Model) : Yes (asgn r) (seeds 1397) :=
  moveClause r 1397 (sparseMask 0x56043b) (by decide +kernel) fun h =>
  let h0 := neg h (eq543 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed1398 (r : Model) : Yes (asgn r) (seeds 1398) :=
  moveClause r 1398 (sparseMask 0x41a043b) (by decide +kernel) fun h =>
  let h0 := neg h (eq543 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1399 (r : Model) : Yes (asgn r) (seeds 1399) :=
  moveClause r 1399 (sparseMask 0x550419043c) (by decide +kernel) fun h =>
  let h0 := pos h (eq543 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1400 (r : Model) : Yes (asgn r) (seeds 1400) :=
  moveClause r 1400 (sparseMask 0x60043d) (by decide +kernel) fun h =>
  let h0 := neg h (eq544 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed1401 (r : Model) : Yes (asgn r) (seeds 1401) :=
  moveClause r 1401 (sparseMask 0x420043d) (by decide +kernel) fun h =>
  let h0 := neg h (eq544 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1402 (r : Model) : Yes (asgn r) (seeds 1402) :=
  moveClause r 1402 (sparseMask 0x5f041f043e) (by decide +kernel) fun h =>
  let h0 := pos h (eq544 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1403 (r : Model) : Yes (asgn r) (seeds 1403) :=
  moveClause r 1403 (sparseMask 0x43d043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq544 r) rfl
  h0.1 h1

theorem seed1404 (r : Model) : Yes (asgn r) (seeds 1404) :=
  moveClause r 1404 (sparseMask 0x43b043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq543 r) rfl
  h0.2.1 h1

theorem seed1405 (r : Model) : Yes (asgn r) (seeds 1405) :=
  moveClause r 1405 (sparseMask 0x439043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq542 r) rfl
  h0.2.2.1 h1

theorem seed1406 (r : Model) : Yes (asgn r) (seeds 1406) :=
  moveClause r 1406 (sparseMask 0x437043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq541 r) rfl
  h0.2.2.2.1 h1

theorem seed1407 (r : Model) : Yes (asgn r) (seeds 1407) :=
  moveClause r 1407 (sparseMask 0x435043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq540 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1408 (r : Model) : Yes (asgn r) (seeds 1408) :=
  moveClause r 1408 (sparseMask 0x433043f) (by decide +kernel) fun h =>
  let h0 := neg h (eq545 r) rfl
  let h1 := neg h (eq539 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1409 (r : Model) : Yes (asgn r) (seeds 1409) :=
  moveClause r 1409 (sparseMask 0x43404360438043a043c043e0440) (by decide +kernel) fun h =>
  let h0 := pos h (eq545 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq541 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1410 (r : Model) : Yes (asgn r) (seeds 1410) :=
  moveClause r 1410 (sparseMask 0x2290440) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := pos h (eq545 r) rfl
  h1 ⟨(fun x : q544 r => r.q.back 3 1 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q543 r => r.q.back 3 1 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q542 r => r.q.back 3 1 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩),(fun x : q541 r => r.q.back 3 1 7 h0 x.1 ⟨(swap r 3 7 x.2.2),x.2.1⟩),(fun x : q540 r => r.q.back 3 1 6 h0 x.1 ⟨(swap r 3 6 x.2.2),x.2.1⟩),(fun x : q539 r => r.q.back 3 1 5 h0 x.1 ⟨(swap r 3 5 x.2.2),x.2.1⟩)⟩

theorem seed1411 (r : Model) : Yes (asgn r) (seeds 1411) :=
  moveClause r 1411 (sparseMask 0x3360337) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 (swap r 3 2 (r.q.sub 3 2 h0))

theorem seed1412 (r : Model) : Yes (asgn r) (seeds 1412) :=
  moveClause r 1412 (sparseMask 0x3330337) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := neg h (eq411 r) rfl
  r.q.asymm 3 2 h0 h1

theorem seed1413 (r : Model) : Yes (asgn r) (seeds 1413) :=
  moveClause r 1413 (sparseMask 0x720441) (by decide +kernel) fun h =>
  let h0 := neg h (eq546 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.1

theorem seed1414 (r : Model) : Yes (asgn r) (seeds 1414) :=
  moveClause r 1414 (sparseMask 0xc60441) (by decide +kernel) fun h =>
  let h0 := neg h (eq546 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2

theorem seed1415 (r : Model) : Yes (asgn r) (seeds 1415) :=
  moveClause r 1415 (sparseMask 0x7100c50442) (by decide +kernel) fun h =>
  let h0 := pos h (eq546 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := neg h (eq100 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1416 (r : Model) : Yes (asgn r) (seeds 1416) :=
  moveClause r 1416 (sparseMask 0x760443) (by decide +kernel) fun h =>
  let h0 := neg h (eq547 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.1

theorem seed1417 (r : Model) : Yes (asgn r) (seeds 1417) :=
  moveClause r 1417 (sparseMask 0xca0443) (by decide +kernel) fun h =>
  let h0 := neg h (eq547 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed1418 (r : Model) : Yes (asgn r) (seeds 1418) :=
  moveClause r 1418 (sparseMask 0x7500c90444) (by decide +kernel) fun h =>
  let h0 := pos h (eq547 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1419 (r : Model) : Yes (asgn r) (seeds 1419) :=
  moveClause r 1419 (sparseMask 0x7a0445) (by decide +kernel) fun h =>
  let h0 := neg h (eq548 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.1

theorem seed1420 (r : Model) : Yes (asgn r) (seeds 1420) :=
  moveClause r 1420 (sparseMask 0xce0445) (by decide +kernel) fun h =>
  let h0 := neg h (eq548 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed1421 (r : Model) : Yes (asgn r) (seeds 1421) :=
  moveClause r 1421 (sparseMask 0x7900cd0446) (by decide +kernel) fun h =>
  let h0 := pos h (eq548 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1422 (r : Model) : Yes (asgn r) (seeds 1422) :=
  moveClause r 1422 (sparseMask 0x7e0447) (by decide +kernel) fun h =>
  let h0 := neg h (eq549 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.1

theorem seed1423 (r : Model) : Yes (asgn r) (seeds 1423) :=
  moveClause r 1423 (sparseMask 0xd20447) (by decide +kernel) fun h =>
  let h0 := neg h (eq549 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed1424 (r : Model) : Yes (asgn r) (seeds 1424) :=
  moveClause r 1424 (sparseMask 0x7d00d10448) (by decide +kernel) fun h =>
  let h0 := pos h (eq549 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1425 (r : Model) : Yes (asgn r) (seeds 1425) :=
  moveClause r 1425 (sparseMask 0x820449) (by decide +kernel) fun h =>
  let h0 := neg h (eq550 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed1426 (r : Model) : Yes (asgn r) (seeds 1426) :=
  moveClause r 1426 (sparseMask 0xd60449) (by decide +kernel) fun h =>
  let h0 := neg h (eq550 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed1427 (r : Model) : Yes (asgn r) (seeds 1427) :=
  moveClause r 1427 (sparseMask 0x8100d5044a) (by decide +kernel) fun h =>
  let h0 := pos h (eq550 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1428 (r : Model) : Yes (asgn r) (seeds 1428) :=
  moveClause r 1428 (sparseMask 0x86044b) (by decide +kernel) fun h =>
  let h0 := neg h (eq551 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed1429 (r : Model) : Yes (asgn r) (seeds 1429) :=
  moveClause r 1429 (sparseMask 0xda044b) (by decide +kernel) fun h =>
  let h0 := neg h (eq551 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed1430 (r : Model) : Yes (asgn r) (seeds 1430) :=
  moveClause r 1430 (sparseMask 0x8500d9044c) (by decide +kernel) fun h =>
  let h0 := pos h (eq551 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1431 (r : Model) : Yes (asgn r) (seeds 1431) :=
  moveClause r 1431 (sparseMask 0x44b044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq551 r) rfl
  h0.1 h1

theorem seed1432 (r : Model) : Yes (asgn r) (seeds 1432) :=
  moveClause r 1432 (sparseMask 0x449044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq550 r) rfl
  h0.2.1 h1

theorem seed1433 (r : Model) : Yes (asgn r) (seeds 1433) :=
  moveClause r 1433 (sparseMask 0x447044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq549 r) rfl
  h0.2.2.1 h1

theorem seed1434 (r : Model) : Yes (asgn r) (seeds 1434) :=
  moveClause r 1434 (sparseMask 0x445044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq548 r) rfl
  h0.2.2.2.1 h1

theorem seed1435 (r : Model) : Yes (asgn r) (seeds 1435) :=
  moveClause r 1435 (sparseMask 0x443044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq547 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1436 (r : Model) : Yes (asgn r) (seeds 1436) :=
  moveClause r 1436 (sparseMask 0x441044d) (by decide +kernel) fun h =>
  let h0 := neg h (eq552 r) rfl
  let h1 := neg h (eq546 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1437 (r : Model) : Yes (asgn r) (seeds 1437) :=
  moveClause r 1437 (sparseMask 0x442044404460448044a044c044e) (by decide +kernel) fun h =>
  let h0 := pos h (eq552 r) rfl
  let h1 := pos h (eq551 r) rfl
  let h2 := pos h (eq550 r) rfl
  let h3 := pos h (eq549 r) rfl
  let h4 := pos h (eq548 r) rfl
  let h5 := pos h (eq547 r) rfl
  let h6 := pos h (eq546 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1438 (r : Model) : Yes (asgn r) (seeds 1438) :=
  moveClause r 1438 (sparseMask 0x337044e) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := pos h (eq552 r) rfl
  h1 ⟨(fun x : q551 r => r.q.forward 3 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q550 r => r.q.forward 3 2 9 h0 x.2 (swap r 2 9 x.1)),(fun x : q549 r => r.q.forward 3 2 8 h0 x.2 (swap r 2 8 x.1)),(fun x : q548 r => r.q.forward 3 2 7 h0 x.2 (swap r 2 7 x.1)),(fun x : q547 r => r.q.forward 3 2 6 h0 x.2 (swap r 2 6 x.1)),(fun x : q546 r => r.q.forward 3 2 5 h0 x.2 (swap r 2 5 x.1))⟩

theorem seed1439 (r : Model) : Yes (asgn r) (seeds 1439) :=
  moveClause r 1439 (sparseMask 0x8c044f) (by decide +kernel) fun h =>
  let h0 := neg h (eq553 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

end ElevenFiveSAT
