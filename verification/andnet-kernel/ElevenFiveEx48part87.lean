import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14056 (r : Model) : Yes (asgn r) (seeds 14056) :=
  moveClause r 14056 (sparseMask 0x1900360040004a005e0068008e00920096009e00a201a601aa01e201e801ee01fa02000218021a021c021e0220022202c002c202f602fc0302030e031403260328032a032c032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a009e109e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq380 r) rfl
  let h10 := pos h (eq383 r) rfl
  let h11 := pos h (eq386 r) rfl
  let h12 := pos h (eq392 r) rfl
  let h13 := pos h (eq395 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1079 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq48 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq80 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 0 1 2 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_8_up r 1 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut1_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_8p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 2 8 h51 h52)
    (cut8_1_z_up r 2 0 h53 h54)
    (cut8_2_z_up r 2 1 h55 h56)

theorem seed14057 (r : Model) : Yes (asgn r) (seeds 14057) :=
  moveClause r 14057 (sparseMask 0x1f00360040004a00540068008e00920096009a00a201c001e201e801ee01f402000218021a021c021e0220022202d402f602fc03020308031403260328032a032c032e033003e2090009040908090c09120918091a091c091e092009260928092a092c092e09e109e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq380 r) rfl
  let h10 := pos h (eq383 r) rfl
  let h11 := pos h (eq386 r) rfl
  let h12 := pos h (eq389 r) rfl
  let h13 := pos h (eq395 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 0 1 2 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_9_up r 1 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut1_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_9p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 2 9 h51)
    (cut9_1_z_up r 2 0 h52)
    (cut9_2_z_up r 2 1 h53)

theorem seed14058 (r : Model) : Yes (asgn r) (seeds 14058) :=
  moveClause r 14058 (sparseMask 0x2500360040004a0054005e008e00920096009a009e01e201e801ee01f401fa0218021a021c021e0220022202f602fc03020308030e03260328032a032c032e033009740978097c098009840988098a098c098e0990099409960998099a099c09e109e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq380 r) rfl
  let h10 := pos h (eq383 r) rfl
  let h11 := pos h (eq386 r) rfl
  let h12 := pos h (eq389 r) rfl
  let h13 := pos h (eq392 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq80 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 0 1 2 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_10_up r 1 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut1_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_10p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)

theorem seed14059 (r : Model) : Yes (asgn r) (seeds 14059) :=
  moveClause r 14059 (sparseMask 0x13003600400054005e006800c800cc00d400d800dc0186018a018e01e201e801f401fa0200023a023c023e02400242024402aa02ac02ae0404040a0416041c0422043404360438043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe080008020804080609e109f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq251 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq515 r) rfl
  let h10 := pos h (eq518 r) rfl
  let h11 := pos h (eq524 r) rfl
  let h12 := pos h (eq527 r) rfl
  let h13 := pos h (eq530 r) rfl
  let h14 := pos h (eq987 r) rfl
  let h15 := pos h (eq989 r) rfl
  let h16 := pos h (eq992 r) rfl
  let h17 := pos h (eq995 r) rfl
  let h18 := pos h (eq998 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq43 r) rfl
  let h22 := pos h (eq48 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq107 r) rfl
  let h38 := pos h (eq109 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq196 r) rfl
  let h52 := pos h (eq198 r) rfl
  let h53 := pos h (eq200 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 0 1 3 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_7_up r 1 h9 h10 h11 h12 h13)
    (cut0_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut1_0_z_7p r 0 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_7p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut7_0_z_up r 3 7 h51 h52 h53)
    (cut7_1_z_up r 3 0 h54 h55 h56)
    (cut7_3_z_up r 3 1 h57 h58 h59)

theorem seed14060 (r : Model) : Yes (asgn r) (seeds 14060) :=
  moveClause r 14060 (sparseMask 0x1900360040004a005e006800c800cc00d000d800dc01a601aa01e201e801ee01fa0200023a023c023e02400242024402c002c20404040a0410041c0422043404360438043a043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b209e109f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq515 r) rfl
  let h10 := pos h (eq518 r) rfl
  let h11 := pos h (eq521 r) rfl
  let h12 := pos h (eq527 r) rfl
  let h13 := pos h (eq530 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1079 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq48 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq109 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 0 1 3 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_8_up r 1 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut1_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_8p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 3 8 h51 h52)
    (cut8_1_z_up r 3 0 h53 h54)
    (cut8_3_z_up r 3 1 h55 h56)

theorem seed14061 (r : Model) : Yes (asgn r) (seeds 14061) :=
  moveClause r 14061 (sparseMask 0x1f00360040004a0054006800c800cc00d000d400dc01c001e201e801ee01f40200023a023c023e02400242024402d40404040a041004160422043404360438043a043c043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c09e109f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq515 r) rfl
  let h10 := pos h (eq518 r) rfl
  let h11 := pos h (eq521 r) rfl
  let h12 := pos h (eq524 r) rfl
  let h13 := pos h (eq530 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 0 1 3 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_9_up r 1 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut1_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_9p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 3 9 h51)
    (cut9_1_z_up r 3 0 h52)
    (cut9_3_z_up r 3 1 h53)

theorem seed14062 (r : Model) : Yes (asgn r) (seeds 14062) :=
  moveClause r 14062 (sparseMask 0x2500360040004a0054005e00c800cc00d000d400d801e201e801ee01f401fa023a023c023e0240024202440404040a04100416041c043404360438043a043c043e09740978097c098009840988098a098c098e099009a009a209a409a609a809e109f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq515 r) rfl
  let h10 := pos h (eq518 r) rfl
  let h11 := pos h (eq521 r) rfl
  let h12 := pos h (eq524 r) rfl
  let h13 := pos h (eq527 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq109 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 0 1 3 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_10_up r 1 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut1_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_10p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)

theorem seed14063 (r : Model) : Yes (asgn r) (seeds 14063) :=
  moveClause r 14063 (sparseMask 0x1900360040004a005e006801020106010a0112011601a601aa01e201e801ee01fa0200025c025e026002620264026602c002c2050c051205180524052a053c053e054005420544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c409e10a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq647 r) rfl
  let h10 := pos h (eq650 r) rfl
  let h11 := pos h (eq653 r) rfl
  let h12 := pos h (eq659 r) rfl
  let h13 := pos h (eq662 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1079 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq48 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq138 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 0 1 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_8_up r 1 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut1_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_8p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 4 8 h51 h52)
    (cut8_1_z_up r 4 0 h53 h54)
    (cut8_4_z_up r 4 1 h55 h56)

theorem seed14064 (r : Model) : Yes (asgn r) (seeds 14064) :=
  moveClause r 14064 (sparseMask 0x1f00360040004a0054006801020106010a010e011601c001e201e801ee01f40200025c025e026002620264026602d4050c05120518051e052a053c053e054005420544054605ec090009040908090c09120918091a091c091e09200942094409460948094a09e10a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq647 r) rfl
  let h10 := pos h (eq650 r) rfl
  let h11 := pos h (eq653 r) rfl
  let h12 := pos h (eq656 r) rfl
  let h13 := pos h (eq662 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq53 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 0 1 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_9_up r 1 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut1_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_9p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 4 9 h51)
    (cut9_1_z_up r 4 0 h52)
    (cut9_4_z_up r 4 1 h53)

theorem seed14065 (r : Model) : Yes (asgn r) (seeds 14065) :=
  moveClause r 14065 (sparseMask 0x2500360040004a0054005e01020106010a010e011201e201e801ee01f401fa025c025e0260026202640266050c05120518051e0524053c053e054005420544054609740978097c098009840988098a098c098e099009ac09ae09b009b209b409e10a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq647 r) rfl
  let h10 := pos h (eq650 r) rfl
  let h11 := pos h (eq653 r) rfl
  let h12 := pos h (eq656 r) rfl
  let h13 := pos h (eq659 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq28 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq138 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 0 1 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_10_up r 1 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut1_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 0 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_10p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 0 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)

theorem seed14066 (r : Model) : Yes (asgn r) (seeds 14066) :=
  moveClause r 14066 (sparseMask 0x1900360040004a005e0068013401380140014401a601aa01e201e801ee01fa02000278027a027c027e028002c002c2060c0612061e0624063406360638063a063c06be06c00865086c08700876087c0888088a088c088e08ce08d008d208d409e10a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq48 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  let h46 := pos h (eq353 r) rfl
  let h47 := pos h (eq354 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 0 1 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_8_up r 1 h9 h10 h11 h12)
    (cut0_8_z_5p r 8 h13 h14 h15 h16)
    (cut1_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_8_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_8p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 0 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 1 5 h40 h41 h42 h43)
    (cut8_0_z_up r 5 8 h44 h45)
    (cut8_1_z_up r 5 0 h46 h47)
    (cut8_5_z_up r 5 1 h48 h49)

theorem seed14067 (r : Model) : Yes (asgn r) (seeds 14067) :=
  moveClause r 14067 (sparseMask 0x1f00360040004a0054006801340138013c014401c001e201e801ee01f402000278027a027c027e028002d4060c061206180624063406360638063a063c06d008fd09040908090c0912091a091c091e0920095009520954095609e10a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1166 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq363 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 0 1 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_9_up r 1 h9 h10 h11 h12)
    (cut0_9_z_5p r 9 h13 h14 h15 h16)
    (cut1_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_9_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_9p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 0 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 1 5 h40 h41 h42 h43)
    (cut9_0_z_up r 5 9 h44)
    (cut9_1_z_up r 5 0 h45)
    (cut9_5_z_up r 5 1 h46)

theorem seed14068 (r : Model) : Yes (asgn r) (seeds 14068) :=
  moveClause r 14068 (sparseMask 0x2500360040004a0054005e01340138013c014001e201e801ee01f401fa0278027a027c027e0280060c06120618061e063406360638063a063c09710978097c09800984098a098c098e099009b809ba09bc09be09e10a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq784 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq48 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq161 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 0 1 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_10_up r 1 h9 h10 h11 h12)
    (cut0_10_z_5p r 10 h13 h14 h15 h16)
    (cut1_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_10_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_10p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 0 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 1 5 h40 h41 h42 h43)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)

theorem seed14069 (r : Model) : Yes (asgn r) (seeds 14069) :=
  moveClause r 14069 (sparseMask 0x1900360040004a005e006801600168016c01a601aa01e201e801ee01fa0200029202940296029802c002c206ea06f006fc070207100712071407160718078e07900868086908700876087c0886088a088c088e08de08e008e209e10a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq895 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq48 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq181 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 0 1 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_8_up r 1 h9 h10 h11 h12)
    (cut0_8_z_6p r 8 h13 h14 h15 h16)
    (cut1_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_8_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_8p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 0 h34 h35 h36 h37)
    (cut6_8_z_up r 1 6 h38 h39 h40)
    (cut8_0_z_up r 6 8 h41 h42)
    (cut8_1_z_up r 6 0 h43 h44)
    (cut8_6_z_up r 6 1 h45 h46)

theorem seed14070 (r : Model) : Yes (asgn r) (seeds 14070) :=
  moveClause r 14070 (sparseMask 0x1f00360040004a0054006801600164016c01c001e201e801ee01f40200029202940296029802d406ea06f006f6070207100712071407160718079e090009010908090c09120918091c091e0920095c095e096009e10a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq363 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 0 1 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_9_up r 1 h9 h10 h11 h12)
    (cut0_9_z_6p r 9 h13 h14 h15 h16)
    (cut1_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_9_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_9p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 0 h34 h35 h36 h37)
    (cut6_9_z_up r 1 6 h38 h39 h40)
    (cut9_0_z_up r 6 9 h41)
    (cut9_1_z_up r 6 0 h42)
    (cut9_6_z_up r 6 1 h43)

theorem seed14071 (r : Model) : Yes (asgn r) (seeds 14071) :=
  moveClause r 14071 (sparseMask 0x2500360040004a0054005e01600164016801e201e801ee01f401fa029202940296029806ea06f006f606fc0710071207140716071809740975097c098009840988098c098e099009c209c409c609e10a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq895 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq48 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq181 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 0 1 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_10_up r 1 h9 h10 h11 h12)
    (cut0_10_z_6p r 10 h13 h14 h15 h16)
    (cut1_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_10_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_10p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 0 h34 h35 h36 h37)
    (cut6_10_z_up r 1 6 h38 h39 h40)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_6_z_up r 6 1)

theorem seed14072 (r : Model) : Yes (asgn r) (seeds 14072) :=
  moveClause r 14072 (sparseMask 0x1900360040004a005e0068018a018e01a601aa01e201e801ee01fa020002aa02ac02ae02c002c207b407b807c407ca07d607d807da07dc07de0848084a0868086c086d0876087c08860888088c088e08ec08ee09e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq254 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1079 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq48 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq198 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq212 r) rfl
  let h39 := pos h (eq214 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 0 1 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_8_up r 1 h9 h10 h11 h12)
    (cut0_8_z_7p r 8 h13 h14 h15 h16)
    (cut1_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_8_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_8p r 1 h31 h32)
    (cut7_1_z_up r 1 0 h33 h34 h35)
    (cut7_8_z_up r 1 7 h36 h37)
    (cut8_0_z_up r 7 8 h38 h39)
    (cut8_1_z_up r 7 0 h40 h41)
    (cut8_7_z_up r 7 1 h42 h43)

theorem seed14073 (r : Model) : Yes (asgn r) (seeds 14073) :=
  moveClause r 14073 (sparseMask 0x1f00360040004a005400680186018e01c001e201e801ee01f4020002aa02ac02ae02d407b407b807be07ca07d607d807da07dc07de0856090009040905090c09120918091a091e09200966096809e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq363 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 0 1 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_9_up r 1 h9 h10 h11 h12)
    (cut0_9_z_7p r 9 h13 h14 h15 h16)
    (cut1_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_9_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_9p r 1 h31 h32)
    (cut7_1_z_up r 1 0 h33 h34 h35)
    (cut7_9_z_up r 1 7 h36 h37)
    (cut9_0_z_up r 7 9 h38)
    (cut9_1_z_up r 7 0 h39)
    (cut9_7_z_up r 7 1 h40)

theorem seed14074 (r : Model) : Yes (asgn r) (seeds 14074) :=
  moveClause r 14074 (sparseMask 0x2500360040004a0054005e0186018a01e201e801ee01f401fa02aa02ac02ae07b407b807be07c407d607d807da07dc07de097409780979098009840988098a098e099009ca09cc09e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq48 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq198 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 0 1 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_10_up r 1 h9 h10 h11 h12)
    (cut0_10_z_7p r 10 h13 h14 h15 h16)
    (cut1_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_10_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_10p r 1 h31 h32)
    (cut7_1_z_up r 1 0 h33 h34 h35)
    (cut7_10_z_up r 1 7 h36 h37)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)

theorem seed14075 (r : Model) : Yes (asgn r) (seeds 14075) :=
  moveClause r 14075 (sparseMask 0x1f00360040004a0054006801aa01c001e201e801ee01f4020002c002c202d40868086c0870087c08860888088a088c088e08f6090009040908090909120918091a091c0920096e09e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq257 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1087 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1167 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq214 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 0 1 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_9_up r 1 h9 h10 h11 h12)
    (cut0_9_z_8p r 9 h13 h14 h15 h16)
    (cut1_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_9_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_9p r 1 h31)
    (cut8_1_z_up r 1 0 h32 h33)
    (cut8_9_z_up r 1 8 h34)
    (cut9_0_z_up r 8 9 h35)
    (cut9_1_z_up r 8 0 h36)
    (cut9_8_z_up r 8 1 h37)

theorem seed14076 (r : Model) : Yes (asgn r) (seeds 14076) :=
  moveClause r 14076 (sparseMask 0x2500360040004a0054005e01a601e201e801ee01f401fa02c002c20868086c0870087608860888088a088c088e09740978097c097d09840988098a098c099009d009e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1084 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq48 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 0 1 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_10_up r 1 h9 h10 h11 h12)
    (cut0_10_z_8p r 10 h13 h14 h15 h16)
    (cut1_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_10_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_10p r 1 h31)
    (cut8_1_z_up r 1 0 h32 h33)
    (cut8_10_z_up r 1 8 h34)
    (cut10_0_z_up r 8 10)
    (cut10_1_z_up r 8 0)
    (cut10_8_z_up r 8 1)

theorem seed14077 (r : Model) : Yes (asgn r) (seeds 14077) :=
  moveClause r 14077 (sparseMask 0x2500360040004a0054005e01e201e801ee01f401fa02d4090009040908090c0918091a091c091e092009740978097c098009810988098a098c098e09e10a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq242 r) rfl
  let h5 := pos h (eq245 r) rfl
  let h6 := pos h (eq248 r) rfl
  let h7 := pos h (eq251 r) rfl
  let h8 := pos h (eq254 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1159 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq33 r) rfl
  let h19 := pos h (eq38 r) rfl
  let h20 := pos h (eq43 r) rfl
  let h21 := pos h (eq48 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1224 r) rfl
  let h31 := pos h (eq363 r) rfl
  fourTest r.q 0 1 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_1_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_9_10_up r 1 h9 h10 h11 h12)
    (cut0_10_z_9p r 10 h13 h14 h15 h16)
    (cut1_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 0 1 h22 h23 h24 h25 h26)
    (cut1_10_z_9p r 0 h27 h28 h29 h30)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h31)
    (cut9_10_z_up r 1 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_9_z_up r 9 1)

theorem seed14078 (r : Model) : Yes (asgn r) (seeds 14078) :=
  moveClause r 14078 (sparseMask 0x13003600400054005e0068008e0092009a009e00a20186018a018e01e201e801f401fa02000218021a021c021e0220022202aa02ac02ae02f602fc0308030e031403260328032a032c032e033003b803ba03bc07b407b807be07c407ca07d607d807da07dc07de07ea07ec07ee07f007f20a370a5d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq389 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq251 r) rfl
  let h12 := pos h (eq254 r) rfl
  let h13 := pos h (eq257 r) rfl
  let h14 := pos h (eq987 r) rfl
  let h15 := pos h (eq989 r) rfl
  let h16 := pos h (eq992 r) rfl
  let h17 := pos h (eq995 r) rfl
  let h18 := pos h (eq998 r) rfl
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq78 r) rfl
  let h22 := pos h (eq80 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq43 r) rfl
  let h38 := pos h (eq48 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq196 r) rfl
  let h52 := pos h (eq198 r) rfl
  let h53 := pos h (eq200 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 0 2 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_7_up r 2 h9 h10 h11 h12 h13)
    (cut0_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut2_0_z_7p r 0 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_7p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut7_0_z_up r 1 7 h51 h52 h53)
    (cut7_2_z_up r 1 0 h54 h55 h56)
    (cut7_1_z_up r 1 2 h57 h58 h59)

theorem seed14079 (r : Model) : Yes (asgn r) (seeds 14079) :=
  moveClause r 14079 (sparseMask 0x1900360040004a005e0068008e00920096009e00a201a601aa01e201e801ee01fa02000218021a021c021e0220022202c002c202f602fc0302030e031403260328032a032c032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a00a410a5d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq254 r) rfl
  let h13 := pos h (eq257 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1079 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq80 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq48 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 0 2 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_8_up r 2 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut2_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_8p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 1 8 h51 h52)
    (cut8_2_z_up r 1 0 h53 h54)
    (cut8_1_z_up r 1 2 h55 h56)

end ElevenFiveSAT
