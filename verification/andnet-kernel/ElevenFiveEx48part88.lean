import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14080 (r : Model) : Yes (asgn r) (seeds 14080) :=
  moveClause r 14080 (sparseMask 0x1f00360040004a00540068008e00920096009a00a201c001e201e801ee01f402000218021a021c021e0220022202d402f602fc03020308031403260328032a032c032e033003e2090009040908090c09120918091a091c091e092009260928092a092c092e0a490a5d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq257 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 0 2 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_9_up r 2 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut2_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_9p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 1 9 h51)
    (cut9_2_z_up r 1 0 h52)
    (cut9_1_z_up r 1 2 h53)

theorem seed14081 (r : Model) : Yes (asgn r) (seeds 14081) :=
  moveClause r 14081 (sparseMask 0x2500360040004a0054005e008e00920096009a009e01e201e801ee01f401fa0218021a021c021e0220022202f602fc03020308030e03260328032a032c032e033009740978097c098009840988098a098c098e0990099409960998099a099c0a4d0a5d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq254 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq48 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 0 2 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_10_up r 2 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut2_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_10p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 1 10)
    (cut10_2_z_up r 1 0)
    (cut10_1_z_up r 1 2)

theorem seed14082 (r : Model) : Yes (asgn r) (seeds 14082) :=
  moveClause r 14082 (sparseMask 0x13008e0092009a009e00a200c800cc00d400d800dc0186018a018e02f602fc0308030e03140348034a034c034e0350035203b803ba03bc0404040a0416041c042204500452045404560458045a04c004c204c407b407b807be07c407ca07ea07ec07ee07f007f207fe08000802080408060a5d0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq389 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq78 r) rfl
  let h22 := pos h (eq80 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq107 r) rfl
  let h38 := pos h (eq109 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq196 r) rfl
  let h52 := pos h (eq198 r) rfl
  let h53 := pos h (eq200 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 0 2 3 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_7_up r 2 h9 h10 h11 h12 h13)
    (cut0_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut2_0_z_7p r 0 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_7p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut7_0_z_up r 3 7 h51 h52 h53)
    (cut7_2_z_up r 3 0 h54 h55 h56)
    (cut7_3_z_up r 3 2 h57 h58 h59)

theorem seed14083 (r : Model) : Yes (asgn r) (seeds 14083) :=
  moveClause r 14083 (sparseMask 0x19008e00920096009e00a200c800cc00d000d800dc01a601aa02f602fc0302030e03140348034a034c034e0350035203ce03d00404040a0410041c042204500452045404560458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b20a5d0a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq80 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq109 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 0 2 3 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_8_up r 2 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut2_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_8p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 3 8 h51 h52)
    (cut8_2_z_up r 3 0 h53 h54)
    (cut8_3_z_up r 3 2 h55 h56)

theorem seed14084 (r : Model) : Yes (asgn r) (seeds 14084) :=
  moveClause r 14084 (sparseMask 0x1f008e00920096009a00a200c800cc00d000d400dc01c002f602fc0302030803140348034a034c034e0350035203e20404040a04100416042204500452045404560458045a04ea090009040908090c091209260928092a092c092e093409360938093a093c0a5d0a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 0 2 3 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_9_up r 2 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut2_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_9p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 3 9 h51)
    (cut9_2_z_up r 3 0 h52)
    (cut9_3_z_up r 3 2 h53)

theorem seed14085 (r : Model) : Yes (asgn r) (seeds 14085) :=
  moveClause r 14085 (sparseMask 0x25008e00920096009a009e00c800cc00d000d400d802f602fc03020308030e0348034a034c034e035003520404040a04100416041c04500452045404560458045a09740978097c09800984099409960998099a099c09a009a209a409a609a80a5d0a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq109 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 0 2 3 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_10_up r 2 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut2_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_10p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)

theorem seed14086 (r : Model) : Yes (asgn r) (seeds 14086) :=
  moveClause r 14086 (sparseMask 0x19008e00920096009e00a201020106010a0112011601a601aa02f602fc0302030e0314036a036c036e03700372037403ce03d0050c051205180524052a0558055a055c055e0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c40a5d0a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq80 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq138 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 0 2 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_8_up r 2 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut2_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_8p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 4 8 h51 h52)
    (cut8_2_z_up r 4 0 h53 h54)
    (cut8_4_z_up r 4 2 h55 h56)

theorem seed14087 (r : Model) : Yes (asgn r) (seeds 14087) :=
  moveClause r 14087 (sparseMask 0x1f008e00920096009a00a201020106010a010e011601c002f602fc030203080314036a036c036e03700372037403e2050c05120518051e052a0558055a055c055e0560056205ec090009040908090c091209260928092a092c092e0942094409460948094a0a5d0a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq82 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 0 2 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_9_up r 2 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut2_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_9p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 4 9 h51)
    (cut9_2_z_up r 4 0 h52)
    (cut9_4_z_up r 4 2 h53)

theorem seed14088 (r : Model) : Yes (asgn r) (seeds 14088) :=
  moveClause r 14088 (sparseMask 0x25008e00920096009a009e01020106010a010e011202f602fc03020308030e036a036c036e037003720374050c05120518051e05240558055a055c055e0560056209740978097c09800984099409960998099a099c09ac09ae09b009b209b40a5d0a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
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
  let h19 := pos h (eq72 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq138 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 0 2 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_10_up r 2 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut2_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 0 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_10p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 0 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)

theorem seed14089 (r : Model) : Yes (asgn r) (seeds 14089) :=
  moveClause r 14089 (sparseMask 0x19008e00920096009e00a2013401380140014401a601aa02f602fc0302030e031403860388038a038c038e03ce03d0060c0612061e0624064c064e06500652065406be06c00865086c08700876087c089a089c089e08a008ce08d008d208d40a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  let h46 := pos h (eq488 r) rfl
  let h47 := pos h (eq489 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 0 2 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_8_up r 2 h9 h10 h11 h12)
    (cut0_8_z_5p r 8 h13 h14 h15 h16)
    (cut2_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_8_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_8p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 2 5 h40 h41 h42 h43)
    (cut8_0_z_up r 5 8 h44 h45)
    (cut8_2_z_up r 5 0 h46 h47)
    (cut8_5_z_up r 5 2 h48 h49)

theorem seed14090 (r : Model) : Yes (asgn r) (seeds 14090) :=
  moveClause r 14090 (sparseMask 0x1f008e00920096009a00a201340138013c014401c002f602fc03020308031403860388038a038c038e03e2060c061206180624064c064e06500652065406d008fd09040908090c09120928092a092c092e09500952095409560a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq498 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 0 2 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_9_up r 2 h9 h10 h11 h12)
    (cut0_9_z_5p r 9 h13 h14 h15 h16)
    (cut2_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_9_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_9p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 2 5 h40 h41 h42 h43)
    (cut9_0_z_up r 5 9 h44)
    (cut9_2_z_up r 5 0 h45)
    (cut9_5_z_up r 5 2 h46)

theorem seed14091 (r : Model) : Yes (asgn r) (seeds 14091) :=
  moveClause r 14091 (sparseMask 0x25008e00920096009a009e01340138013c014002f602fc03020308030e03860388038a038c038e060c06120618061e064c064e06500652065409710978097c0980098409960998099a099c09b809ba09bc09be0a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq784 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq80 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq161 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 0 2 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_10_up r 2 h9 h10 h11 h12)
    (cut0_10_z_5p r 10 h13 h14 h15 h16)
    (cut2_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_10_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_10p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 2 5 h40 h41 h42 h43)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)

theorem seed14092 (r : Model) : Yes (asgn r) (seeds 14092) :=
  moveClause r 14092 (sparseMask 0x19008e00920096009e00a201600168016c01a601aa02f602fc0302030e031403a003a203a403a603ce03d006ea06f006fc070207260728072a072c072e078e07900868086908700876087c0898089c089e08a008de08e008e20a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq895 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq181 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 0 2 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_8_up r 2 h9 h10 h11 h12)
    (cut0_8_z_6p r 8 h13 h14 h15 h16)
    (cut2_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_8_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_8p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 0 h34 h35 h36 h37)
    (cut6_8_z_up r 2 6 h38 h39 h40)
    (cut8_0_z_up r 6 8 h41 h42)
    (cut8_2_z_up r 6 0 h43 h44)
    (cut8_6_z_up r 6 2 h45 h46)

theorem seed14093 (r : Model) : Yes (asgn r) (seeds 14093) :=
  moveClause r 14093 (sparseMask 0x1f008e00920096009a00a201600164016c01c002f602fc03020308031403a003a203a403a603e206ea06f006f6070207260728072a072c072e079e090009010908090c09120926092a092c092e095c095e09600a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq498 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 0 2 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_9_up r 2 h9 h10 h11 h12)
    (cut0_9_z_6p r 9 h13 h14 h15 h16)
    (cut2_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_9_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_9p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 0 h34 h35 h36 h37)
    (cut6_9_z_up r 2 6 h38 h39 h40)
    (cut9_0_z_up r 6 9 h41)
    (cut9_2_z_up r 6 0 h42)
    (cut9_6_z_up r 6 2 h43)

theorem seed14094 (r : Model) : Yes (asgn r) (seeds 14094) :=
  moveClause r 14094 (sparseMask 0x25008e00920096009a009e01600164016802f602fc03020308030e03a003a203a403a606ea06f006f606fc07260728072a072c072e09740975097c0980098409940998099a099c09c209c409c60a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq895 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq80 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq181 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 0 2 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_10_up r 2 h9 h10 h11 h12)
    (cut0_10_z_6p r 10 h13 h14 h15 h16)
    (cut2_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_10_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_10p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 0 h34 h35 h36 h37)
    (cut6_10_z_up r 2 6 h38 h39 h40)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)

theorem seed14095 (r : Model) : Yes (asgn r) (seeds 14095) :=
  moveClause r 14095 (sparseMask 0x19008e00920096009e00a2018a018e01a601aa02f602fc0302030e031403b803ba03bc03ce03d007b407b807c407ca07ea07ec07ee07f007f20848084a0868086c086d0876087c0898089a089e08a008ec08ee0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq392 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1079 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq198 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq212 r) rfl
  let h39 := pos h (eq214 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 0 2 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_8_up r 2 h9 h10 h11 h12)
    (cut0_8_z_7p r 8 h13 h14 h15 h16)
    (cut2_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_8_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_8p r 2 h31 h32)
    (cut7_2_z_up r 2 0 h33 h34 h35)
    (cut7_8_z_up r 2 7 h36 h37)
    (cut8_0_z_up r 7 8 h38 h39)
    (cut8_2_z_up r 7 0 h40 h41)
    (cut8_7_z_up r 7 2 h42 h43)

theorem seed14096 (r : Model) : Yes (asgn r) (seeds 14096) :=
  moveClause r 14096 (sparseMask 0x1f008e00920096009a00a20186018e01c002f602fc03020308031403b803ba03bc03e207b407b807be07ca07ea07ec07ee07f007f20856090009040905090c091209260928092c092e096609680a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq498 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 0 2 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_9_up r 2 h9 h10 h11 h12)
    (cut0_9_z_7p r 9 h13 h14 h15 h16)
    (cut2_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_9_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_9p r 2 h31 h32)
    (cut7_2_z_up r 2 0 h33 h34 h35)
    (cut7_9_z_up r 2 7 h36 h37)
    (cut9_0_z_up r 7 9 h38)
    (cut9_2_z_up r 7 0 h39)
    (cut9_7_z_up r 7 2 h40)

theorem seed14097 (r : Model) : Yes (asgn r) (seeds 14097) :=
  moveClause r 14097 (sparseMask 0x25008e00920096009a009e0186018a02f602fc03020308030e03b803ba03bc07b407b807be07c407ea07ec07ee07f007f20974097809790980098409940996099a099c09ca09cc0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq80 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq198 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 0 2 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_10_up r 2 h9 h10 h11 h12)
    (cut0_10_z_7p r 10 h13 h14 h15 h16)
    (cut2_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_10_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_10p r 2 h31 h32)
    (cut7_2_z_up r 2 0 h33 h34 h35)
    (cut7_10_z_up r 2 7 h36 h37)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_7_z_up r 7 2)

theorem seed14098 (r : Model) : Yes (asgn r) (seeds 14098) :=
  moveClause r 14098 (sparseMask 0x1f008e00920096009a00a201aa01c002f602fc03020308031403ce03d003e20868086c0870087c0898089a089c089e08a008f60900090409080909091209260928092a092e096e0a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq395 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1087 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq214 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 0 2 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_9_up r 2 h9 h10 h11 h12)
    (cut0_9_z_8p r 9 h13 h14 h15 h16)
    (cut2_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_9_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_9p r 2 h31)
    (cut8_2_z_up r 2 0 h32 h33)
    (cut8_9_z_up r 2 8 h34)
    (cut9_0_z_up r 8 9 h35)
    (cut9_2_z_up r 8 0 h36)
    (cut9_8_z_up r 8 2 h37)

theorem seed14099 (r : Model) : Yes (asgn r) (seeds 14099) :=
  moveClause r 14099 (sparseMask 0x25008e00920096009a009e01a602f602fc03020308030e03ce03d00868086c087008760898089a089c089e08a009740978097c097d0984099409960998099c09d00a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1084 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq80 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 0 2 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_10_up r 2 h9 h10 h11 h12)
    (cut0_10_z_8p r 10 h13 h14 h15 h16)
    (cut2_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_10_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_10p r 2 h31)
    (cut8_2_z_up r 2 0 h32 h33)
    (cut8_10_z_up r 2 8 h34)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_8_z_up r 8 2)

theorem seed14100 (r : Model) : Yes (asgn r) (seeds 14100) :=
  moveClause r 14100 (sparseMask 0x25008e00920096009a009e02f602fc03020308030e03e2090009040908090c09260928092a092c092e09740978097c09800981099409960998099a0a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq380 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq386 r) rfl
  let h7 := pos h (eq389 r) rfl
  let h8 := pos h (eq392 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1159 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq74 r) rfl
  let h19 := pos h (eq76 r) rfl
  let h20 := pos h (eq78 r) rfl
  let h21 := pos h (eq80 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1230 r) rfl
  let h31 := pos h (eq498 r) rfl
  fourTest r.q 0 2 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_2_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_9_10_up r 2 h9 h10 h11 h12)
    (cut0_10_z_9p r 10 h13 h14 h15 h16)
    (cut2_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 0 2 h22 h23 h24 h25 h26)
    (cut2_10_z_9p r 0 h27 h28 h29 h30)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h31)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_9_z_up r 9 2)

theorem seed14101 (r : Model) : Yes (asgn r) (seeds 14101) :=
  moveClause r 14101 (sparseMask 0x13003600400054005e006800c800cc00d400d800dc0186018a018e01e201e801f401fa0200023a023c023e02400242024402aa02ac02ae0404040a0416041c0422043404360438043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe08000802080408060a370ac10ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq524 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq107 r) rfl
  let h22 := pos h (eq109 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq43 r) rfl
  let h38 := pos h (eq48 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq196 r) rfl
  let h52 := pos h (eq198 r) rfl
  let h53 := pos h (eq200 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 0 3 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_7_up r 3 h9 h10 h11 h12 h13)
    (cut0_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut3_0_z_7p r 0 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_7p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut7_0_z_up r 1 7 h51 h52 h53)
    (cut7_3_z_up r 1 0 h54 h55 h56)
    (cut7_1_z_up r 1 3 h57 h58 h59)

theorem seed14102 (r : Model) : Yes (asgn r) (seeds 14102) :=
  moveClause r 14102 (sparseMask 0x1900360040004a005e006800c800cc00d000d800dc01a601aa01e201e801ee01fa0200023a023c023e02400242024402c002c20404040a0410041c0422043404360438043a043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b20a410ac10ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq109 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq48 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 0 3 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_8_up r 3 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut3_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_8p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 1 8 h51 h52)
    (cut8_3_z_up r 1 0 h53 h54)
    (cut8_1_z_up r 1 3 h55 h56)

theorem seed14103 (r : Model) : Yes (asgn r) (seeds 14103) :=
  moveClause r 14103 (sparseMask 0x1f00360040004a0054006800c800cc00d000d400dc01c001e201e801ee01f40200023a023c023e02400242024402d40404040a041004160422043404360438043a043c043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c0a490ac10ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq257 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 0 3 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_9_up r 3 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut3_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_9p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 1 9 h51)
    (cut9_3_z_up r 1 0 h52)
    (cut9_1_z_up r 1 3 h53)

theorem seed14104 (r : Model) : Yes (asgn r) (seeds 14104) :=
  moveClause r 14104 (sparseMask 0x2500360040004a0054005e00c800cc00d000d400d801e201e801ee01f401fa023a023c023e0240024202440404040a04100416041c043404360438043a043c043e09740978097c098009840988098a098c098e099009a009a209a409a609a80a4d0ac10ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq254 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq48 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 0 3 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_10_up r 3 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut3_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_10p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 1 10)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)

theorem seed14105 (r : Model) : Yes (asgn r) (seeds 14105) :=
  moveClause r 14105 (sparseMask 0x19008e00920096009e00a200c800cc00d000d800dc01a601aa02f602fc0302030e03140348034a034c034e0350035203ce03d00404040a0410041c042204500452045404560458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b20aa90ac10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq109 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq80 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 0 3 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_8_up r 3 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut3_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_8p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 2 8 h51 h52)
    (cut8_3_z_up r 2 0 h53 h54)
    (cut8_2_z_up r 2 3 h55 h56)

theorem seed14106 (r : Model) : Yes (asgn r) (seeds 14106) :=
  moveClause r 14106 (sparseMask 0x1f008e00920096009a00a200c800cc00d000d400dc01c002f602fc0302030803140348034a034c034e0350035203e20404040a04100416042204500452045404560458045a04ea090009040908090c091209260928092a092c092e093409360938093a093c0aaf0ac10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 0 3 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_9_up r 3 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut3_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_9p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 2 9 h51)
    (cut9_3_z_up r 2 0 h52)
    (cut9_2_z_up r 2 3 h53)

theorem seed14107 (r : Model) : Yes (asgn r) (seeds 14107) :=
  moveClause r 14107 (sparseMask 0x25008e00920096009a009e00c800cc00d000d400d802f602fc03020308030e0348034a034c034e035003520404040a04100416041c04500452045404560458045a09740978097c09800984099409960998099a099c09a009a209a409a609a80ab30ac10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq80 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 0 3 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_10_up r 3 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut3_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_10p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)

theorem seed14108 (r : Model) : Yes (asgn r) (seeds 14108) :=
  moveClause r 14108 (sparseMask 0x1900c800cc00d000d800dc01020106010a0112011601a601aa0404040a0410041c04220472047404760478047a047c04d604d8050c051205180524052a057405760578057a057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c40ac10adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq109 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq138 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 0 3 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_8_up r 3 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut3_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_8p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 4 8 h51 h52)
    (cut8_3_z_up r 4 0 h53 h54)
    (cut8_4_z_up r 4 3 h55 h56)

theorem seed14109 (r : Model) : Yes (asgn r) (seeds 14109) :=
  moveClause r 14109 (sparseMask 0x1f00c800cc00d000d400dc01020106010a010e011601c00404040a0410041604220472047404760478047a047c04ea050c05120518051e052a057405760578057a057c057e05ec090009040908090c0912093409360938093a093c0942094409460948094a0ac10adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq111 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq140 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 0 3 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_9_up r 3 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut3_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_9p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 4 9 h51)
    (cut9_3_z_up r 4 0 h52)
    (cut9_4_z_up r 4 3 h53)

theorem seed14110 (r : Model) : Yes (asgn r) (seeds 14110) :=
  moveClause r 14110 (sparseMask 0x2500c800cc00d000d400d801020106010a010e01120404040a04100416041c0472047404760478047a047c050c05120518051e0524057405760578057a057c057e09740978097c0980098409a009a209a409a609a809ac09ae09b009b209b40ac10adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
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
  let h19 := pos h (eq101 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq130 r) rfl
  let h36 := pos h (eq132 r) rfl
  let h37 := pos h (eq134 r) rfl
  let h38 := pos h (eq136 r) rfl
  let h39 := pos h (eq138 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 0 3 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_4_10_up r 3 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut3_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 0 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 0 4 h30 h31 h32 h33 h34)
    (cut4_0_z_10p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 0 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 4 10)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)

theorem seed14111 (r : Model) : Yes (asgn r) (seeds 14111) :=
  moveClause r 14111 (sparseMask 0x1300c800cc00d400d800dc0134013c014001440186018a018e0404040a0416041c0422048e049004920494049604c004c204c4060c0618061e0624066406660668066a066c06aa06ac06ae07b107b807be07c407ca080008020804080608260828082a082c0ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq524 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq781 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq989 r) rfl
  let h14 := pos h (eq992 r) rfl
  let h15 := pos h (eq995 r) rfl
  let h16 := pos h (eq998 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq107 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq159 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq609 r) rfl
  let h48 := pos h (eq610 r) rfl
  let h49 := pos h (eq611 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 0 3 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_7_up r 3 h9 h10 h11 h12)
    (cut0_7_z_5p r 7 h13 h14 h15 h16)
    (cut3_0_z_7p r 0 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_7_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_7p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 3 5 h40 h41 h42 h43)
    (cut7_0_z_up r 5 7 h44 h45 h46)
    (cut7_3_z_up r 5 0 h47 h48 h49)
    (cut7_5_z_up r 5 3 h50 h51 h52)

theorem seed14112 (r : Model) : Yes (asgn r) (seeds 14112) :=
  moveClause r 14112 (sparseMask 0x1900c800cc00d000d800dc013401380140014401a601aa0404040a0410041c0422048e049004920494049604d604d8060c0612061e0624066406660668066a066c06be06c00865086c08700876087c08ac08ae08b008b208ce08d008d208d40ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  let h46 := pos h (eq620 r) rfl
  let h47 := pos h (eq621 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 0 3 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_8_up r 3 h9 h10 h11 h12)
    (cut0_8_z_5p r 8 h13 h14 h15 h16)
    (cut3_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_8_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_8p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 3 5 h40 h41 h42 h43)
    (cut8_0_z_up r 5 8 h44 h45)
    (cut8_3_z_up r 5 0 h46 h47)
    (cut8_5_z_up r 5 3 h48 h49)

theorem seed14113 (r : Model) : Yes (asgn r) (seeds 14113) :=
  moveClause r 14113 (sparseMask 0x1f00c800cc00d000d400dc01340138013c014401c00404040a041004160422048e049004920494049604ea060c061206180624066406660668066a066c06d008fd09040908090c091209360938093a093c09500952095409560ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq630 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 0 3 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_9_up r 3 h9 h10 h11 h12)
    (cut0_9_z_5p r 9 h13 h14 h15 h16)
    (cut3_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_9_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_9p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 3 5 h40 h41 h42 h43)
    (cut9_0_z_up r 5 9 h44)
    (cut9_3_z_up r 5 0 h45)
    (cut9_5_z_up r 5 3 h46)

theorem seed14114 (r : Model) : Yes (asgn r) (seeds 14114) :=
  moveClause r 14114 (sparseMask 0x2500c800cc00d000d400d801340138013c01400404040a04100416041c048e0490049204940496060c06120618061e066406660668066a066c09710978097c0980098409a209a409a609a809b809ba09bc09be0ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq784 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq109 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq161 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 0 3 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_10_up r 3 h9 h10 h11 h12)
    (cut0_10_z_5p r 10 h13 h14 h15 h16)
    (cut3_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_10_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_10p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 3 5 h40 h41 h42 h43)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)

theorem seed14115 (r : Model) : Yes (asgn r) (seeds 14115) :=
  moveClause r 14115 (sparseMask 0x1900c800cc00d000d800dc01600168016c01a601aa0404040a0410041c042204a804aa04ac04ae04d604d806ea06f006fc0702073c073e074007420744078e07900868086908700876087c08aa08ae08b008b208de08e008e20ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq895 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq181 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 0 3 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_8_up r 3 h9 h10 h11 h12)
    (cut0_8_z_6p r 8 h13 h14 h15 h16)
    (cut3_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_8_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_8p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 0 h34 h35 h36 h37)
    (cut6_8_z_up r 3 6 h38 h39 h40)
    (cut8_0_z_up r 6 8 h41 h42)
    (cut8_3_z_up r 6 0 h43 h44)
    (cut8_6_z_up r 6 3 h45 h46)

theorem seed14116 (r : Model) : Yes (asgn r) (seeds 14116) :=
  moveClause r 14116 (sparseMask 0x1f00c800cc00d000d400dc01600164016c01c00404040a04100416042204a804aa04ac04ae04ea06ea06f006f60702073c073e074007420744079e090009010908090c091209340938093a093c095c095e09600ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq630 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 0 3 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_9_up r 3 h9 h10 h11 h12)
    (cut0_9_z_6p r 9 h13 h14 h15 h16)
    (cut3_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_9_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_9p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 0 h34 h35 h36 h37)
    (cut6_9_z_up r 3 6 h38 h39 h40)
    (cut9_0_z_up r 6 9 h41)
    (cut9_3_z_up r 6 0 h42)
    (cut9_6_z_up r 6 3 h43)

theorem seed14117 (r : Model) : Yes (asgn r) (seeds 14117) :=
  moveClause r 14117 (sparseMask 0x2500c800cc00d000d400d80160016401680404040a04100416041c04a804aa04ac04ae06ea06f006f606fc073c073e07400742074409740975097c0980098409a009a409a609a809c209c409c60ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq895 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq109 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq181 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 0 3 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_10_up r 3 h9 h10 h11 h12)
    (cut0_10_z_6p r 10 h13 h14 h15 h16)
    (cut3_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_10_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_10p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 0 h34 h35 h36 h37)
    (cut6_10_z_up r 3 6 h38 h39 h40)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)

theorem seed14118 (r : Model) : Yes (asgn r) (seeds 14118) :=
  moveClause r 14118 (sparseMask 0x1900c800cc00d000d800dc018a018e01a601aa0404040a0410041c042204c004c204c404d604d807b407b807c407ca07fe08000802080408060848084a0868086c086d0876087c08aa08ac08b008b208ec08ee0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq527 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1079 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq198 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq212 r) rfl
  let h39 := pos h (eq214 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 0 3 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_8_up r 3 h9 h10 h11 h12)
    (cut0_8_z_7p r 8 h13 h14 h15 h16)
    (cut3_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_8_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_8p r 3 h31 h32)
    (cut7_3_z_up r 3 0 h33 h34 h35)
    (cut7_8_z_up r 3 7 h36 h37)
    (cut8_0_z_up r 7 8 h38 h39)
    (cut8_3_z_up r 7 0 h40 h41)
    (cut8_7_z_up r 7 3 h42 h43)

theorem seed14119 (r : Model) : Yes (asgn r) (seeds 14119) :=
  moveClause r 14119 (sparseMask 0x1f00c800cc00d000d400dc0186018e01c00404040a04100416042204c004c204c404ea07b407b807be07ca07fe08000802080408060856090009040905090c091209340936093a093c096609680ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq630 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 0 3 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_9_up r 3 h9 h10 h11 h12)
    (cut0_9_z_7p r 9 h13 h14 h15 h16)
    (cut3_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_9_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_9p r 3 h31 h32)
    (cut7_3_z_up r 3 0 h33 h34 h35)
    (cut7_9_z_up r 3 7 h36 h37)
    (cut9_0_z_up r 7 9 h38)
    (cut9_3_z_up r 7 0 h39)
    (cut9_7_z_up r 7 3 h40)

theorem seed14120 (r : Model) : Yes (asgn r) (seeds 14120) :=
  moveClause r 14120 (sparseMask 0x2500c800cc00d000d400d80186018a0404040a04100416041c04c004c204c407b407b807be07c407fe08000802080408060974097809790980098409a009a209a609a809ca09cc0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq109 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq198 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 0 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_10_up r 3 h9 h10 h11 h12)
    (cut0_10_z_7p r 10 h13 h14 h15 h16)
    (cut3_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_10_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_10p r 3 h31 h32)
    (cut7_3_z_up r 3 0 h33 h34 h35)
    (cut7_10_z_up r 3 7 h36 h37)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)

theorem seed14121 (r : Model) : Yes (asgn r) (seeds 14121) :=
  moveClause r 14121 (sparseMask 0x1f00c800cc00d000d400dc01aa01c00404040a04100416042204d604d804ea0868086c0870087c08aa08ac08ae08b008b208f609000904090809090912093409360938093c096e0ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq530 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1087 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq214 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq630 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 0 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_9_up r 3 h9 h10 h11 h12)
    (cut0_9_z_8p r 9 h13 h14 h15 h16)
    (cut3_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_9_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_9p r 3 h31)
    (cut8_3_z_up r 3 0 h32 h33)
    (cut8_9_z_up r 3 8 h34)
    (cut9_0_z_up r 8 9 h35)
    (cut9_3_z_up r 8 0 h36)
    (cut9_8_z_up r 8 3 h37)

theorem seed14122 (r : Model) : Yes (asgn r) (seeds 14122) :=
  moveClause r 14122 (sparseMask 0x2500c800cc00d000d400d801a60404040a04100416041c04d604d80868086c0870087608aa08ac08ae08b008b209740978097c097d098409a009a209a409a809d00ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1084 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq109 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 0 3 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_10_up r 3 h9 h10 h11 h12)
    (cut0_10_z_8p r 10 h13 h14 h15 h16)
    (cut3_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_10_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_10p r 3 h31)
    (cut8_3_z_up r 3 0 h32 h33)
    (cut8_10_z_up r 3 8 h34)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)

theorem seed14123 (r : Model) : Yes (asgn r) (seeds 14123) :=
  moveClause r 14123 (sparseMask 0x2500c800cc00d000d400d80404040a04100416041c04ea090009040908090c093409360938093a093c09740978097c0980098109a009a209a409a60ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq515 r) rfl
  let h5 := pos h (eq518 r) rfl
  let h6 := pos h (eq521 r) rfl
  let h7 := pos h (eq524 r) rfl
  let h8 := pos h (eq527 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1159 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq103 r) rfl
  let h19 := pos h (eq105 r) rfl
  let h20 := pos h (eq107 r) rfl
  let h21 := pos h (eq109 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1236 r) rfl
  let h31 := pos h (eq630 r) rfl
  fourTest r.q 0 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_3_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_9_10_up r 3 h9 h10 h11 h12)
    (cut0_10_z_9p r 10 h13 h14 h15 h16)
    (cut3_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 0 3 h22 h23 h24 h25 h26)
    (cut3_10_z_9p r 0 h27 h28 h29 h30)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h31)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_9_z_up r 9 3)

theorem seed14124 (r : Model) : Yes (asgn r) (seeds 14124) :=
  moveClause r 14124 (sparseMask 0x1900360040004a005e006801020106010a0112011601a601aa01e201e801ee01fa0200025c025e026002620264026602c002c2050c051205180524052a053c053e054005420544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c40a410b230b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq138 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq48 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 0 4 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_8_up r 4 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut4_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_8p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 1 8 h51 h52)
    (cut8_4_z_up r 1 0 h53 h54)
    (cut8_1_z_up r 1 4 h55 h56)

theorem seed14125 (r : Model) : Yes (asgn r) (seeds 14125) :=
  moveClause r 14125 (sparseMask 0x1f00360040004a0054006801020106010a010e011601c001e201e801ee01f40200025c025e026002620264026602d4050c05120518051e052a053c053e054005420544054605ec090009040908090c09120918091a091c091e09200942094409460948094a0a490b230b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq257 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq53 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 0 4 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_9_up r 4 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut4_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_9p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 1 9 h51)
    (cut9_4_z_up r 1 0 h52)
    (cut9_1_z_up r 1 4 h53)

theorem seed14126 (r : Model) : Yes (asgn r) (seeds 14126) :=
  moveClause r 14126 (sparseMask 0x2500360040004a0054005e01020106010a010e011201e201e801ee01f401fa025c025e0260026202640266050c05120518051e0524053c053e054005420544054609740978097c098009840988098a098c098e099009ac09ae09b009b209b40a4d0b230b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq242 r) rfl
  let h10 := pos h (eq245 r) rfl
  let h11 := pos h (eq248 r) rfl
  let h12 := pos h (eq251 r) rfl
  let h13 := pos h (eq254 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq28 r) rfl
  let h36 := pos h (eq33 r) rfl
  let h37 := pos h (eq38 r) rfl
  let h38 := pos h (eq43 r) rfl
  let h39 := pos h (eq48 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 0 4 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_1_10_up r 4 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut4_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 0 1 h30 h31 h32 h33 h34)
    (cut1_0_z_10p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 1 10)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)

theorem seed14127 (r : Model) : Yes (asgn r) (seeds 14127) :=
  moveClause r 14127 (sparseMask 0x19008e00920096009e00a201020106010a0112011601a601aa02f602fc0302030e0314036a036c036e03700372037403ce03d0050c051205180524052a0558055a055c055e0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c40aa90b230b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq138 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq80 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 0 4 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_8_up r 4 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut4_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_8p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 2 8 h51 h52)
    (cut8_4_z_up r 2 0 h53 h54)
    (cut8_2_z_up r 2 4 h55 h56)

theorem seed14128 (r : Model) : Yes (asgn r) (seeds 14128) :=
  moveClause r 14128 (sparseMask 0x1f008e00920096009a00a201020106010a010e011601c002f602fc030203080314036a036c036e03700372037403e2050c05120518051e052a0558055a055c055e0560056205ec090009040908090c091209260928092a092c092e0942094409460948094a0aaf0b230b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq82 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 0 4 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_9_up r 4 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut4_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_9p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 2 9 h51)
    (cut9_4_z_up r 2 0 h52)
    (cut9_2_z_up r 2 4 h53)

theorem seed14129 (r : Model) : Yes (asgn r) (seeds 14129) :=
  moveClause r 14129 (sparseMask 0x25008e00920096009a009e01020106010a010e011202f602fc03020308030e036a036c036e037003720374050c05120518051e05240558055a055c055e0560056209740978097c09800984099409960998099a099c09ac09ae09b009b209b40ab30b230b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq72 r) rfl
  let h36 := pos h (eq74 r) rfl
  let h37 := pos h (eq76 r) rfl
  let h38 := pos h (eq78 r) rfl
  let h39 := pos h (eq80 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 0 4 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_2_10_up r 4 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut4_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 0 2 h30 h31 h32 h33 h34)
    (cut2_0_z_10p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 2 10)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)

theorem seed14130 (r : Model) : Yes (asgn r) (seeds 14130) :=
  moveClause r 14130 (sparseMask 0x1900c800cc00d000d800dc01020106010a0112011601a601aa0404040a0410041c04220472047404760478047a047c04d604d8050c051205180524052a057405760578057a057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c40b0b0b230b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq138 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq109 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq212 r) rfl
  let h52 := pos h (eq214 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 0 4 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_8_up r 4 h9 h10 h11 h12 h13)
    (cut0_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut4_0_z_8p r 0 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_8p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut8_0_z_up r 3 8 h51 h52)
    (cut8_4_z_up r 3 0 h53 h54)
    (cut8_3_z_up r 3 4 h55 h56)

theorem seed14131 (r : Model) : Yes (asgn r) (seeds 14131) :=
  moveClause r 14131 (sparseMask 0x1f00c800cc00d000d400dc01020106010a010e011601c00404040a0410041604220472047404760478047a047c04ea050c05120518051e052a057405760578057a057c057e05ec090009040908090c0912093409360938093a093c0942094409460948094a0b110b230b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq140 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq111 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq225 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 0 4 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_9_up r 4 h9 h10 h11 h12 h13)
    (cut0_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut4_0_z_9p r 0 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_9p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut9_0_z_up r 3 9 h51)
    (cut9_4_z_up r 3 0 h52)
    (cut9_3_z_up r 3 4 h53)

theorem seed14132 (r : Model) : Yes (asgn r) (seeds 14132) :=
  moveClause r 14132 (sparseMask 0x2500c800cc00d000d400d801020106010a010e01120404040a04100416041c0472047404760478047a047c050c05120518051e0524057405760578057a057c057e09740978097c0980098409a009a209a409a609a809ac09ae09b009b209b40b150b230b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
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
  let h19 := pos h (eq130 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq101 r) rfl
  let h36 := pos h (eq103 r) rfl
  let h37 := pos h (eq105 r) rfl
  let h38 := pos h (eq107 r) rfl
  let h39 := pos h (eq109 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 0 4 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_3_10_up r 4 h9 h10 h11 h12 h13)
    (cut0_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut4_0_z_10p r 0 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 0 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 0 3 h30 h31 h32 h33 h34)
    (cut3_0_z_10p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 0 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_3_z_up r 3 4)

theorem seed14133 (r : Model) : Yes (asgn r) (seeds 14133) :=
  moveClause r 14133 (sparseMask 0xd0102010a010e011201160138013c01400144016001640168016c050c0518051e0524052a0590059205940596059805aa05ac05ae05b006120618061e0624067c067e068006820684069406960698069a06e706f006f606fc0702075407560758075a0768076a076c076e0b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq653 r) rfl
  let h6 := pos h (eq656 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq778 r) rfl
  let h10 := pos h (eq781 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq889 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq134 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq157 r) rfl
  let h32 := pos h (eq159 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq177 r) rfl
  let h45 := pos h (eq179 r) rfl
  let h46 := pos h (eq181 r) rfl
  let h47 := pos h (eq183 r) rfl
  let h48 := pos h (eq726 r) rfl
  let h49 := pos h (eq727 r) rfl
  let h50 := pos h (eq728 r) rfl
  let h51 := pos h (eq729 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 0 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_6_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_6_up r 4 h9 h10 h11 h12)
    (cut0_6_z_5p r 6 h13 h14 h15 h16)
    (cut4_0_z_6p r 0 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_6_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_6p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 4 5 h40 h41 h42 h43)
    (cut6_0_z_up r 5 6 h44 h45 h46 h47)
    (cut6_4_z_up r 5 0 h48 h49 h50 h51)
    (cut6_5_z_up r 5 4 h52 h53 h54 h55)

theorem seed14134 (r : Model) : Yes (asgn r) (seeds 14134) :=
  moveClause r 14134 (sparseMask 0x1301020106010e011201160134013c014001440186018a018e050c0512051e0524052a0590059205940596059805c205c405c6060c0618061e0624067c067e06800682068406aa06ac06ae07b107b807be07c407ca081408160818081a08260828082a082c0b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq656 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq781 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq989 r) rfl
  let h14 := pos h (eq992 r) rfl
  let h15 := pos h (eq995 r) rfl
  let h16 := pos h (eq998 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1035 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq159 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq738 r) rfl
  let h48 := pos h (eq739 r) rfl
  let h49 := pos h (eq740 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 0 4 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_7_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_7_up r 4 h9 h10 h11 h12)
    (cut0_7_z_5p r 7 h13 h14 h15 h16)
    (cut4_0_z_7p r 0 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_7_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_7p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 4 5 h40 h41 h42 h43)
    (cut7_0_z_up r 5 7 h44 h45 h46)
    (cut7_4_z_up r 5 0 h47 h48 h49)
    (cut7_5_z_up r 5 4 h50 h51 h52)

theorem seed14135 (r : Model) : Yes (asgn r) (seeds 14135) :=
  moveClause r 14135 (sparseMask 0x1901020106010a01120116013401380140014401a601aa050c051205180524052a0590059205940596059805d805da060c0612061e0624067c067e06800682068406be06c00865086c08700876087c08be08c008c208c408ce08d008d208d40b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq784 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1120 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq161 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  let h46 := pos h (eq749 r) rfl
  let h47 := pos h (eq750 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 0 4 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_8_up r 4 h9 h10 h11 h12)
    (cut0_8_z_5p r 8 h13 h14 h15 h16)
    (cut4_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_8_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_8p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 4 5 h40 h41 h42 h43)
    (cut8_0_z_up r 5 8 h44 h45)
    (cut8_4_z_up r 5 0 h46 h47)
    (cut8_5_z_up r 5 4 h48 h49)

theorem seed14136 (r : Model) : Yes (asgn r) (seeds 14136) :=
  moveClause r 14136 (sparseMask 0x1f01020106010a010e011601340138013c014401c0050c05120518051e052a0590059205940596059805ec060c061206180624067c067e06800682068406d008fd09040908090c0912094409460948094a09500952095409560b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq787 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1187 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq163 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq759 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 0 4 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_9_up r 4 h9 h10 h11 h12)
    (cut0_9_z_5p r 9 h13 h14 h15 h16)
    (cut4_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_9_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_9p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 4 5 h40 h41 h42 h43)
    (cut9_0_z_up r 5 9 h44)
    (cut9_4_z_up r 5 0 h45)
    (cut9_5_z_up r 5 4 h46)

theorem seed14137 (r : Model) : Yes (asgn r) (seeds 14137) :=
  moveClause r 14137 (sparseMask 0x2501020106010a010e011201340138013c0140050c05120518051e052405900592059405960598060c06120618061e067c067e06800682068409710978097c0980098409ae09b009b209b409b809ba09bc09be0b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq775 r) rfl
  let h10 := pos h (eq778 r) rfl
  let h11 := pos h (eq781 r) rfl
  let h12 := pos h (eq784 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq138 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq155 r) rfl
  let h32 := pos h (eq157 r) rfl
  let h33 := pos h (eq159 r) rfl
  let h34 := pos h (eq161 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 0 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_5_10_up r 4 h9 h10 h11 h12)
    (cut0_10_z_5p r 10 h13 h14 h15 h16)
    (cut4_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_10_z_5p r 0 h27 h28 h29 h30)
    (cut5_0_z_10p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 4 5 h40 h41 h42 h43)
    (cut10_0_z_up r 5 10)
    (cut10_4_z_up r 5 0)
    (cut10_5_z_up r 5 4)

theorem seed14138 (r : Model) : Yes (asgn r) (seeds 14138) :=
  moveClause r 14138 (sparseMask 0x1901020106010a0112011601600168016c01a601aa050c051205180524052a05aa05ac05ae05b005d805da06ea06f006fc07020752075407560758075a078e07900868086908700876087c08bc08c008c208c408de08e008e20b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq895 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq181 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  let h43 := pos h (eq749 r) rfl
  let h44 := pos h (eq750 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 0 4 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_8_up r 4 h9 h10 h11 h12)
    (cut0_8_z_6p r 8 h13 h14 h15 h16)
    (cut4_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_8_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_8p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 0 h34 h35 h36 h37)
    (cut6_8_z_up r 4 6 h38 h39 h40)
    (cut8_0_z_up r 6 8 h41 h42)
    (cut8_4_z_up r 6 0 h43 h44)
    (cut8_6_z_up r 6 4 h45 h46)

theorem seed14139 (r : Model) : Yes (asgn r) (seeds 14139) :=
  moveClause r 14139 (sparseMask 0x1f01020106010a010e011601600164016c01c0050c05120518051e052a05aa05ac05ae05b005ec06ea06f006f607020752075407560758075a079e090009010908090c0912094209460948094a095c095e09600b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq898 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq759 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 0 4 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_9_up r 4 h9 h10 h11 h12)
    (cut0_9_z_6p r 9 h13 h14 h15 h16)
    (cut4_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_9_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_9p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 0 h34 h35 h36 h37)
    (cut6_9_z_up r 4 6 h38 h39 h40)
    (cut9_0_z_up r 6 9 h41)
    (cut9_4_z_up r 6 0 h42)
    (cut9_6_z_up r 6 4 h43)

theorem seed14140 (r : Model) : Yes (asgn r) (seeds 14140) :=
  moveClause r 14140 (sparseMask 0x2501020106010a010e0112016001640168050c05120518051e052405aa05ac05ae05b006ea06f006f606fc0752075407560758075a09740975097c0980098409ac09b009b209b409c209c409c60b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq886 r) rfl
  let h10 := pos h (eq889 r) rfl
  let h11 := pos h (eq892 r) rfl
  let h12 := pos h (eq895 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq138 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq181 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 0 4 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_6_10_up r 4 h9 h10 h11 h12)
    (cut0_10_z_6p r 10 h13 h14 h15 h16)
    (cut4_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_10_z_6p r 0 h27 h28 h29 h30)
    (cut6_0_z_10p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 0 h34 h35 h36 h37)
    (cut6_10_z_up r 4 6 h38 h39 h40)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)

theorem seed14141 (r : Model) : Yes (asgn r) (seeds 14141) :=
  moveClause r 14141 (sparseMask 0x1901020106010a01120116018a018e01a601aa050c051205180524052a05c205c405c605d805da07b407b807c407ca0812081408160818081a0848084a0868086c086d0876087c08bc08be08c208c408ec08ee0b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq659 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1077 r) rfl
  let h14 := pos h (eq1079 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq198 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq212 r) rfl
  let h39 := pos h (eq214 r) rfl
  let h40 := pos h (eq749 r) rfl
  let h41 := pos h (eq750 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 0 4 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_8_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_8_up r 4 h9 h10 h11 h12)
    (cut0_8_z_7p r 8 h13 h14 h15 h16)
    (cut4_0_z_8p r 0 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_8_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_8p r 4 h31 h32)
    (cut7_4_z_up r 4 0 h33 h34 h35)
    (cut7_8_z_up r 4 7 h36 h37)
    (cut8_0_z_up r 7 8 h38 h39)
    (cut8_4_z_up r 7 0 h40 h41)
    (cut8_7_z_up r 7 4 h42 h43)

theorem seed14142 (r : Model) : Yes (asgn r) (seeds 14142) :=
  moveClause r 14142 (sparseMask 0x1f01020106010a010e01160186018e01c0050c05120518051e052a05c205c405c605ec07b407b807be07ca0812081408160818081a0856090009040905090c0912094209440948094a096609680b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq998 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq200 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq759 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 0 4 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_9_up r 4 h9 h10 h11 h12)
    (cut0_9_z_7p r 9 h13 h14 h15 h16)
    (cut4_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_9_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_9p r 4 h31 h32)
    (cut7_4_z_up r 4 0 h33 h34 h35)
    (cut7_9_z_up r 4 7 h36 h37)
    (cut9_0_z_up r 7 9 h38)
    (cut9_4_z_up r 7 0 h39)
    (cut9_7_z_up r 7 4 h40)

theorem seed14143 (r : Model) : Yes (asgn r) (seeds 14143) :=
  moveClause r 14143 (sparseMask 0x2501020106010a010e01120186018a050c05120518051e052405c205c405c607b407b807be07c40812081408160818081a0974097809790980098409ac09ae09b209b409ca09cc0b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq138 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq196 r) rfl
  let h32 := pos h (eq198 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 0 4 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_7_10_up r 4 h9 h10 h11 h12)
    (cut0_10_z_7p r 10 h13 h14 h15 h16)
    (cut4_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_10_z_7p r 0 h27 h28 h29 h30)
    (cut7_0_z_10p r 4 h31 h32)
    (cut7_4_z_up r 4 0 h33 h34 h35)
    (cut7_10_z_up r 4 7 h36 h37)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)

theorem seed14144 (r : Model) : Yes (asgn r) (seeds 14144) :=
  moveClause r 14144 (sparseMask 0x1f01020106010a010e011601aa01c0050c05120518051e052a05d805da05ec0868086c0870087c08bc08be08c008c208c408f609000904090809090912094209440946094a096e0b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq662 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1087 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq214 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq759 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 0 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_9_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_9_up r 4 h9 h10 h11 h12)
    (cut0_9_z_8p r 9 h13 h14 h15 h16)
    (cut4_0_z_9p r 0 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_9_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_9p r 4 h31)
    (cut8_4_z_up r 4 0 h32 h33)
    (cut8_9_z_up r 4 8 h34)
    (cut9_0_z_up r 8 9 h35)
    (cut9_4_z_up r 8 0 h36)
    (cut9_8_z_up r 8 4 h37)

theorem seed14145 (r : Model) : Yes (asgn r) (seeds 14145) :=
  moveClause r 14145 (sparseMask 0x2501020106010a010e011201a6050c05120518051e052405d805da0868086c0870087608bc08be08c008c208c409740978097c097d098409ac09ae09b009b409d00b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq1077 r) rfl
  let h10 := pos h (eq1079 r) rfl
  let h11 := pos h (eq1081 r) rfl
  let h12 := pos h (eq1084 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq138 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 0 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_8_10_up r 4 h9 h10 h11 h12)
    (cut0_10_z_8p r 10 h13 h14 h15 h16)
    (cut4_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_10_z_8p r 0 h27 h28 h29 h30)
    (cut8_0_z_10p r 4 h31)
    (cut8_4_z_up r 4 0 h32 h33)
    (cut8_10_z_up r 4 8 h34)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)

theorem seed14146 (r : Model) : Yes (asgn r) (seeds 14146) :=
  moveClause r 14146 (sparseMask 0x2501020106010a010e0112050c05120518051e052405ec090009040908090c0942094409460948094a09740978097c0980098109ac09ae09b009b20b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq647 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq653 r) rfl
  let h7 := pos h (eq656 r) rfl
  let h8 := pos h (eq659 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1159 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq132 r) rfl
  let h19 := pos h (eq134 r) rfl
  let h20 := pos h (eq136 r) rfl
  let h21 := pos h (eq138 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1242 r) rfl
  let h31 := pos h (eq759 r) rfl
  fourTest r.q 0 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_4_10_up r 0 h4 h5 h6 h7 h8)
    (cut0_9_10_up r 4 h9 h10 h11 h12)
    (cut0_10_z_9p r 10 h13 h14 h15 h16)
    (cut4_0_z_10p r 0 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 0 4 h22 h23 h24 h25 h26)
    (cut4_10_z_9p r 0 h27 h28 h29 h30)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h31)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)

theorem seed14147 (r : Model) : Yes (asgn r) (seeds 14147) :=
  moveClause r 14147 (sparseMask 0x190040004a005e0068013401380140014401a601aa01df01e801ee01fa02000278027a027c027e028002c002c2060c0612061e0624063406360638063a063c06be06c00868086c08700876087c0888088a088c088e08ce08d008d208d40a410b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq245 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq254 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq161 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq33 r) rfl
  let h31 := pos h (eq38 r) rfl
  let h32 := pos h (eq48 r) rfl
  let h33 := pos h (eq53 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1093 r) rfl
  let h40 := pos h (eq1094 r) rfl
  let h41 := pos h (eq1095 r) rfl
  let h42 := pos h (eq1096 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq353 r) rfl
  let h48 := pos h (eq354 r) rfl
  fourTest r.q 0 5 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_1_8_5p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut5_0_z_8p r 0 h17 h18 h19 h20)
    (cut5_1_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 0 1 h26 h27 h28 h29)
    (cut1_0_5_8p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut1_8_5_up r 1 h39 h40 h41 h42)
    (cut8_0_z_up r 1 8 h43 h44)
    (cut8_5_z_up r 1 0 h45 h46)
    (cut8_1_z_up r 1 5 h47 h48)

theorem seed14148 (r : Model) : Yes (asgn r) (seeds 14148) :=
  moveClause r 14148 (sparseMask 0x1f0040004a0054006801340138013c014401c001df01e801ee01f402000278027a027c027e028002d4060c061206180624063406360638063a063c06d0090009040908090c0912091a091c091e092009500952095409560a490b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq245 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq33 r) rfl
  let h31 := pos h (eq38 r) rfl
  let h32 := pos h (eq43 r) rfl
  let h33 := pos h (eq53 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1166 r) rfl
  let h40 := pos h (eq1167 r) rfl
  let h41 := pos h (eq1168 r) rfl
  let h42 := pos h (eq1169 r) rfl
  let h43 := pos h (eq225 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq363 r) rfl
  fourTest r.q 0 5 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_1_9_5p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut5_0_z_9p r 0 h17 h18 h19 h20)
    (cut5_1_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 0 1 h26 h27 h28 h29)
    (cut1_0_5_9p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut1_9_5_up r 1 h39 h40 h41 h42)
    (cut9_0_z_up r 1 9 h43)
    (cut9_5_z_up r 1 0 h44)
    (cut9_1_z_up r 1 5 h45)

theorem seed14149 (r : Model) : Yes (asgn r) (seeds 14149) :=
  moveClause r 14149 (sparseMask 0x250040004a0054005e01340138013c014001df01e801ee01f401fa0278027a027c027e0280060c06120618061e063406360638063a063c09740978097c09800984098a098c098e099009b809ba09bc09be0a4d0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq245 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq254 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq161 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq33 r) rfl
  let h31 := pos h (eq38 r) rfl
  let h32 := pos h (eq43 r) rfl
  let h33 := pos h (eq48 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 0 5 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_1_10_5p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut5_0_z_10p r 0 h17 h18 h19 h20)
    (cut5_1_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 0 1 h26 h27 h28 h29)
    (cut1_0_5_10p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut1_10_5_up r 1 h39 h40 h41 h42)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_1_z_up r 1 5)

theorem seed14150 (r : Model) : Yes (asgn r) (seeds 14150) :=
  moveClause r 14150 (sparseMask 0x1900920096009e00a2013401380140014401a601aa02f302fc0302030e031403860388038a038c038e03ce03d0060c0612061e0624064c064e06500652065406be06c00868086c08700876087c089a089c089e08a008ce08d008d208d40aa90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq383 r) rfl
  let h9 := pos h (eq386 r) rfl
  let h10 := pos h (eq392 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq161 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq74 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq80 r) rfl
  let h33 := pos h (eq82 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 0 5 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_2_8_5p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut5_0_z_8p r 0 h17 h18 h19 h20)
    (cut5_2_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 0 2 h26 h27 h28 h29)
    (cut2_0_5_8p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut2_8_5_up r 2 h39 h40 h41 h42)
    (cut8_0_z_up r 2 8 h43 h44)
    (cut8_5_z_up r 2 0 h45 h46)
    (cut8_2_z_up r 2 5 h47 h48)

theorem seed14151 (r : Model) : Yes (asgn r) (seeds 14151) :=
  moveClause r 14151 (sparseMask 0x1f00920096009a00a201340138013c014401c002f302fc03020308031403860388038a038c038e03e2060c061206180624064c064e06500652065406d0090009040908090c09120928092a092c092e09500952095409560aaf0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq383 r) rfl
  let h9 := pos h (eq386 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq74 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq82 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1173 r) rfl
  let h40 := pos h (eq1174 r) rfl
  let h41 := pos h (eq1175 r) rfl
  let h42 := pos h (eq1176 r) rfl
  let h43 := pos h (eq225 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq498 r) rfl
  fourTest r.q 0 5 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_2_9_5p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut5_0_z_9p r 0 h17 h18 h19 h20)
    (cut5_2_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 0 2 h26 h27 h28 h29)
    (cut2_0_5_9p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut2_9_5_up r 2 h39 h40 h41 h42)
    (cut9_0_z_up r 2 9 h43)
    (cut9_5_z_up r 2 0 h44)
    (cut9_2_z_up r 2 5 h45)

theorem seed14152 (r : Model) : Yes (asgn r) (seeds 14152) :=
  moveClause r 14152 (sparseMask 0x2500920096009a009e01340138013c014002f302fc03020308030e03860388038a038c038e060c06120618061e064c064e06500652065409740978097c0980098409960998099a099c09b809ba09bc09be0ab30b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq383 r) rfl
  let h9 := pos h (eq386 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq392 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq161 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq74 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq80 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1228 r) rfl
  let h40 := pos h (eq1229 r) rfl
  let h41 := pos h (eq1230 r) rfl
  let h42 := pos h (eq1231 r) rfl
  fourTest r.q 0 5 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_2_10_5p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut5_0_z_10p r 0 h17 h18 h19 h20)
    (cut5_2_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 0 2 h26 h27 h28 h29)
    (cut2_0_5_10p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut2_10_5_up r 2 h39 h40 h41 h42)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_2_z_up r 2 5)

theorem seed14153 (r : Model) : Yes (asgn r) (seeds 14153) :=
  moveClause r 14153 (sparseMask 0x1900cc00d000d800dc013401380140014401a601aa0401040a0410041c0422048e049004920494049604d604d8060c0612061e0624066406660668066a066c06be06c00868086c08700876087c08ac08ae08b008b208ce08d008d208d40b0b0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq518 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq527 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq161 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq103 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq109 r) rfl
  let h33 := pos h (eq111 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1111 r) rfl
  let h40 := pos h (eq1112 r) rfl
  let h41 := pos h (eq1113 r) rfl
  let h42 := pos h (eq1114 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq620 r) rfl
  let h48 := pos h (eq621 r) rfl
  fourTest r.q 0 5 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_3_8_5p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut5_0_z_8p r 0 h17 h18 h19 h20)
    (cut5_3_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 0 3 h26 h27 h28 h29)
    (cut3_0_5_8p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut3_8_5_up r 3 h39 h40 h41 h42)
    (cut8_0_z_up r 3 8 h43 h44)
    (cut8_5_z_up r 3 0 h45 h46)
    (cut8_3_z_up r 3 5 h47 h48)

theorem seed14154 (r : Model) : Yes (asgn r) (seeds 14154) :=
  moveClause r 14154 (sparseMask 0x1f00cc00d000d400dc01340138013c014401c00401040a041004160422048e049004920494049604ea060c061206180624066406660668066a066c06d0090009040908090c091209360938093a093c09500952095409560b110b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq518 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq103 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq111 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq225 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 0 5 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_3_9_5p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut5_0_z_9p r 0 h17 h18 h19 h20)
    (cut5_3_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 0 3 h26 h27 h28 h29)
    (cut3_0_5_9p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut3_9_5_up r 3 h39 h40 h41 h42)
    (cut9_0_z_up r 3 9 h43)
    (cut9_5_z_up r 3 0 h44)
    (cut9_3_z_up r 3 5 h45)

theorem seed14155 (r : Model) : Yes (asgn r) (seeds 14155) :=
  moveClause r 14155 (sparseMask 0x2500cc00d000d400d801340138013c01400401040a04100416041c048e0490049204940496060c06120618061e066406660668066a066c09740978097c0980098409a209a409a609a809b809ba09bc09be0b150b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq518 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq527 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq161 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq103 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq109 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 0 5 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_3_10_5p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut5_0_z_10p r 0 h17 h18 h19 h20)
    (cut5_3_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 0 3 h26 h27 h28 h29)
    (cut3_0_5_10p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut3_10_5_up r 3 h39 h40 h41 h42)
    (cut10_0_z_up r 3 10)
    (cut10_5_z_up r 3 0)
    (cut10_3_z_up r 3 5)

theorem seed14156 (r : Model) : Yes (asgn r) (seeds 14156) :=
  moveClause r 14156 (sparseMask 0x190106010a01120116013401380140014401a601aa0509051205180524052a0590059205940596059805d805da060c0612061e0624067c067e06800682068406be06c00868086c08700876087c08be08c008c208c408ce08d008d208d40b6b0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq650 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq659 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq161 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq132 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq138 r) rfl
  let h33 := pos h (eq140 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1120 r) rfl
  let h40 := pos h (eq1121 r) rfl
  let h41 := pos h (eq1122 r) rfl
  let h42 := pos h (eq1123 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq749 r) rfl
  let h48 := pos h (eq750 r) rfl
  fourTest r.q 0 5 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_4_8_5p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut5_0_z_8p r 0 h17 h18 h19 h20)
    (cut5_4_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 0 4 h26 h27 h28 h29)
    (cut4_0_5_8p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut4_8_5_up r 4 h39 h40 h41 h42)
    (cut8_0_z_up r 4 8 h43 h44)
    (cut8_5_z_up r 4 0 h45 h46)
    (cut8_4_z_up r 4 5 h47 h48)

theorem seed14157 (r : Model) : Yes (asgn r) (seeds 14157) :=
  moveClause r 14157 (sparseMask 0x1f0106010a010e011601340138013c014401c0050905120518051e052a0590059205940596059805ec060c061206180624067c067e06800682068406d0090009040908090c0912094409460948094a09500952095409560b710b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq650 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq163 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq132 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq140 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1187 r) rfl
  let h40 := pos h (eq1188 r) rfl
  let h41 := pos h (eq1189 r) rfl
  let h42 := pos h (eq1190 r) rfl
  let h43 := pos h (eq225 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq759 r) rfl
  fourTest r.q 0 5 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_4_9_5p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut5_0_z_9p r 0 h17 h18 h19 h20)
    (cut5_4_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 0 4 h26 h27 h28 h29)
    (cut4_0_5_9p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut4_9_5_up r 4 h39 h40 h41 h42)
    (cut9_0_z_up r 4 9 h43)
    (cut9_5_z_up r 4 0 h44)
    (cut9_4_z_up r 4 5 h45)

theorem seed14158 (r : Model) : Yes (asgn r) (seeds 14158) :=
  moveClause r 14158 (sparseMask 0x250106010a010e011201340138013c0140050905120518051e052405900592059405960598060c06120618061e067c067e06800682068409740978097c0980098409ae09b009b209b409b809ba09bc09be0b750b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq650 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq659 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq155 r) rfl
  let h18 := pos h (eq157 r) rfl
  let h19 := pos h (eq159 r) rfl
  let h20 := pos h (eq161 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq132 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq138 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1240 r) rfl
  let h40 := pos h (eq1241 r) rfl
  let h41 := pos h (eq1242 r) rfl
  let h42 := pos h (eq1243 r) rfl
  fourTest r.q 0 5 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_4_10_5p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut5_0_z_10p r 0 h17 h18 h19 h20)
    (cut5_4_z_up r 0 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 0 4 h26 h27 h28 h29)
    (cut4_0_5_10p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 0 h34 h35 h36 h37 h38)
    (cut4_10_5_up r 4 h39 h40 h41 h42)
    (cut10_0_z_up r 4 10)
    (cut10_5_z_up r 4 0)
    (cut10_4_z_up r 4 5)

theorem seed14159 (r : Model) : Yes (asgn r) (seeds 14159) :=
  moveClause r 14159 (sparseMask 0x19013401380140014401600168016c01a601aa060c0612061e0624069406960698069a06be06c006e706f006fc07020768076a076c076e078e07900868086908700876087c08d008d208d408de08e008e20b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq889 r) rfl
  let h9 := pos h (eq895 r) rfl
  let h10 := pos h (eq898 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1081 r) rfl
  let h13 := pos h (eq1084 r) rfl
  let h14 := pos h (eq1087 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq161 r) rfl
  let h18 := pos h (eq163 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq177 r) rfl
  let h27 := pos h (eq181 r) rfl
  let h28 := pos h (eq183 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1136 r) rfl
  let h34 := pos h (eq1137 r) rfl
  let h35 := pos h (eq1138 r) rfl
  let h36 := pos h (eq212 r) rfl
  let h37 := pos h (eq214 r) rfl
  let h38 := pos h (eq864 r) rfl
  let h39 := pos h (eq865 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  fourTest r.q 0 5 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_6_8_5p r h8 h9 h10)
    (cut0_8_z_6p r 8 h11 h12 h13 h14)
    (cut5_0_z_8p r 0 h15 h16 h17 h18)
    (cut5_6_z_up r 0 5 h19 h20 h21 h22)
    (cut5_8_z_6p r 0 h23 h24 h25)
    (cut6_0_z_8p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 0 h29 h30 h31 h32)
    (cut6_8_z_up r 5 6 h33 h34 h35)
    (cut8_0_z_up r 6 8 h36 h37)
    (cut8_5_z_up r 6 0 h38 h39)
    (cut8_6_z_up r 6 5 h40 h41)

theorem seed14160 (r : Model) : Yes (asgn r) (seeds 14160) :=
  moveClause r 14160 (sparseMask 0x1f01340138013c014401600164016c01c0060c061206180624069406960698069a06d006e706f006f607020768076a076c076e079e090009010908090c0912095209540956095c095e09600b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq889 r) rfl
  let h9 := pos h (eq892 r) rfl
  let h10 := pos h (eq898 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq163 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq177 r) rfl
  let h27 := pos h (eq179 r) rfl
  let h28 := pos h (eq183 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1199 r) rfl
  let h34 := pos h (eq1200 r) rfl
  let h35 := pos h (eq1201 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq873 r) rfl
  let h38 := pos h (eq976 r) rfl
  fourTest r.q 0 5 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_6_9_5p r h8 h9 h10)
    (cut0_9_z_6p r 9 h11 h12 h13 h14)
    (cut5_0_z_9p r 0 h15 h16 h17 h18)
    (cut5_6_z_up r 0 5 h19 h20 h21 h22)
    (cut5_9_z_6p r 0 h23 h24 h25)
    (cut6_0_z_9p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 0 h29 h30 h31 h32)
    (cut6_9_z_up r 5 6 h33 h34 h35)
    (cut9_0_z_up r 6 9 h36)
    (cut9_5_z_up r 6 0 h37)
    (cut9_6_z_up r 6 5 h38)

theorem seed14161 (r : Model) : Yes (asgn r) (seeds 14161) :=
  moveClause r 14161 (sparseMask 0x2501340138013c0140016001640168060c06120618061e069406960698069a06e706f006f606fc0768076a076c076e09740975097c0980098409ba09bc09be09c209c409c60b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq889 r) rfl
  let h9 := pos h (eq892 r) rfl
  let h10 := pos h (eq895 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq177 r) rfl
  let h27 := pos h (eq179 r) rfl
  let h28 := pos h (eq181 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1250 r) rfl
  let h34 := pos h (eq1251 r) rfl
  let h35 := pos h (eq1252 r) rfl
  fourTest r.q 0 5 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_6_10_5p r h8 h9 h10)
    (cut0_10_z_6p r 10 h11 h12 h13 h14)
    (cut5_0_z_10p r 0 h15 h16 h17 h18)
    (cut5_6_z_up r 0 5 h19 h20 h21 h22)
    (cut5_10_z_6p r 0 h23 h24 h25)
    (cut6_0_z_10p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 0 h29 h30 h31 h32)
    (cut6_10_z_up r 5 6 h33 h34 h35)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)

theorem seed14162 (r : Model) : Yes (asgn r) (seeds 14162) :=
  moveClause r 14162 (sparseMask 0x190134013801400144018a018e01a601aa060c0612061e062406aa06ac06ae06be06c007b107b807c407ca08260828082a082c0848084a0868086c086d0876087c08ce08d208d408ec08ee0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq784 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq989 r) rfl
  let h9 := pos h (eq995 r) rfl
  let h10 := pos h (eq998 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1079 r) rfl
  let h13 := pos h (eq1084 r) rfl
  let h14 := pos h (eq1087 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq161 r) rfl
  let h18 := pos h (eq163 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq198 r) rfl
  let h27 := pos h (eq200 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  fourTest r.q 0 5 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_8_up r 0 h4 h5 h6 h7)
    (cut0_7_8_5p r h8 h9 h10)
    (cut0_8_z_7p r 8 h11 h12 h13 h14)
    (cut5_0_z_8p r 0 h15 h16 h17 h18)
    (cut5_7_z_up r 0 5 h19 h20 h21 h22)
    (cut5_8_z_7p r 0 h23 h24 h25)
    (cut7_0_z_8p r 5 h26 h27)
    (cut7_5_z_up r 5 0 h28 h29 h30)
    (cut7_8_z_up r 5 7 h31 h32)
    (cut8_0_z_up r 7 8 h33 h34)
    (cut8_5_z_up r 7 0 h35 h36)
    (cut8_7_z_up r 7 5 h37 h38)

theorem seed14163 (r : Model) : Yes (asgn r) (seeds 14163) :=
  moveClause r 14163 (sparseMask 0x1f01340138013c01440186018e01c0060c06120618062406aa06ac06ae06d007b107b807be07ca08260828082a082c0856090009040905090c0912095009540956096609680b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq989 r) rfl
  let h9 := pos h (eq992 r) rfl
  let h10 := pos h (eq998 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq163 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq196 r) rfl
  let h27 := pos h (eq200 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq225 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  fourTest r.q 0 5 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_7_9_5p r h8 h9 h10)
    (cut0_9_z_7p r 9 h11 h12 h13 h14)
    (cut5_0_z_9p r 0 h15 h16 h17 h18)
    (cut5_7_z_up r 0 5 h19 h20 h21 h22)
    (cut5_9_z_7p r 0 h23 h24 h25)
    (cut7_0_z_9p r 5 h26 h27)
    (cut7_5_z_up r 5 0 h28 h29 h30)
    (cut7_9_z_up r 5 7 h31 h32)
    (cut9_0_z_up r 7 9 h33)
    (cut9_5_z_up r 7 0 h34)
    (cut9_7_z_up r 7 5 h35)

theorem seed14164 (r : Model) : Yes (asgn r) (seeds 14164) :=
  moveClause r 14164 (sparseMask 0x2501340138013c01400186018a060c06120618061e06aa06ac06ae07b107b807be07c408260828082a082c0974097809790980098409b809bc09be09ca09cc0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq989 r) rfl
  let h9 := pos h (eq992 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq196 r) rfl
  let h27 := pos h (eq198 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1254 r) rfl
  let h32 := pos h (eq1255 r) rfl
  fourTest r.q 0 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_7_10_5p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut5_0_z_10p r 0 h15 h16 h17 h18)
    (cut5_7_z_up r 0 5 h19 h20 h21 h22)
    (cut5_10_z_7p r 0 h23 h24 h25)
    (cut7_0_z_10p r 5 h26 h27)
    (cut7_5_z_up r 5 0 h28 h29 h30)
    (cut7_10_z_up r 5 7 h31 h32)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)

theorem seed14165 (r : Model) : Yes (asgn r) (seeds 14165) :=
  moveClause r 14165 (sparseMask 0x1f01340138013c014401aa01c0060c06120618062406be06c006d00865086c0870087c08ce08d008d208d408f609000904090809090912095009520956096e0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq787 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1157 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq163 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1208 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq873 r) rfl
  let h32 := pos h (eq1148 r) rfl
  fourTest r.q 0 5 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_9_up r 0 h4 h5 h6 h7)
    (cut0_8_9_5p r h8 h9 h10)
    (cut0_9_z_8p r 9 h11 h12 h13 h14)
    (cut5_0_z_9p r 0 h15 h16 h17 h18)
    (cut5_8_z_up r 0 5 h19 h20 h21 h22)
    (cut5_9_z_8p r 0 h23 h24 h25)
    (cut8_0_z_9p r 5 h26)
    (cut8_5_z_up r 5 0 h27 h28)
    (cut8_9_z_up r 5 8 h29)
    (cut9_0_z_up r 8 9 h30)
    (cut9_5_z_up r 8 0 h31)
    (cut9_8_z_up r 8 5 h32)

theorem seed14166 (r : Model) : Yes (asgn r) (seeds 14166) :=
  moveClause r 14166 (sparseMask 0x2501340138013c014001a6060c06120618061e06be06c00865086c0870087608ce08d008d208d409740978097c097d098409b809ba09be09d00b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1257 r) rfl
  fourTest r.q 0 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_8_10_5p r h8 h9 h10)
    (cut0_10_z_8p r 10 h11 h12 h13 h14)
    (cut5_0_z_10p r 0 h15 h16 h17 h18)
    (cut5_8_z_up r 0 5 h19 h20 h21 h22)
    (cut5_10_z_8p r 0 h23 h24 h25)
    (cut8_0_z_10p r 5 h26)
    (cut8_5_z_up r 5 0 h27 h28)
    (cut8_10_z_up r 5 8 h29)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)

theorem seed14167 (r : Model) : Yes (asgn r) (seeds 14167) :=
  moveClause r 14167 (sparseMask 0x2501340138013c0140060c06120618061e06d008fd09040908090c095009520954095609740978097c0980098109b809ba09bc0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq775 r) rfl
  let h5 := pos h (eq778 r) rfl
  let h6 := pos h (eq781 r) rfl
  let h7 := pos h (eq784 r) rfl
  let h8 := pos h (eq1155 r) rfl
  let h9 := pos h (eq1157 r) rfl
  let h10 := pos h (eq1159 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq155 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  let h26 := pos h (eq873 r) rfl
  fourTest r.q 0 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_5_10_up r 0 h4 h5 h6 h7)
    (cut0_9_10_5p r h8 h9 h10)
    (cut0_10_z_9p r 10 h11 h12 h13 h14)
    (cut5_0_z_10p r 0 h15 h16 h17 h18)
    (cut5_9_z_up r 0 5 h19 h20 h21 h22)
    (cut5_10_z_9p r 0 h23 h24 h25)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h26)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)

theorem seed14168 (r : Model) : Yes (asgn r) (seeds 14168) :=
  moveClause r 14168 (sparseMask 0x190036004a005e006801600168016c01a601aa01e201e501ee01fa0200029202940296029802c002c206ea06f006fc070207100712071407160718078e07900868086c08700876087c0886088a088c088e08de08e008e20a410bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq895 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq254 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq181 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq28 r) rfl
  let h28 := pos h (eq38 r) rfl
  let h29 := pos h (eq48 r) rfl
  let h30 := pos h (eq53 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1092 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 0 6 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_8_up r 0 h4 h5 h6 h7)
    (cut0_1_8_6p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut6_0_z_8p r 0 h17 h18 h19)
    (cut6_1_z_up r 0 6 h20 h21 h22 h23)
    (cut6_8_z_up r 0 1 h24 h25 h26)
    (cut1_0_6_8p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut1_8_6_up r 1 h36 h37 h38 h39)
    (cut8_0_z_up r 1 8 h40 h41)
    (cut8_6_z_up r 1 0 h42 h43)
    (cut8_1_z_up r 1 6 h44 h45)

theorem seed14169 (r : Model) : Yes (asgn r) (seeds 14169) :=
  moveClause r 14169 (sparseMask 0x1f0036004a0054006801600164016c01c001e201e501ee01f40200029202940296029802d406ea06f006f6070207100712071407160718079e090009040908090c09120918091c091e0920095c095e09600a490bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq28 r) rfl
  let h28 := pos h (eq38 r) rfl
  let h29 := pos h (eq43 r) rfl
  let h30 := pos h (eq53 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1165 r) rfl
  let h37 := pos h (eq1167 r) rfl
  let h38 := pos h (eq1168 r) rfl
  let h39 := pos h (eq1169 r) rfl
  let h40 := pos h (eq225 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq363 r) rfl
  fourTest r.q 0 6 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_1_9_6p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut6_0_z_9p r 0 h17 h18 h19)
    (cut6_1_z_up r 0 6 h20 h21 h22 h23)
    (cut6_9_z_up r 0 1 h24 h25 h26)
    (cut1_0_6_9p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut1_9_6_up r 1 h36 h37 h38 h39)
    (cut9_0_z_up r 1 9 h40)
    (cut9_6_z_up r 1 0 h41)
    (cut9_1_z_up r 1 6 h42)

theorem seed14170 (r : Model) : Yes (asgn r) (seeds 14170) :=
  moveClause r 14170 (sparseMask 0x250036004a0054005e01600164016801e201e501ee01f401fa029202940296029806ea06f006f606fc0710071207140716071809740978097c098009840988098c098e099009c209c409c60a4d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq248 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq254 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq28 r) rfl
  let h28 := pos h (eq38 r) rfl
  let h29 := pos h (eq43 r) rfl
  let h30 := pos h (eq48 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1221 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 0 6 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_1_10_6p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut6_0_z_10p r 0 h17 h18 h19)
    (cut6_1_z_up r 0 6 h20 h21 h22 h23)
    (cut6_10_z_up r 0 1 h24 h25 h26)
    (cut1_0_6_10p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut1_10_6_up r 1 h36 h37 h38 h39)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_1_z_up r 1 6)

theorem seed14171 (r : Model) : Yes (asgn r) (seeds 14171) :=
  moveClause r 14171 (sparseMask 0x13008e009a009e00a201640168016c0186018a018e02f602f90308030e031403a003a203a403a603b803ba03bc06ea06f606fc070207260728072a072c072e077c077e078007b407b807be07c407ca07ea07ee07f007f20838083a083c0aa10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq892 r) rfl
  let h6 := pos h (eq895 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq389 r) rfl
  let h10 := pos h (eq392 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq987 r) rfl
  let h13 := pos h (eq989 r) rfl
  let h14 := pos h (eq992 r) rfl
  let h15 := pos h (eq995 r) rfl
  let h16 := pos h (eq998 r) rfl
  let h17 := pos h (eq179 r) rfl
  let h18 := pos h (eq181 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq78 r) rfl
  let h29 := pos h (eq80 r) rfl
  let h30 := pos h (eq82 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1014 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq196 r) rfl
  let h41 := pos h (eq198 r) rfl
  let h42 := pos h (eq200 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 0 6 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_7_up r 0 h4 h5 h6 h7)
    (cut0_2_7_6p r h8 h9 h10 h11)
    (cut0_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut6_0_z_7p r 0 h17 h18 h19)
    (cut6_2_z_up r 0 6 h20 h21 h22 h23)
    (cut6_7_z_up r 0 2 h24 h25 h26)
    (cut2_0_6_7p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut2_7_6_up r 2 h36 h37 h38 h39)
    (cut7_0_z_up r 2 7 h40 h41 h42)
    (cut7_6_z_up r 2 0 h43 h44 h45)
    (cut7_2_z_up r 2 6 h46 h47 h48)

theorem seed14172 (r : Model) : Yes (asgn r) (seeds 14172) :=
  moveClause r 14172 (sparseMask 0x1f008e0096009a00a201600164016c01c002f602f903020308031403a003a203a403a603e206ea06f006f6070207260728072a072c072e079e090009040908090c09120926092a092c092e095c095e09600aaf0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq386 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq76 r) rfl
  let h29 := pos h (eq78 r) rfl
  let h30 := pos h (eq82 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1172 r) rfl
  let h37 := pos h (eq1174 r) rfl
  let h38 := pos h (eq1175 r) rfl
  let h39 := pos h (eq1176 r) rfl
  let h40 := pos h (eq225 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq498 r) rfl
  fourTest r.q 0 6 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_2_9_6p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut6_0_z_9p r 0 h17 h18 h19)
    (cut6_2_z_up r 0 6 h20 h21 h22 h23)
    (cut6_9_z_up r 0 2 h24 h25 h26)
    (cut2_0_6_9p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut2_9_6_up r 2 h36 h37 h38 h39)
    (cut9_0_z_up r 2 9 h40)
    (cut9_6_z_up r 2 0 h41)
    (cut9_2_z_up r 2 6 h42)

theorem seed14173 (r : Model) : Yes (asgn r) (seeds 14173) :=
  moveClause r 14173 (sparseMask 0x25008e0096009a009e01600164016802f602f903020308030e03a003a203a403a606ea06f006f606fc07260728072a072c072e09740978097c0980098409940998099a099c09c209c409c60ab30bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq386 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq392 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq76 r) rfl
  let h29 := pos h (eq78 r) rfl
  let h30 := pos h (eq80 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1227 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 0 6 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_2_10_6p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut6_0_z_10p r 0 h17 h18 h19)
    (cut6_2_z_up r 0 6 h20 h21 h22 h23)
    (cut6_10_z_up r 0 2 h24 h25 h26)
    (cut2_0_6_10p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut2_10_6_up r 2 h36 h37 h38 h39)
    (cut10_0_z_up r 2 10)
    (cut10_6_z_up r 2 0)
    (cut10_2_z_up r 2 6)

theorem seed14174 (r : Model) : Yes (asgn r) (seeds 14174) :=
  moveClause r 14174 (sparseMask 0x1900c800d000d800dc01600168016c01a601aa040404070410041c042204a804aa04ac04ae04d604d806ea06f006fc0702073c073e074007420744078e07900868086c08700876087c08aa08ae08b008b208de08e008e20b0b0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq895 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq527 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq181 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq105 r) rfl
  let h29 := pos h (eq109 r) rfl
  let h30 := pos h (eq111 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1110 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 0 6 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_8_up r 0 h4 h5 h6 h7)
    (cut0_3_8_6p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut6_0_z_8p r 0 h17 h18 h19)
    (cut6_3_z_up r 0 6 h20 h21 h22 h23)
    (cut6_8_z_up r 0 3 h24 h25 h26)
    (cut3_0_6_8p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut3_8_6_up r 3 h36 h37 h38 h39)
    (cut8_0_z_up r 3 8 h40 h41)
    (cut8_6_z_up r 3 0 h42 h43)
    (cut8_3_z_up r 3 6 h44 h45)

theorem seed14175 (r : Model) : Yes (asgn r) (seeds 14175) :=
  moveClause r 14175 (sparseMask 0x1f00c800d000d400dc01600164016c01c00404040704100416042204a804aa04ac04ae04ea06ea06f006f60702073c073e074007420744079e090009040908090c091209340938093a093c095c095e09600b110bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq105 r) rfl
  let h29 := pos h (eq107 r) rfl
  let h30 := pos h (eq111 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1179 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq225 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 0 6 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_3_9_6p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut6_0_z_9p r 0 h17 h18 h19)
    (cut6_3_z_up r 0 6 h20 h21 h22 h23)
    (cut6_9_z_up r 0 3 h24 h25 h26)
    (cut3_0_6_9p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut3_9_6_up r 3 h36 h37 h38 h39)
    (cut9_0_z_up r 3 9 h40)
    (cut9_6_z_up r 3 0 h41)
    (cut9_3_z_up r 3 6 h42)

theorem seed14176 (r : Model) : Yes (asgn r) (seeds 14176) :=
  moveClause r 14176 (sparseMask 0x2500c800d000d400d80160016401680404040704100416041c04a804aa04ac04ae06ea06f006f606fc073c073e07400742074409740978097c0980098409a009a409a609a809c209c409c60b150bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq521 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq527 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq105 r) rfl
  let h29 := pos h (eq107 r) rfl
  let h30 := pos h (eq109 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1233 r) rfl
  let h37 := pos h (eq1235 r) rfl
  let h38 := pos h (eq1236 r) rfl
  let h39 := pos h (eq1237 r) rfl
  fourTest r.q 0 6 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_3_10_6p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut6_0_z_10p r 0 h17 h18 h19)
    (cut6_3_z_up r 0 6 h20 h21 h22 h23)
    (cut6_10_z_up r 0 3 h24 h25 h26)
    (cut3_0_6_10p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut3_10_6_up r 3 h36 h37 h38 h39)
    (cut10_0_z_up r 3 10)
    (cut10_6_z_up r 3 0)
    (cut10_3_z_up r 3 6)

theorem seed14177 (r : Model) : Yes (asgn r) (seeds 14177) :=
  moveClause r 14177 (sparseMask 0x190102010a0112011601600168016c01a601aa050c050f05180524052a05aa05ac05ae05b005d805da06ea06f006fc07020752075407560758075a078e07900868086c08700876087c08bc08c008c208c408de08e008e20b6b0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq895 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq659 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq181 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq134 r) rfl
  let h29 := pos h (eq138 r) rfl
  let h30 := pos h (eq140 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1119 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 0 6 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_8_up r 0 h4 h5 h6 h7)
    (cut0_4_8_6p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut6_0_z_8p r 0 h17 h18 h19)
    (cut6_4_z_up r 0 6 h20 h21 h22 h23)
    (cut6_8_z_up r 0 4 h24 h25 h26)
    (cut4_0_6_8p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut4_8_6_up r 4 h36 h37 h38 h39)
    (cut8_0_z_up r 4 8 h40 h41)
    (cut8_6_z_up r 4 0 h42 h43)
    (cut8_4_z_up r 4 6 h44 h45)

theorem seed14178 (r : Model) : Yes (asgn r) (seeds 14178) :=
  moveClause r 14178 (sparseMask 0x1f0102010a010e011601600164016c01c0050c050f0518051e052a05aa05ac05ae05b005ec06ea06f006f607020752075407560758075a079e090009040908090c0912094209460948094a095c095e09600b710bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq134 r) rfl
  let h29 := pos h (eq136 r) rfl
  let h30 := pos h (eq140 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1186 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq225 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 0 6 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_4_9_6p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut6_0_z_9p r 0 h17 h18 h19)
    (cut6_4_z_up r 0 6 h20 h21 h22 h23)
    (cut6_9_z_up r 0 4 h24 h25 h26)
    (cut4_0_6_9p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut4_9_6_up r 4 h36 h37 h38 h39)
    (cut9_0_z_up r 4 9 h40)
    (cut9_6_z_up r 4 0 h41)
    (cut9_4_z_up r 4 6 h42)

theorem seed14179 (r : Model) : Yes (asgn r) (seeds 14179) :=
  moveClause r 14179 (sparseMask 0x250102010a010e0112016001640168050c050f0518051e052405aa05ac05ae05b006ea06f006f606fc0752075407560758075a09740978097c0980098409ac09b009b209b409c209c409c60b750bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq653 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq659 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq134 r) rfl
  let h29 := pos h (eq136 r) rfl
  let h30 := pos h (eq138 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1239 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 0 6 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_4_10_6p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut6_0_z_10p r 0 h17 h18 h19)
    (cut6_4_z_up r 0 6 h20 h21 h22 h23)
    (cut6_10_z_up r 0 4 h24 h25 h26)
    (cut4_0_6_10p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 0 h31 h32 h33 h34 h35)
    (cut4_10_6_up r 4 h36 h37 h38 h39)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut10_4_z_up r 4 6)

theorem seed14180 (r : Model) : Yes (asgn r) (seeds 14180) :=
  moveClause r 14180 (sparseMask 0x1f0138013c014401600164016c01c00609061206180624069406960698069a06d006ea06f006f607020768076a076c076e079e08fd09040908090c0912095209540956095c095e09600bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq778 r) rfl
  let h9 := pos h (eq781 r) rfl
  let h10 := pos h (eq787 r) rfl
  let h11 := pos h (eq1155 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq183 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1199 r) rfl
  let h23 := pos h (eq1200 r) rfl
  let h24 := pos h (eq1201 r) rfl
  let h25 := pos h (eq157 r) rfl
  let h26 := pos h (eq159 r) rfl
  let h27 := pos h (eq163 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq976 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 0 6 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_5_9_6p r h8 h9 h10)
    (cut0_9_z_5p r 9 h11 h12 h13 h14)
    (cut6_0_z_9p r 0 h15 h16 h17)
    (cut6_5_z_up r 0 6 h18 h19 h20 h21)
    (cut6_9_z_up r 0 5 h22 h23 h24)
    (cut5_0_6_9p r h25 h26 h27)
    (cut5_6_z_up r 6 0 h28 h29 h30 h31)
    (cut5_9_6_up r 5 h32 h33 h34)
    (cut9_0_z_up r 5 9 h35)
    (cut9_6_z_up r 5 0 h36)
    (cut9_5_z_up r 5 6 h37)

theorem seed14181 (r : Model) : Yes (asgn r) (seeds 14181) :=
  moveClause r 14181 (sparseMask 0x250138013c0140016001640168060906120618061e069406960698069a06ea06f006f606fc0768076a076c076e09710978097c0980098409ba09bc09be09c209c409c60bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq778 r) rfl
  let h9 := pos h (eq781 r) rfl
  let h10 := pos h (eq784 r) rfl
  let h11 := pos h (eq1213 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq181 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1250 r) rfl
  let h23 := pos h (eq1251 r) rfl
  let h24 := pos h (eq1252 r) rfl
  let h25 := pos h (eq157 r) rfl
  let h26 := pos h (eq159 r) rfl
  let h27 := pos h (eq161 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 0 6 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_5_10_6p r h8 h9 h10)
    (cut0_10_z_5p r 10 h11 h12 h13 h14)
    (cut6_0_z_10p r 0 h15 h16 h17)
    (cut6_5_z_up r 0 6 h18 h19 h20 h21)
    (cut6_10_z_up r 0 5 h22 h23 h24)
    (cut5_0_6_10p r h25 h26 h27)
    (cut5_6_z_up r 6 0 h28 h29 h30 h31)
    (cut5_10_6_up r 5 h32 h33 h34)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)

theorem seed14182 (r : Model) : Yes (asgn r) (seeds 14182) :=
  moveClause r 14182 (sparseMask 0x1901600168016c018a018e01a601aa06ea06f006fc0702077c077e0780078e079007b407b507c407ca0838083a083c0848084a0868086c086d0876087c08e008e208ec08ee0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq895 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq995 r) rfl
  let h10 := pos h (eq998 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1079 r) rfl
  let h13 := pos h (eq1084 r) rfl
  let h14 := pos h (eq1087 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq181 r) rfl
  let h17 := pos h (eq183 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq198 r) rfl
  let h24 := pos h (eq200 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1144 r) rfl
  let h30 := pos h (eq212 r) rfl
  let h31 := pos h (eq214 r) rfl
  let h32 := pos h (eq968 r) rfl
  let h33 := pos h (eq969 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  fourTest r.q 0 6 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_8_up r 0 h4 h5 h6 h7)
    (cut0_7_8_6p r h8 h9 h10)
    (cut0_8_z_7p r 8 h11 h12 h13 h14)
    (cut6_0_z_8p r 0 h15 h16 h17)
    (cut6_7_z_up r 0 6 h18 h19 h20)
    (cut6_8_z_7p r 0 h21 h22)
    (cut7_0_z_8p r 6 h23 h24)
    (cut7_6_z_up r 6 0 h25 h26 h27)
    (cut7_8_z_up r 6 7 h28 h29)
    (cut8_0_z_up r 7 8 h30 h31)
    (cut8_6_z_up r 7 0 h32 h33)
    (cut8_7_z_up r 7 6 h34 h35)

theorem seed14183 (r : Model) : Yes (asgn r) (seeds 14183) :=
  moveClause r 14183 (sparseMask 0x1f01600164016c0186018e01c006ea06f006f60702077c077e0780079e07b407b507be07ca0838083a083c0856090009040905090c0912095e0960096609680bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq992 r) rfl
  let h10 := pos h (eq998 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq183 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq196 r) rfl
  let h24 := pos h (eq200 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq976 r) rfl
  let h32 := pos h (eq1068 r) rfl
  fourTest r.q 0 6 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_7_9_6p r h8 h9 h10)
    (cut0_9_z_7p r 9 h11 h12 h13 h14)
    (cut6_0_z_9p r 0 h15 h16 h17)
    (cut6_7_z_up r 0 6 h18 h19 h20)
    (cut6_9_z_7p r 0 h21 h22)
    (cut7_0_z_9p r 6 h23 h24)
    (cut7_6_z_up r 6 0 h25 h26 h27)
    (cut7_9_z_up r 6 7 h28 h29)
    (cut9_0_z_up r 7 9 h30)
    (cut9_6_z_up r 7 0 h31)
    (cut9_7_z_up r 7 6 h32)

theorem seed14184 (r : Model) : Yes (asgn r) (seeds 14184) :=
  moveClause r 14184 (sparseMask 0x250160016401680186018a06ea06f006f606fc077c077e078007b407b507be07c40838083a083c0974097809790980098409c409c609ca09cc0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq992 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq181 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq196 r) rfl
  let h24 := pos h (eq198 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  fourTest r.q 0 6 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_7_10_6p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut6_0_z_10p r 0 h15 h16 h17)
    (cut6_7_z_up r 0 6 h18 h19 h20)
    (cut6_10_z_7p r 0 h21 h22)
    (cut7_0_z_10p r 6 h23 h24)
    (cut7_6_z_up r 6 0 h25 h26 h27)
    (cut7_10_z_up r 6 7 h28 h29)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)

theorem seed14185 (r : Model) : Yes (asgn r) (seeds 14185) :=
  moveClause r 14185 (sparseMask 0x1f01600164016c01aa01c006ea06f006f60702078e0790079e086808690870087c08de08e008e208f609000904090809090912095c0960096e0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq898 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1157 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq183 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq214 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1208 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq1148 r) rfl
  fourTest r.q 0 6 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_9_up r 0 h4 h5 h6 h7)
    (cut0_8_9_6p r h8 h9 h10)
    (cut0_9_z_8p r 9 h11 h12 h13 h14)
    (cut6_0_z_9p r 0 h15 h16 h17)
    (cut6_8_z_up r 0 6 h18 h19 h20)
    (cut6_9_z_8p r 0 h21 h22)
    (cut8_0_z_9p r 6 h23)
    (cut8_6_z_up r 6 0 h24 h25)
    (cut8_9_z_up r 6 8 h26)
    (cut9_0_z_up r 8 9 h27)
    (cut9_6_z_up r 8 0 h28)
    (cut9_8_z_up r 8 6 h29)

theorem seed14186 (r : Model) : Yes (asgn r) (seeds 14186) :=
  moveClause r 14186 (sparseMask 0x2501600164016801a606ea06f006f606fc078e0790086808690870087608de08e008e209740978097c097d098409c209c609d00bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq181 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq212 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1257 r) rfl
  fourTest r.q 0 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_8_10_6p r h8 h9 h10)
    (cut0_10_z_8p r 10 h11 h12 h13 h14)
    (cut6_0_z_10p r 0 h15 h16 h17)
    (cut6_8_z_up r 0 6 h18 h19 h20)
    (cut6_10_z_8p r 0 h21 h22)
    (cut8_0_z_10p r 6 h23)
    (cut8_6_z_up r 6 0 h24 h25)
    (cut8_10_z_up r 6 8 h26)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)

theorem seed14187 (r : Model) : Yes (asgn r) (seeds 14187) :=
  moveClause r 14187 (sparseMask 0x2501600164016806ea06f006f606fc079e090009010908090c095c095e096009740978097c0980098109c209c40bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq886 r) rfl
  let h5 := pos h (eq889 r) rfl
  let h6 := pos h (eq892 r) rfl
  let h7 := pos h (eq895 r) rfl
  let h8 := pos h (eq1153 r) rfl
  let h9 := pos h (eq1157 r) rfl
  let h10 := pos h (eq1159 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq177 r) rfl
  let h16 := pos h (eq179 r) rfl
  let h17 := pos h (eq181 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq976 r) rfl
  fourTest r.q 0 6 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_6_10_up r 0 h4 h5 h6 h7)
    (cut0_9_10_6p r h8 h9 h10)
    (cut0_10_z_9p r 10 h11 h12 h13 h14)
    (cut6_0_z_10p r 0 h15 h16 h17)
    (cut6_9_z_up r 0 6 h18 h19 h20)
    (cut6_10_z_9p r 0 h21 h22)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h23)
    (cut9_10_z_up r 6 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)

theorem seed14188 (r : Model) : Yes (asgn r) (seeds 14188) :=
  moveClause r 14188 (sparseMask 0x1900360040005e0068018a018e01a601aa01e201e801eb01fa020002aa02ac02ae02c002c207b407b807c407ca07d607d807da07dc07de0848084a0868086c08700876087c08860888088c088e08ec08ee0a410c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq995 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq254 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq48 r) rfl
  let h27 := pos h (eq53 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1092 r) rfl
  let h34 := pos h (eq1093 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 0 7 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_8_up r 0 h4 h5 h6 h7)
    (cut0_1_8_7p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut7_0_z_8p r 0 h17 h18)
    (cut7_1_z_up r 0 7 h19 h20 h21)
    (cut7_8_z_up r 0 1 h22 h23)
    (cut1_0_7_8p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut1_8_7_up r 1 h33 h34 h35 h36)
    (cut8_0_z_up r 1 8 h37 h38)
    (cut8_7_z_up r 1 0 h39 h40)
    (cut8_1_z_up r 1 7 h41 h42)

theorem seed14189 (r : Model) : Yes (asgn r) (seeds 14189) :=
  moveClause r 14189 (sparseMask 0x1f00360040005400680186018e01c001e201e801eb01f4020002aa02ac02ae02d407b407b807be07ca07d607d807da07dc07de0856090009040908090c09120918091a091e0920096609680a490c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq43 r) rfl
  let h27 := pos h (eq53 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1165 r) rfl
  let h34 := pos h (eq1166 r) rfl
  let h35 := pos h (eq1168 r) rfl
  let h36 := pos h (eq1169 r) rfl
  let h37 := pos h (eq225 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq363 r) rfl
  fourTest r.q 0 7 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_1_9_7p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut7_0_z_9p r 0 h17 h18)
    (cut7_1_z_up r 0 7 h19 h20 h21)
    (cut7_9_z_up r 0 1 h22 h23)
    (cut1_0_7_9p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut1_9_7_up r 1 h33 h34 h35 h36)
    (cut9_0_z_up r 1 9 h37)
    (cut9_7_z_up r 1 0 h38)
    (cut9_1_z_up r 1 7 h39)

theorem seed14190 (r : Model) : Yes (asgn r) (seeds 14190) :=
  moveClause r 14190 (sparseMask 0x25003600400054005e0186018a01e201e801eb01f401fa02aa02ac02ae07b407b807be07c407d607d807da07dc07de09740978097c098009840988098a098e099009ca09cc0a4d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq251 r) rfl
  let h11 := pos h (eq254 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq198 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq43 r) rfl
  let h27 := pos h (eq48 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1221 r) rfl
  let h34 := pos h (eq1222 r) rfl
  let h35 := pos h (eq1224 r) rfl
  let h36 := pos h (eq1225 r) rfl
  fourTest r.q 0 7 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_1_10_7p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut7_0_z_10p r 0 h17 h18)
    (cut7_1_z_up r 0 7 h19 h20 h21)
    (cut7_10_z_up r 0 1 h22 h23)
    (cut1_0_7_10p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut1_10_7_up r 1 h33 h34 h35 h36)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_1_z_up r 1 7)

theorem seed14191 (r : Model) : Yes (asgn r) (seeds 14191) :=
  moveClause r 14191 (sparseMask 0x19008e0092009e00a2018a018e01a601aa02f602fc02ff030e031403b803ba03bc03ce03d007b407b807c407ca07ea07ec07ee07f007f20848084a0868086c08700876087c0898089a089e08a008ec08ee0aa90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq995 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq392 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq80 r) rfl
  let h27 := pos h (eq82 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1101 r) rfl
  let h34 := pos h (eq1102 r) rfl
  let h35 := pos h (eq1104 r) rfl
  let h36 := pos h (eq1105 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  fourTest r.q 0 7 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_8_up r 0 h4 h5 h6 h7)
    (cut0_2_8_7p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut7_0_z_8p r 0 h17 h18)
    (cut7_2_z_up r 0 7 h19 h20 h21)
    (cut7_8_z_up r 0 2 h22 h23)
    (cut2_0_7_8p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut2_8_7_up r 2 h33 h34 h35 h36)
    (cut8_0_z_up r 2 8 h37 h38)
    (cut8_7_z_up r 2 0 h39 h40)
    (cut8_2_z_up r 2 7 h41 h42)

theorem seed14192 (r : Model) : Yes (asgn r) (seeds 14192) :=
  moveClause r 14192 (sparseMask 0x1f008e0092009a00a20186018e01c002f602fc02ff0308031403b803ba03bc03e207b407b807be07ca07ea07ec07ee07f007f20856090009040908090c091209260928092c092e096609680aaf0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq78 r) rfl
  let h27 := pos h (eq82 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1172 r) rfl
  let h34 := pos h (eq1173 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq225 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 0 7 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_2_9_7p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut7_0_z_9p r 0 h17 h18)
    (cut7_2_z_up r 0 7 h19 h20 h21)
    (cut7_9_z_up r 0 2 h22 h23)
    (cut2_0_7_9p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut2_9_7_up r 2 h33 h34 h35 h36)
    (cut9_0_z_up r 2 9 h37)
    (cut9_7_z_up r 2 0 h38)
    (cut9_2_z_up r 2 7 h39)

theorem seed14193 (r : Model) : Yes (asgn r) (seeds 14193) :=
  moveClause r 14193 (sparseMask 0x25008e0092009a009e0186018a02f602fc02ff0308030e03b803ba03bc07b407b807be07c407ea07ec07ee07f007f209740978097c0980098409940996099a099c09ca09cc0ab30c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq389 r) rfl
  let h11 := pos h (eq392 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq198 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq78 r) rfl
  let h27 := pos h (eq80 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1227 r) rfl
  let h34 := pos h (eq1228 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 0 7 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_2_10_7p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut7_0_z_10p r 0 h17 h18)
    (cut7_2_z_up r 0 7 h19 h20 h21)
    (cut7_10_z_up r 0 2 h22 h23)
    (cut2_0_7_10p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut2_10_7_up r 2 h33 h34 h35 h36)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_2_z_up r 2 7)

theorem seed14194 (r : Model) : Yes (asgn r) (seeds 14194) :=
  moveClause r 14194 (sparseMask 0x1900c800cc00d800dc018a018e01a601aa0404040a040d041c042204c004c204c404d604d807b407b807c407ca07fe08000802080408060848084a0868086c08700876087c08aa08ac08b008b208ec08ee0b0b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq995 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq527 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq109 r) rfl
  let h27 := pos h (eq111 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1110 r) rfl
  let h34 := pos h (eq1111 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 0 7 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_8_up r 0 h4 h5 h6 h7)
    (cut0_3_8_7p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut7_0_z_8p r 0 h17 h18)
    (cut7_3_z_up r 0 7 h19 h20 h21)
    (cut7_8_z_up r 0 3 h22 h23)
    (cut3_0_7_8p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut3_8_7_up r 3 h33 h34 h35 h36)
    (cut8_0_z_up r 3 8 h37 h38)
    (cut8_7_z_up r 3 0 h39 h40)
    (cut8_3_z_up r 3 7 h41 h42)

theorem seed14195 (r : Model) : Yes (asgn r) (seeds 14195) :=
  moveClause r 14195 (sparseMask 0x1f00c800cc00d400dc0186018e01c00404040a040d0416042204c004c204c404ea07b407b807be07ca07fe08000802080408060856090009040908090c091209340936093a093c096609680b110c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq107 r) rfl
  let h27 := pos h (eq111 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1179 r) rfl
  let h34 := pos h (eq1180 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq225 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 0 7 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_3_9_7p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut7_0_z_9p r 0 h17 h18)
    (cut7_3_z_up r 0 7 h19 h20 h21)
    (cut7_9_z_up r 0 3 h22 h23)
    (cut3_0_7_9p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut3_9_7_up r 3 h33 h34 h35 h36)
    (cut9_0_z_up r 3 9 h37)
    (cut9_7_z_up r 3 0 h38)
    (cut9_3_z_up r 3 7 h39)

theorem seed14196 (r : Model) : Yes (asgn r) (seeds 14196) :=
  moveClause r 14196 (sparseMask 0x2500c800cc00d400d80186018a0404040a040d0416041c04c004c204c407b407b807be07c407fe080008020804080609740978097c0980098409a009a209a609a809ca09cc0b150c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq524 r) rfl
  let h11 := pos h (eq527 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq198 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq107 r) rfl
  let h27 := pos h (eq109 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1233 r) rfl
  let h34 := pos h (eq1234 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 0 7 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_3_10_7p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut7_0_z_10p r 0 h17 h18)
    (cut7_3_z_up r 0 7 h19 h20 h21)
    (cut7_10_z_up r 0 3 h22 h23)
    (cut3_0_7_10p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut3_10_7_up r 3 h33 h34 h35 h36)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_3_z_up r 3 7)

theorem seed14197 (r : Model) : Yes (asgn r) (seeds 14197) :=
  moveClause r 14197 (sparseMask 0x190102010601120116018a018e01a601aa050c051205150524052a05c205c405c605d805da07b407b807c407ca0812081408160818081a0848084a0868086c08700876087c08bc08be08c208c408ec08ee0b6b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq995 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq659 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1081 r) rfl
  let h15 := pos h (eq1084 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq138 r) rfl
  let h27 := pos h (eq140 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1119 r) rfl
  let h34 := pos h (eq1120 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 0 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_8_up r 0 h4 h5 h6 h7)
    (cut0_4_8_7p r h8 h9 h10 h11)
    (cut0_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut7_0_z_8p r 0 h17 h18)
    (cut7_4_z_up r 0 7 h19 h20 h21)
    (cut7_8_z_up r 0 4 h22 h23)
    (cut4_0_7_8p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut4_8_7_up r 4 h33 h34 h35 h36)
    (cut8_0_z_up r 4 8 h37 h38)
    (cut8_7_z_up r 4 0 h39 h40)
    (cut8_4_z_up r 4 7 h41 h42)

theorem seed14198 (r : Model) : Yes (asgn r) (seeds 14198) :=
  moveClause r 14198 (sparseMask 0x1f01020106010e01160186018e01c0050c05120515051e052a05c205c405c605ec07b407b807be07ca0812081408160818081a0856090009040908090c0912094209440948094a096609680b710c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq136 r) rfl
  let h27 := pos h (eq140 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1186 r) rfl
  let h34 := pos h (eq1187 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq225 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 0 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_4_9_7p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut7_0_z_9p r 0 h17 h18)
    (cut7_4_z_up r 0 7 h19 h20 h21)
    (cut7_9_z_up r 0 4 h22 h23)
    (cut4_0_7_9p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut4_9_7_up r 4 h33 h34 h35 h36)
    (cut9_0_z_up r 4 9 h37)
    (cut9_7_z_up r 4 0 h38)
    (cut9_4_z_up r 4 7 h39)

theorem seed14199 (r : Model) : Yes (asgn r) (seeds 14199) :=
  moveClause r 14199 (sparseMask 0x2501020106010e01120186018a050c05120515051e052405c205c405c607b407b807be07c40812081408160818081a09740978097c0980098409ac09ae09b209b409ca09cc0b750c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq656 r) rfl
  let h11 := pos h (eq659 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq198 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq136 r) rfl
  let h27 := pos h (eq138 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1239 r) rfl
  let h34 := pos h (eq1240 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 0 7 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_4_10_7p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut7_0_z_10p r 0 h17 h18)
    (cut7_4_z_up r 0 7 h19 h20 h21)
    (cut7_10_z_up r 0 4 h22 h23)
    (cut4_0_7_10p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 0 h28 h29 h30 h31 h32)
    (cut4_10_7_up r 4 h33 h34 h35 h36)
    (cut10_0_z_up r 4 10)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)

theorem seed14200 (r : Model) : Yes (asgn r) (seeds 14200) :=
  moveClause r 14200 (sparseMask 0x1f0134013c01440186018e01c0060c060f0618062406aa06ac06ae06d007b407b807be07ca08260828082a082c085608fd09040908090c0912095009540956096609680c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq781 r) rfl
  let h10 := pos h (eq787 r) rfl
  let h11 := pos h (eq1155 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq200 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq155 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq163 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 0 7 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_5_9_7p r h8 h9 h10)
    (cut0_9_z_5p r 9 h11 h12 h13 h14)
    (cut7_0_z_9p r 0 h15 h16)
    (cut7_5_z_up r 0 7 h17 h18 h19)
    (cut7_9_z_up r 0 5 h20 h21)
    (cut5_0_7_9p r h22 h23 h24)
    (cut5_7_z_up r 7 0 h25 h26 h27 h28)
    (cut5_9_7_up r 5 h29 h30 h31)
    (cut9_0_z_up r 5 9 h32)
    (cut9_7_z_up r 5 0 h33)
    (cut9_5_z_up r 5 7 h34)

theorem seed14201 (r : Model) : Yes (asgn r) (seeds 14201) :=
  moveClause r 14201 (sparseMask 0x250134013c01400186018a060c060f0618061e06aa06ac06ae07b407b807be07c408260828082a082c09710978097c0980098409b809bc09be09ca09cc0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq781 r) rfl
  let h10 := pos h (eq784 r) rfl
  let h11 := pos h (eq1213 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq198 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq155 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 0 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_5_10_7p r h8 h9 h10)
    (cut0_10_z_5p r 10 h11 h12 h13 h14)
    (cut7_0_z_10p r 0 h15 h16)
    (cut7_5_z_up r 0 7 h17 h18 h19)
    (cut7_10_z_up r 0 5 h20 h21)
    (cut5_0_7_10p r h22 h23 h24)
    (cut5_7_z_up r 7 0 h25 h26 h27 h28)
    (cut5_10_7_up r 5 h29 h30 h31)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_5_z_up r 5 7)

theorem seed14202 (r : Model) : Yes (asgn r) (seeds 14202) :=
  moveClause r 14202 (sparseMask 0x190168016c018a018e01a601aa06ea06ed06fc0702077c077e0780078e079007b407b807c407ca0838083a083c0848084a0868086908700876087c08e008e208ec08ee0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq995 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq895 r) rfl
  let h10 := pos h (eq898 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1081 r) rfl
  let h13 := pos h (eq1084 r) rfl
  let h14 := pos h (eq1087 r) rfl
  let h15 := pos h (eq198 r) rfl
  let h16 := pos h (eq200 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq214 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 0 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_8_up r 0 h4 h5 h6 h7)
    (cut0_6_8_7p r h8 h9 h10)
    (cut0_8_z_6p r 8 h11 h12 h13 h14)
    (cut7_0_z_8p r 0 h15 h16)
    (cut7_6_z_up r 0 7 h17 h18 h19)
    (cut7_8_z_up r 0 6 h20 h21)
    (cut6_0_7_8p r h22 h23)
    (cut6_7_z_up r 7 0 h24 h25 h26)
    (cut6_8_7_up r 6 h27 h28)
    (cut8_0_z_up r 6 8 h29 h30)
    (cut8_7_z_up r 6 0 h31 h32)
    (cut8_6_z_up r 6 7 h33 h34)

theorem seed14203 (r : Model) : Yes (asgn r) (seeds 14203) :=
  moveClause r 14203 (sparseMask 0x1f0164016c0186018e01c006ea06ed06f60702077c077e0780079e07b407b807be07ca0838083a083c0856090009010908090c0912095e0960096609680c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq892 r) rfl
  let h10 := pos h (eq898 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq200 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq179 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 0 7 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_6_9_7p r h8 h9 h10)
    (cut0_9_z_6p r 9 h11 h12 h13 h14)
    (cut7_0_z_9p r 0 h15 h16)
    (cut7_6_z_up r 0 7 h17 h18 h19)
    (cut7_9_z_up r 0 6 h20 h21)
    (cut6_0_7_9p r h22 h23)
    (cut6_7_z_up r 7 0 h24 h25 h26)
    (cut6_9_7_up r 6 h27 h28)
    (cut9_0_z_up r 6 9 h29)
    (cut9_7_z_up r 6 0 h30)
    (cut9_6_z_up r 6 7 h31)

theorem seed14204 (r : Model) : Yes (asgn r) (seeds 14204) :=
  moveClause r 14204 (sparseMask 0x25016401680186018a06ea06ed06f606fc077c077e078007b407b807be07c40838083a083c09740975097c0980098409c409c609ca09cc0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq892 r) rfl
  let h10 := pos h (eq895 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq198 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq179 r) rfl
  let h23 := pos h (eq181 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 0 7 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_6_10_7p r h8 h9 h10)
    (cut0_10_z_6p r 10 h11 h12 h13 h14)
    (cut7_0_z_10p r 0 h15 h16)
    (cut7_6_z_up r 0 7 h17 h18 h19)
    (cut7_10_z_up r 0 6 h20 h21)
    (cut6_0_7_10p r h22 h23)
    (cut6_7_z_up r 7 0 h24 h25 h26)
    (cut6_10_7_up r 6 h27 h28)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_6_z_up r 6 7)

theorem seed14205 (r : Model) : Yes (asgn r) (seeds 14205) :=
  moveClause r 14205 (sparseMask 0x1f0186018e01aa01c007b407b807be07ca0848084a08560868086c086d087c08ec08ee08f6090009040908090909120968096e0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq998 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1079 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1157 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq200 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1208 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq1148 r) rfl
  fourTest r.q 0 7 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_9_up r 0 h4 h5 h6 h7)
    (cut0_8_9_7p r h8 h9 h10)
    (cut0_9_z_8p r 9 h11 h12 h13 h14)
    (cut7_0_z_9p r 0 h15 h16)
    (cut7_8_z_up r 0 7 h17 h18)
    (cut7_9_z_8p r 0 h19)
    (cut8_0_z_9p r 7 h20)
    (cut8_7_z_up r 7 0 h21 h22)
    (cut8_9_z_up r 7 8 h23)
    (cut9_0_z_up r 8 9 h24)
    (cut9_7_z_up r 8 0 h25)
    (cut9_8_z_up r 8 7 h26)

theorem seed14206 (r : Model) : Yes (asgn r) (seeds 14206) :=
  moveClause r 14206 (sparseMask 0x250186018a01a607b407b807be07c40848084a0868086c086d087608ec08ee09740978097c097d098409cc09d00c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1079 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq198 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq212 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1257 r) rfl
  fourTest r.q 0 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_8_10_7p r h8 h9 h10)
    (cut0_10_z_8p r 10 h11 h12 h13 h14)
    (cut7_0_z_10p r 0 h15 h16)
    (cut7_8_z_up r 0 7 h17 h18)
    (cut7_10_z_8p r 0 h19)
    (cut8_0_z_10p r 7 h20)
    (cut8_7_z_up r 7 0 h21 h22)
    (cut8_10_z_up r 7 8 h23)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)

theorem seed14207 (r : Model) : Yes (asgn r) (seeds 14207) :=
  moveClause r 14207 (sparseMask 0x250186018a07b407b807be07c40856090009040905090c0966096809740978097c0980098109ca0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq987 r) rfl
  let h5 := pos h (eq989 r) rfl
  let h6 := pos h (eq992 r) rfl
  let h7 := pos h (eq995 r) rfl
  let h8 := pos h (eq1153 r) rfl
  let h9 := pos h (eq1155 r) rfl
  let h10 := pos h (eq1159 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq198 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  let h20 := pos h (eq1068 r) rfl
  fourTest r.q 0 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_7_10_up r 0 h4 h5 h6 h7)
    (cut0_9_10_7p r h8 h9 h10)
    (cut0_10_z_9p r 10 h11 h12 h13 h14)
    (cut7_0_z_10p r 0 h15 h16)
    (cut7_9_z_up r 0 7 h17 h18)
    (cut7_10_z_9p r 0 h19)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h20)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)

theorem seed14208 (r : Model) : Yes (asgn r) (seeds 14208) :=
  moveClause r 14208 (sparseMask 0x1f00360040004a006801aa01c001e201e801ee01f1020002c002c202d40868086c0870087c08860888088a088c088e08f6090009040908090c09120918091a091c0920096e0a490c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq248 r) rfl
  let h11 := pos h (eq257 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq28 r) rfl
  let h22 := pos h (eq33 r) rfl
  let h23 := pos h (eq38 r) rfl
  let h24 := pos h (eq53 r) rfl
  let h25 := pos h (eq1092 r) rfl
  let h26 := pos h (eq1093 r) rfl
  let h27 := pos h (eq1094 r) rfl
  let h28 := pos h (eq1095 r) rfl
  let h29 := pos h (eq1096 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq225 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 0 8 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_1_9_8p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut8_0_z_9p r 0 h17)
    (cut8_1_z_up r 0 8 h18 h19)
    (cut8_9_z_up r 0 1 h20)
    (cut1_0_8_9p r h21 h22 h23 h24)
    (cut1_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut1_9_8_up r 1 h30 h31 h32 h33)
    (cut9_0_z_up r 1 9 h34)
    (cut9_8_z_up r 1 0 h35)
    (cut9_1_z_up r 1 8 h36)

theorem seed14209 (r : Model) : Yes (asgn r) (seeds 14209) :=
  moveClause r 14209 (sparseMask 0x2500360040004a005e01a601e201e801ee01f101fa02c002c20868086c0870087608860888088a088c088e09740978097c098009840988098a098c099009d00a4d0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq248 r) rfl
  let h11 := pos h (eq254 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq28 r) rfl
  let h22 := pos h (eq33 r) rfl
  let h23 := pos h (eq38 r) rfl
  let h24 := pos h (eq48 r) rfl
  let h25 := pos h (eq1092 r) rfl
  let h26 := pos h (eq1093 r) rfl
  let h27 := pos h (eq1094 r) rfl
  let h28 := pos h (eq1095 r) rfl
  let h29 := pos h (eq1096 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 0 8 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_1_10_8p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut8_0_z_10p r 0 h17)
    (cut8_1_z_up r 0 8 h18 h19)
    (cut8_10_z_up r 0 1 h20)
    (cut1_0_8_10p r h21 h22 h23 h24)
    (cut1_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut1_10_8_up r 1 h30 h31 h32 h33)
    (cut10_0_z_up r 1 10)
    (cut10_8_z_up r 1 0)
    (cut10_1_z_up r 1 8)

theorem seed14210 (r : Model) : Yes (asgn r) (seeds 14210) :=
  moveClause r 14210 (sparseMask 0x1f008e0092009600a201aa01c002f602fc03020305031403ce03d003e20868086c0870087c0898089a089c089e08a008f6090009040908090c091209260928092a092e096e0aaf0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq386 r) rfl
  let h11 := pos h (eq395 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq72 r) rfl
  let h22 := pos h (eq74 r) rfl
  let h23 := pos h (eq76 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq225 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 0 8 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_2_9_8p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut8_0_z_9p r 0 h17)
    (cut8_2_z_up r 0 8 h18 h19)
    (cut8_9_z_up r 0 2 h20)
    (cut2_0_8_9p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut2_9_8_up r 2 h30 h31 h32 h33)
    (cut9_0_z_up r 2 9 h34)
    (cut9_8_z_up r 2 0 h35)
    (cut9_2_z_up r 2 8 h36)

theorem seed14211 (r : Model) : Yes (asgn r) (seeds 14211) :=
  moveClause r 14211 (sparseMask 0x25008e00920096009e01a602f602fc03020305030e03ce03d00868086c087008760898089a089c089e08a009740978097c09800984099409960998099c09d00ab30c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq386 r) rfl
  let h11 := pos h (eq392 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq72 r) rfl
  let h22 := pos h (eq74 r) rfl
  let h23 := pos h (eq76 r) rfl
  let h24 := pos h (eq80 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 0 8 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_2_10_8p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut8_0_z_10p r 0 h17)
    (cut8_2_z_up r 0 8 h18 h19)
    (cut8_10_z_up r 0 2 h20)
    (cut2_0_8_10p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut2_10_8_up r 2 h30 h31 h32 h33)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut10_2_z_up r 2 8)

theorem seed14212 (r : Model) : Yes (asgn r) (seeds 14212) :=
  moveClause r 14212 (sparseMask 0x1f00c800cc00d000dc01aa01c00404040a04100413042204d604d804ea0868086c0870087c08aa08ac08ae08b008b208f6090009040908090c0912093409360938093c096e0b110c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq521 r) rfl
  let h11 := pos h (eq530 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq101 r) rfl
  let h22 := pos h (eq103 r) rfl
  let h23 := pos h (eq105 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq225 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 0 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_3_9_8p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut8_0_z_9p r 0 h17)
    (cut8_3_z_up r 0 8 h18 h19)
    (cut8_9_z_up r 0 3 h20)
    (cut3_0_8_9p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut3_9_8_up r 3 h30 h31 h32 h33)
    (cut9_0_z_up r 3 9 h34)
    (cut9_8_z_up r 3 0 h35)
    (cut9_3_z_up r 3 8 h36)

theorem seed14213 (r : Model) : Yes (asgn r) (seeds 14213) :=
  moveClause r 14213 (sparseMask 0x2500c800cc00d000d801a60404040a04100413041c04d604d80868086c0870087608aa08ac08ae08b008b209740978097c0980098409a009a209a409a809d00b150c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq521 r) rfl
  let h11 := pos h (eq527 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq101 r) rfl
  let h22 := pos h (eq103 r) rfl
  let h23 := pos h (eq105 r) rfl
  let h24 := pos h (eq109 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 0 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_3_10_8p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut8_0_z_10p r 0 h17)
    (cut8_3_z_up r 0 8 h18 h19)
    (cut8_10_z_up r 0 3 h20)
    (cut3_0_8_10p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut3_10_8_up r 3 h30 h31 h32 h33)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_3_z_up r 3 8)

theorem seed14214 (r : Model) : Yes (asgn r) (seeds 14214) :=
  moveClause r 14214 (sparseMask 0x1f01020106010a011601aa01c0050c05120518051b052a05d805da05ec0868086c0870087c08bc08be08c008c208c408f6090009040908090c0912094209440946094a096e0b710c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq653 r) rfl
  let h11 := pos h (eq662 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1157 r) rfl
  let h15 := pos h (eq1159 r) rfl
  let h16 := pos h (eq1162 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq130 r) rfl
  let h22 := pos h (eq132 r) rfl
  let h23 := pos h (eq134 r) rfl
  let h24 := pos h (eq140 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq225 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 0 8 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_4_9_8p r h8 h9 h10 h11)
    (cut0_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut8_0_z_9p r 0 h17)
    (cut8_4_z_up r 0 8 h18 h19)
    (cut8_9_z_up r 0 4 h20)
    (cut4_0_8_9p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut4_9_8_up r 4 h30 h31 h32 h33)
    (cut9_0_z_up r 4 9 h34)
    (cut9_8_z_up r 4 0 h35)
    (cut9_4_z_up r 4 8 h36)

theorem seed14215 (r : Model) : Yes (asgn r) (seeds 14215) :=
  moveClause r 14215 (sparseMask 0x2501020106010a011201a6050c05120518051b052405d805da0868086c0870087608bc08be08c008c208c409740978097c0980098409ac09ae09b009b409d00b750c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq653 r) rfl
  let h11 := pos h (eq659 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq130 r) rfl
  let h22 := pos h (eq132 r) rfl
  let h23 := pos h (eq134 r) rfl
  let h24 := pos h (eq138 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 0 8 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_4_10_8p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut8_0_z_10p r 0 h17)
    (cut8_4_z_up r 0 8 h18 h19)
    (cut8_10_z_up r 0 4 h20)
    (cut4_0_8_10p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 0 h25 h26 h27 h28 h29)
    (cut4_10_8_up r 4 h30 h31 h32 h33)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)

theorem seed14216 (r : Model) : Yes (asgn r) (seeds 14216) :=
  moveClause r 14216 (sparseMask 0x1f01340138014401aa01c0060c06120615062406be06c006d00868086c0870087c08ce08d008d208d408f608fd09040908090c0912095009520956096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq778 r) rfl
  let h10 := pos h (eq787 r) rfl
  let h11 := pos h (eq1155 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq155 r) rfl
  let h20 := pos h (eq157 r) rfl
  let h21 := pos h (eq163 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 0 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_5_9_8p r h8 h9 h10)
    (cut0_9_z_5p r 9 h11 h12 h13 h14)
    (cut8_0_z_9p r 0 h15)
    (cut8_5_z_up r 0 8 h16 h17)
    (cut8_9_z_up r 0 5 h18)
    (cut5_0_8_9p r h19 h20 h21)
    (cut5_8_z_up r 8 0 h22 h23 h24 h25)
    (cut5_9_8_up r 5 h26 h27 h28)
    (cut9_0_z_up r 5 9 h29)
    (cut9_8_z_up r 5 0 h30)
    (cut9_5_z_up r 5 8 h31)

theorem seed14217 (r : Model) : Yes (asgn r) (seeds 14217) :=
  moveClause r 14217 (sparseMask 0x2501340138014001a6060c06120615061e06be06c00868086c0870087608ce08d008d208d409710978097c0980098409b809ba09be09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq778 r) rfl
  let h10 := pos h (eq784 r) rfl
  let h11 := pos h (eq1213 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq155 r) rfl
  let h20 := pos h (eq157 r) rfl
  let h21 := pos h (eq161 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 0 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_5_10_8p r h8 h9 h10)
    (cut0_10_z_5p r 10 h11 h12 h13 h14)
    (cut8_0_z_10p r 0 h15)
    (cut8_5_z_up r 0 8 h16 h17)
    (cut8_10_z_up r 0 5 h18)
    (cut5_0_8_10p r h19 h20 h21)
    (cut5_8_z_up r 8 0 h22 h23 h24 h25)
    (cut5_10_8_up r 5 h26 h27 h28)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_5_z_up r 5 8)

theorem seed14218 (r : Model) : Yes (asgn r) (seeds 14218) :=
  moveClause r 14218 (sparseMask 0x1f0160016c01aa01c006ea06f006f30702078e0790079e0868086c0870087c08de08e008e208f6090009010908090c0912095c0960096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq889 r) rfl
  let h10 := pos h (eq898 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq177 r) rfl
  let h20 := pos h (eq183 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 0 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_6_9_8p r h8 h9 h10)
    (cut0_9_z_6p r 9 h11 h12 h13 h14)
    (cut8_0_z_9p r 0 h15)
    (cut8_6_z_up r 0 8 h16 h17)
    (cut8_9_z_up r 0 6 h18)
    (cut6_0_8_9p r h19 h20)
    (cut6_8_z_up r 8 0 h21 h22 h23)
    (cut6_9_8_up r 6 h24 h25)
    (cut9_0_z_up r 6 9 h26)
    (cut9_8_z_up r 6 0 h27)
    (cut9_6_z_up r 6 8 h28)

theorem seed14219 (r : Model) : Yes (asgn r) (seeds 14219) :=
  moveClause r 14219 (sparseMask 0x250160016801a606ea06f006f306fc078e07900868086c0870087608de08e008e209740975097c0980098409c209c609d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq889 r) rfl
  let h10 := pos h (eq895 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq177 r) rfl
  let h20 := pos h (eq181 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 0 8 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_6_10_8p r h8 h9 h10)
    (cut0_10_z_6p r 10 h11 h12 h13 h14)
    (cut8_0_z_10p r 0 h15)
    (cut8_6_z_up r 0 8 h16 h17)
    (cut8_10_z_up r 0 6 h18)
    (cut6_0_8_10p r h19 h20)
    (cut6_8_z_up r 8 0 h21 h22 h23)
    (cut6_10_8_up r 6 h24 h25)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_6_z_up r 6 8)

theorem seed14220 (r : Model) : Yes (asgn r) (seeds 14220) :=
  moveClause r 14220 (sparseMask 0x1f018e01aa01c007b407b807bb07ca0848084a08560868086c0870087c08ec08ee08f6090009040905090c09120968096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1087 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq998 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1155 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq1162 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq200 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 0 8 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_9_up r 0 h4 h5 h6 h7)
    (cut0_7_9_8p r h8 h9 h10)
    (cut0_9_z_7p r 9 h11 h12 h13 h14)
    (cut8_0_z_9p r 0 h15)
    (cut8_7_z_up r 0 8 h16 h17)
    (cut8_9_z_up r 0 7 h18)
    (cut7_0_8_9p r h19)
    (cut7_8_z_up r 8 0 h20 h21)
    (cut7_9_8_up r 7 h22)
    (cut9_0_z_up r 7 9 h23)
    (cut9_8_z_up r 7 0 h24)
    (cut9_7_z_up r 7 8 h25)

theorem seed14221 (r : Model) : Yes (asgn r) (seeds 14221) :=
  moveClause r 14221 (sparseMask 0x25018a01a607b407b807bb07c40848084a0868086c0870087608ec08ee0974097809790980098409cc09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq198 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 0 8 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_7_10_8p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut8_0_z_10p r 0 h15)
    (cut8_7_z_up r 0 8 h16 h17)
    (cut8_10_z_up r 0 7 h18)
    (cut7_0_8_10p r h19)
    (cut7_8_z_up r 8 0 h20 h21)
    (cut7_10_8_up r 7 h22)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)

theorem seed14222 (r : Model) : Yes (asgn r) (seeds 14222) :=
  moveClause r 14222 (sparseMask 0x2501a60868086c0870087608f60900090409080909096e09740978097c098009810c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1077 r) rfl
  let h5 := pos h (eq1079 r) rfl
  let h6 := pos h (eq1081 r) rfl
  let h7 := pos h (eq1084 r) rfl
  let h8 := pos h (eq1153 r) rfl
  let h9 := pos h (eq1155 r) rfl
  let h10 := pos h (eq1157 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1148 r) rfl
  fourTest r.q 0 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_8_10_up r 0 h4 h5 h6 h7)
    (cut0_9_10_8p r h8 h9 h10)
    (cut0_10_z_9p r 10 h11 h12 h13 h14)
    (cut8_0_z_10p r 0 h15)
    (cut8_9_z_up r 0 8 h16)
    (cut8_10_z_9p r 0)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h17)
    (cut9_10_z_up r 8 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_9_z_up r 9 8)

theorem seed14223 (r : Model) : Yes (asgn r) (seeds 14223) :=
  moveClause r 14223 (sparseMask 0x2500360040004a005401e201e801ee01f401f702d4090009040908090c0918091a091c091e092009740978097c098009840988098a098c098e0a4d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq248 r) rfl
  let h11 := pos h (eq251 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq28 r) rfl
  let h19 := pos h (eq33 r) rfl
  let h20 := pos h (eq38 r) rfl
  let h21 := pos h (eq43 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1224 r) rfl
  fourTest r.q 0 9 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_1_10_9p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_10_z_up r 0 1)
    (cut1_0_9_10p r h18 h19 h20 h21)
    (cut1_9_z_up r 9 0 h22 h23 h24 h25 h26)
    (cut1_10_9_up r 1 h27 h28 h29 h30)
    (cut10_0_z_up r 1 10)
    (cut10_9_z_up r 1 0)
    (cut10_1_z_up r 1 9)

theorem seed14224 (r : Model) : Yes (asgn r) (seeds 14224) :=
  moveClause r 14224 (sparseMask 0x25008e00920096009a02f602fc03020308030b03e2090009040908090c09260928092a092c092e09740978097c09800984099409960998099a0ab30c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq386 r) rfl
  let h11 := pos h (eq389 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq72 r) rfl
  let h19 := pos h (eq74 r) rfl
  let h20 := pos h (eq76 r) rfl
  let h21 := pos h (eq78 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1230 r) rfl
  fourTest r.q 0 9 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_2_10_9p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut9_0_z_10p r 0)
    (cut9_2_z_up r 0 9 h17)
    (cut9_10_z_up r 0 2)
    (cut2_0_9_10p r h18 h19 h20 h21)
    (cut2_9_z_up r 9 0 h22 h23 h24 h25 h26)
    (cut2_10_9_up r 2 h27 h28 h29 h30)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_2_z_up r 2 9)

theorem seed14225 (r : Model) : Yes (asgn r) (seeds 14225) :=
  moveClause r 14225 (sparseMask 0x2500c800cc00d000d40404040a04100416041904ea090009040908090c093409360938093a093c09740978097c0980098409a009a209a409a60b150c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq521 r) rfl
  let h11 := pos h (eq524 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq101 r) rfl
  let h19 := pos h (eq103 r) rfl
  let h20 := pos h (eq105 r) rfl
  let h21 := pos h (eq107 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1236 r) rfl
  fourTest r.q 0 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_3_10_9p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h17)
    (cut9_10_z_up r 0 3)
    (cut3_0_9_10p r h18 h19 h20 h21)
    (cut3_9_z_up r 9 0 h22 h23 h24 h25 h26)
    (cut3_10_9_up r 3 h27 h28 h29 h30)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_3_z_up r 3 9)

theorem seed14226 (r : Model) : Yes (asgn r) (seeds 14226) :=
  moveClause r 14226 (sparseMask 0x2501020106010a010e050c05120518051e052105ec090009040908090c0942094409460948094a09740978097c0980098409ac09ae09b009b20b750c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq653 r) rfl
  let h11 := pos h (eq656 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1217 r) rfl
  let h16 := pos h (eq1219 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq130 r) rfl
  let h19 := pos h (eq132 r) rfl
  let h20 := pos h (eq134 r) rfl
  let h21 := pos h (eq136 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1242 r) rfl
  fourTest r.q 0 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_4_10_9p r h8 h9 h10 h11)
    (cut0_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h17)
    (cut9_10_z_up r 0 4)
    (cut4_0_9_10p r h18 h19 h20 h21)
    (cut4_9_z_up r 9 0 h22 h23 h24 h25 h26)
    (cut4_10_9_up r 4 h27 h28 h29 h30)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)

theorem seed14227 (r : Model) : Yes (asgn r) (seeds 14227) :=
  moveClause r 14227 (sparseMask 0x2501340138013c060c06120618061b06d0090009040908090c095009520954095609710978097c0980098409b809ba09bc0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq778 r) rfl
  let h10 := pos h (eq781 r) rfl
  let h11 := pos h (eq1213 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq155 r) rfl
  let h17 := pos h (eq157 r) rfl
  let h18 := pos h (eq159 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 0 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_5_10_9p r h8 h9 h10)
    (cut0_10_z_5p r 10 h11 h12 h13 h14)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h15)
    (cut9_10_z_up r 0 5)
    (cut5_0_9_10p r h16 h17 h18)
    (cut5_9_z_up r 9 0 h19 h20 h21 h22)
    (cut5_10_9_up r 5 h23 h24 h25)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)

theorem seed14228 (r : Model) : Yes (asgn r) (seeds 14228) :=
  moveClause r 14228 (sparseMask 0x250160016406ea06f006f606f9079e090009040908090c095c095e096009740975097c0980098409c209c40c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq889 r) rfl
  let h10 := pos h (eq892 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1215 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq177 r) rfl
  let h17 := pos h (eq179 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 0 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_6_10_9p r h8 h9 h10)
    (cut0_10_z_6p r 10 h11 h12 h13 h14)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h15)
    (cut9_10_z_up r 0 6)
    (cut6_0_9_10p r h16 h17)
    (cut6_9_z_up r 9 0 h18 h19 h20)
    (cut6_10_9_up r 6 h21 h22)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)

theorem seed14229 (r : Model) : Yes (asgn r) (seeds 14229) :=
  moveClause r 14229 (sparseMask 0x25018607b407b807be07c10856090009040908090c096609680974097809790980098409ca0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq196 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 0 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_7_10_9p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h15)
    (cut9_10_z_up r 0 7)
    (cut7_0_9_10p r h16)
    (cut7_9_z_up r 9 0 h17 h18)
    (cut7_10_9_up r 7 h19)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)

theorem seed14230 (r : Model) : Yes (asgn r) (seeds 14230) :=
  moveClause r 14230 (sparseMask 0x250868086c0870087308f6090009040908090c096e09740978097c097d09840c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1079 r) rfl
  let h10 := pos h (eq1081 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fourTest r.q 0 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut0_9_10_up r 0 h4 h5 h6 h7)
    (cut0_8_10_9p r h8 h9 h10)
    (cut0_10_z_8p r 10 h11 h12 h13 h14)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)

theorem seed14231 (r : Model) : Yes (asgn r) (seeds 14231) :=
  moveClause r 14231 (sparseMask 0x2d0040004a0054005e0068008e00920096009a009e00a201340138013c0140014401e801ee01f401fa0200021a021c021e022002220278027a027c027e028002f602fc03020308030e03140328032a032c032e033003860388038a038c038e060c06120618061e0624063406360638063a063c064c064e0650065206540a4f0a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq245 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq270 r) rfl
  let h36 := pos h (eq271 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq807 r) rfl
  let h47 := pos h (eq808 r) rfl
  let h48 := pos h (eq809 r) rfl
  let h49 := pos h (eq810 r) rfl
  let h50 := pos h (eq811 r) rfl
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq452 r) rfl
  let h62 := pos h (eq453 r) rfl
  let h63 := pos h (eq454 r) rfl
  let h64 := pos h (eq455 r) rfl
  let h65 := pos h (eq456 r) rfl
  fourTest r.q 1 0 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_5_up r 0 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut0_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_5p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 2 1 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 0 h61 h62 h63 h64 h65)

theorem seed14232 (r : Model) : Yes (asgn r) (seeds 14232) :=
  moveClause r 14232 (sparseMask 0x360037004a0054005e0068008e00920096009a009e00a2016001640168016c01e201ee01f401fa02000218021c021e02200222029202940296029802f602fc03020308030e03140326032a032c032e033003a003a203a403a606ea06f006f606fc07020710071207140716071807260728072a072c072e0a4f0a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq271 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq916 r) rfl
  let h47 := pos h (eq917 r) rfl
  let h48 := pos h (eq918 r) rfl
  let h49 := pos h (eq919 r) rfl
  let h50 := pos h (eq920 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 1 0 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_6_up r 0 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut0_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_6p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 2 6 h51 h52 h53 h54)
    (cut6_0_z_up r 2 1 h55 h56 h57 h58)
    (cut6_2_z_up r 2 0 h59 h60 h61 h62)

theorem seed14233 (r : Model) : Yes (asgn r) (seeds 14233) :=
  moveClause r 14233 (sparseMask 0x36004000410054005e0068008e00920096009a009e00a20186018a018e01e201e801f401fa02000218021a021e0220022202aa02ac02ae02f602fc03020308030e031403260328032c032e033003b803ba03bc07b407b807be07c407ca07d607d807da07dc07de07ea07ec07ee07f007f20a4f0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1014 r) rfl
  let h47 := pos h (eq1015 r) rfl
  let h48 := pos h (eq1016 r) rfl
  let h49 := pos h (eq1017 r) rfl
  let h50 := pos h (eq1018 r) rfl
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 1 0 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_7_up r 0 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut0_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_7p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 2 7 h51 h52 h53)
    (cut7_0_z_up r 2 1 h54 h55 h56)
    (cut7_2_z_up r 2 0 h57 h58 h59)

theorem seed14234 (r : Model) : Yes (asgn r) (seeds 14234) :=
  moveClause r 14234 (sparseMask 0x360040004a004b005e0068008e00920096009a009e00a201a601aa01e201e801ee01fa02000218021a021c0220022202c002c202f602fc03020308030e031403260328032a032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a00a4f0a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1077 r) rfl
  let h31 := pos h (eq1079 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 1 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_8_up r 0 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut0_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_8p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 2 8 h51 h52)
    (cut8_0_z_up r 2 1 h53 h54)
    (cut8_2_z_up r 2 0 h55 h56)

theorem seed14235 (r : Model) : Yes (asgn r) (seeds 14235) :=
  moveClause r 14235 (sparseMask 0x360040004a005400550068008e00920096009a009e00a201c001e201e801ee01f402000218021a021c021e022202d402f602fc03020308030e031403260328032a032c033003e2090009040908090c09120918091a091c091e092009260928092a092c092e0a4f0a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1159 r) rfl
  let h34 := pos h (eq1162 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 1 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_9_up r 0 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut0_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_9p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 2 9 h51)
    (cut9_0_z_up r 2 1 h52)
    (cut9_2_z_up r 2 0 h53)

theorem seed14236 (r : Model) : Yes (asgn r) (seeds 14236) :=
  moveClause r 14236 (sparseMask 0x360040004a0054005e005f008e00920096009a009e00a201e201e801ee01f401fa0218021a021c021e022002f602fc03020308030e031403260328032a032c032e09740978097c098009840988098a098c098e0990099409960998099a099c0a4f0a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq408 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1217 r) rfl
  let h34 := pos h (eq1219 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq273 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 1 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_10_up r 0 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut0_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_10p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 2 10)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)

theorem seed14237 (r : Model) : Yes (asgn r) (seeds 14237) :=
  moveClause r 14237 (sparseMask 0x2d0040004a0054005e006800c800cc00d000d400d800dc01340138013c0140014401e801ee01f401fa0200023c023e0240024202440278027a027c027e02800404040a04100416041c042204360438043a043c043e048e0490049204940496060c06120618061e0624063406360638063a063c066406660668066a066c0a4f0ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq245 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq287 r) rfl
  let h36 := pos h (eq288 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq819 r) rfl
  let h47 := pos h (eq820 r) rfl
  let h48 := pos h (eq821 r) rfl
  let h49 := pos h (eq822 r) rfl
  let h50 := pos h (eq823 r) rfl
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq584 r) rfl
  let h62 := pos h (eq585 r) rfl
  let h63 := pos h (eq586 r) rfl
  let h64 := pos h (eq587 r) rfl
  let h65 := pos h (eq588 r) rfl
  fourTest r.q 1 0 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_5_up r 0 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut0_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_5p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 3 1 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 0 h61 h62 h63 h64 h65)

theorem seed14238 (r : Model) : Yes (asgn r) (seeds 14238) :=
  moveClause r 14238 (sparseMask 0x360037004a0054005e006800c800cc00d000d400d800dc016001640168016c01e201ee01f401fa0200023a023e02400242024402920294029602980404040a04100416041c042204340438043a043c043e04a804aa04ac04ae06ea06f006f606fc070207100712071407160718073c073e0740074207440a4f0ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq288 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq927 r) rfl
  let h47 := pos h (eq928 r) rfl
  let h48 := pos h (eq929 r) rfl
  let h49 := pos h (eq930 r) rfl
  let h50 := pos h (eq931 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 1 0 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_6_up r 0 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut0_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_6p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 3 6 h51 h52 h53 h54)
    (cut6_0_z_up r 3 1 h55 h56 h57 h58)
    (cut6_3_z_up r 3 0 h59 h60 h61 h62)

theorem seed14239 (r : Model) : Yes (asgn r) (seeds 14239) :=
  moveClause r 14239 (sparseMask 0x36004000410054005e006800c800cc00d000d400d800dc0186018a018e01e201e801f401fa0200023a023c02400242024402aa02ac02ae0404040a04100416041c042204340436043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe08000802080408060a4f0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 1 0 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_7_up r 0 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut0_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_7p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 3 7 h51 h52 h53)
    (cut7_0_z_up r 3 1 h54 h55 h56)
    (cut7_3_z_up r 3 0 h57 h58 h59)

end ElevenFiveSAT
