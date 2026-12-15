import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15840 (r : Model) : Yes (asgn r) (seeds 15840) :=
  moveClause r 15840 (sparseMask 0x8e0096009a009e00a2016001610168016c01a601aa02f602f903020308030e031403a003a403a603ce03d006ea06f006fc070207260728072c072e078e07900868086c08700876087c0898089c089e08a008de08e008e209d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq76 r) rfl
  let h19 := pos h (eq78 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq1105 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq380 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq392 r) rfl
  let h34 := pos h (eq395 r) rfl
  let h35 := pos h (eq1077 r) rfl
  let h36 := pos h (eq1079 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq488 r) rfl
  let h43 := pos h (eq489 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 6 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_0_8_up r 2 h7 h8 h9)
    (cut6_8_z_up r 8 0 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_0_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_8_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_8p r 2 h26 h27 h28 h29)
    (cut0_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut0_8_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 0 8 h40 h41)
    (cut8_2_z_up r 0 6 h42 h43)
    (cut8_0_z_up r 0 2 h44 h45)

theorem seed15841 (r : Model) : Yes (asgn r) (seeds 15841) :=
  moveClause r 15841 (sparseMask 0x8e0096009a009e00a2016001640165016c01c002f602f903020308030e031403a003a203a603e206ea06f006f6070207260728072a072e079e090009040908090c09120926092a092c092e095c095e096009d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq76 r) rfl
  let h19 := pos h (eq78 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1175 r) rfl
  let h25 := pos h (eq1176 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq380 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq392 r) rfl
  let h34 := pos h (eq395 r) rfl
  let h35 := pos h (eq1153 r) rfl
  let h36 := pos h (eq1155 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 6 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_0_9_up r 2 h7 h8 h9)
    (cut6_9_z_up r 9 0 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_0_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_9_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_9p r 2 h26 h27 h28 h29)
    (cut0_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut0_9_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 0 9 h40)
    (cut9_2_z_up r 0 6 h41)
    (cut9_0_z_up r 0 2 h42)

theorem seed15842 (r : Model) : Yes (asgn r) (seeds 15842) :=
  moveClause r 15842 (sparseMask 0x8e0096009a009e00a2016001640168016902f602f903020308030e031403a003a203a406ea06f006f606fc07260728072a072c09740978097c0980098409940998099a099c09c209c409c609d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq181 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq76 r) rfl
  let h19 := pos h (eq78 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq380 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq392 r) rfl
  let h34 := pos h (eq395 r) rfl
  let h35 := pos h (eq1211 r) rfl
  let h36 := pos h (eq1213 r) rfl
  let h37 := pos h (eq1215 r) rfl
  let h38 := pos h (eq1217 r) rfl
  let h39 := pos h (eq1219 r) rfl
  fourTest r.q 6 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_0_10_up r 2 h7 h8 h9)
    (cut6_10_z_up r 10 0 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_0_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_10_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_10p r 2 h26 h27 h28 h29)
    (cut0_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut0_10_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 0 10)
    (cut10_2_z_up r 0 6)
    (cut10_0_z_up r 0 2)

theorem seed15843 (r : Model) : Yes (asgn r) (seeds 15843) :=
  moveClause r 15843 (sparseMask 0x15d0218021c021e0220022202940296029802aa02ac02ae02f90326032a032c032e033003a203a403a603b803ba03bc07100714071607180726072a072c072e077c077e078007d607d807da07dc07de07ea07ee07f007f20838083a083c0a370a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1017 r) rfl
  let h25 := pos h (eq1018 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq907 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq404 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq408 r) rfl
  let h34 := pos h (eq409 r) rfl
  let h35 := pos h (eq1004 r) rfl
  let h36 := pos h (eq1005 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 6 2 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_1_7_up r 2 h7 h8 h9)
    (cut6_7_z_up r 7 1 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_1_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_7_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_7p r 2 h26 h27 h28 h29)
    (cut1_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut1_7_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 1 7 h40 h41 h42)
    (cut7_2_z_up r 1 6 h43 h44 h45)
    (cut7_1_z_up r 1 2 h46 h47 h48)

theorem seed15844 (r : Model) : Yes (asgn r) (seeds 15844) :=
  moveClause r 15844 (sparseMask 0x1610218021c021e0220022202920296029802c002c202f90326032a032c032e033003a003a403a603ce03d0071007120716071807260728072c072e078e079008860888088a088c088e0898089c089e08a008de08e008e20a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq1105 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq404 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq408 r) rfl
  let h34 := pos h (eq409 r) rfl
  let h35 := pos h (eq1092 r) rfl
  let h36 := pos h (eq1093 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq488 r) rfl
  let h43 := pos h (eq489 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 6 2 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_1_8_up r 2 h7 h8 h9)
    (cut6_8_z_up r 8 1 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_1_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_8_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_8p r 2 h26 h27 h28 h29)
    (cut1_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut1_8_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 1 8 h40 h41)
    (cut8_2_z_up r 1 6 h42 h43)
    (cut8_1_z_up r 1 2 h44 h45)

theorem seed15845 (r : Model) : Yes (asgn r) (seeds 15845) :=
  moveClause r 15845 (sparseMask 0x1650218021c021e0220022202920294029802d402f90326032a032c032e033003a003a203a603e2071007120714071807260728072a072e079e0918091a091c091e09200926092a092c092e095c095e09600a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1175 r) rfl
  let h25 := pos h (eq1176 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq404 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq408 r) rfl
  let h34 := pos h (eq409 r) rfl
  let h35 := pos h (eq1165 r) rfl
  let h36 := pos h (eq1166 r) rfl
  let h37 := pos h (eq1167 r) rfl
  let h38 := pos h (eq1168 r) rfl
  let h39 := pos h (eq1169 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq363 r) rfl
  fourTest r.q 6 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_1_9_up r 2 h7 h8 h9)
    (cut6_9_z_up r 9 1 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_1_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_9_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_9p r 2 h26 h27 h28 h29)
    (cut1_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut1_9_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 1 9 h40)
    (cut9_2_z_up r 1 6 h41)
    (cut9_1_z_up r 1 2 h42)

theorem seed15846 (r : Model) : Yes (asgn r) (seeds 15846) :=
  moveClause r 15846 (sparseMask 0x1690218021c021e0220022202920294029602f90326032a032c032e033003a003a203a4071007120714071607260728072a072c0988098a098c098e099009940998099a099c09c209c409c60a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq332 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq404 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq408 r) rfl
  let h34 := pos h (eq409 r) rfl
  let h35 := pos h (eq1221 r) rfl
  let h36 := pos h (eq1222 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 6 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_1_10_up r 2 h7 h8 h9)
    (cut6_10_z_up r 10 1 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_1_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_10_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_10p r 2 h26 h27 h28 h29)
    (cut1_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut1_10_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 1 10)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)

theorem seed15847 (r : Model) : Yes (asgn r) (seeds 15847) :=
  moveClause r 15847 (sparseMask 0x15d02f90348034c034e0350035203a203a403a603b803ba03bc0450045404560458045a04aa04ac04ae04c004c204c40726072a072c072e073c074007420744077c077e078007ea07ee07f007f207fe08000802080408060838083a083c0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1017 r) rfl
  let h25 := pos h (eq1018 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq929 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq421 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq425 r) rfl
  let h34 := pos h (eq426 r) rfl
  let h35 := pos h (eq1024 r) rfl
  let h36 := pos h (eq1025 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 6 2 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_3_7_up r 2 h7 h8 h9)
    (cut6_7_z_up r 7 3 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_3_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_7_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_7p r 2 h26 h27 h28 h29)
    (cut3_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut3_7_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 3 7 h40 h41 h42)
    (cut7_2_z_up r 3 6 h43 h44 h45)
    (cut7_3_z_up r 3 2 h46 h47 h48)

theorem seed15848 (r : Model) : Yes (asgn r) (seeds 15848) :=
  moveClause r 15848 (sparseMask 0x16102f90348034c034e0350035203a003a403a603ce03d00450045404560458045a04a804ac04ae04d604d807260728072c072e073c073e07420744078e07900898089c089e08a008aa08ac08ae08b008b208de08e008e20a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq1105 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq421 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq425 r) rfl
  let h34 := pos h (eq426 r) rfl
  let h35 := pos h (eq1110 r) rfl
  let h36 := pos h (eq1111 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq488 r) rfl
  let h43 := pos h (eq489 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 6 2 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_3_8_up r 2 h7 h8 h9)
    (cut6_8_z_up r 8 3 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_3_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_8_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_8p r 2 h26 h27 h28 h29)
    (cut3_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut3_8_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 3 8 h40 h41)
    (cut8_2_z_up r 3 6 h42 h43)
    (cut8_3_z_up r 3 2 h44 h45)

theorem seed15849 (r : Model) : Yes (asgn r) (seeds 15849) :=
  moveClause r 15849 (sparseMask 0x16502f90348034c034e0350035203a003a203a603e20450045404560458045a04a804aa04ae04ea07260728072a072e073c073e07400744079e0926092a092c092e093409360938093a093c095c095e09600a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1175 r) rfl
  let h25 := pos h (eq1176 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq421 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq425 r) rfl
  let h34 := pos h (eq426 r) rfl
  let h35 := pos h (eq1179 r) rfl
  let h36 := pos h (eq1180 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 6 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_3_9_up r 2 h7 h8 h9)
    (cut6_9_z_up r 9 3 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_3_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_9_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_9p r 2 h26 h27 h28 h29)
    (cut3_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut3_9_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 3 9 h40)
    (cut9_2_z_up r 3 6 h41)
    (cut9_3_z_up r 3 2 h42)

theorem seed15850 (r : Model) : Yes (asgn r) (seeds 15850) :=
  moveClause r 15850 (sparseMask 0x16902f90348034c034e0350035203a003a203a40450045404560458045a04a804aa04ac07260728072a072c073c073e0740074209940998099a099c09a009a209a409a609a809c209c409c60a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq599 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq421 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq425 r) rfl
  let h34 := pos h (eq426 r) rfl
  let h35 := pos h (eq1233 r) rfl
  let h36 := pos h (eq1234 r) rfl
  let h37 := pos h (eq1235 r) rfl
  let h38 := pos h (eq1236 r) rfl
  let h39 := pos h (eq1237 r) rfl
  fourTest r.q 6 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_3_10_up r 2 h7 h8 h9)
    (cut6_10_z_up r 10 3 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_3_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_10_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_10p r 2 h26 h27 h28 h29)
    (cut3_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut3_10_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 3 10)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)

theorem seed15851 (r : Model) : Yes (asgn r) (seeds 15851) :=
  moveClause r 15851 (sparseMask 0x15d02f9036a036e03700372037403a203a403a603b803ba03bc0558055c055e0560056205ac05ae05b005c205c405c60726072a072c072e075207560758075a077c077e078007ea07ee07f007f20812081408160818081a0838083a083c0a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq727 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1017 r) rfl
  let h25 := pos h (eq1018 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq940 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq438 r) rfl
  let h31 := pos h (eq440 r) rfl
  let h32 := pos h (eq441 r) rfl
  let h33 := pos h (eq442 r) rfl
  let h34 := pos h (eq443 r) rfl
  let h35 := pos h (eq1034 r) rfl
  let h36 := pos h (eq1035 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 6 2 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_4_7_up r 2 h7 h8 h9)
    (cut6_7_z_up r 7 4 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_4_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_7_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_7p r 2 h26 h27 h28 h29)
    (cut4_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut4_7_z_up r 2 4 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 4 7 h40 h41 h42)
    (cut7_2_z_up r 4 6 h43 h44 h45)
    (cut7_4_z_up r 4 2 h46 h47 h48)

theorem seed15852 (r : Model) : Yes (asgn r) (seeds 15852) :=
  moveClause r 15852 (sparseMask 0x16102f9036a036e03700372037403a003a403a603ce03d00558055c055e0560056205aa05ae05b005d805da07260728072c072e075207540758075a078e07900898089c089e08a008bc08be08c008c208c408de08e008e20a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq1105 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq438 r) rfl
  let h31 := pos h (eq440 r) rfl
  let h32 := pos h (eq441 r) rfl
  let h33 := pos h (eq442 r) rfl
  let h34 := pos h (eq443 r) rfl
  let h35 := pos h (eq1119 r) rfl
  let h36 := pos h (eq1120 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq488 r) rfl
  let h43 := pos h (eq489 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 6 2 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_4_8_up r 2 h7 h8 h9)
    (cut6_8_z_up r 8 4 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_4_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_8_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_8p r 2 h26 h27 h28 h29)
    (cut4_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut4_8_z_up r 2 4 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 4 8 h40 h41)
    (cut8_2_z_up r 4 6 h42 h43)
    (cut8_4_z_up r 4 2 h44 h45)

theorem seed15853 (r : Model) : Yes (asgn r) (seeds 15853) :=
  moveClause r 15853 (sparseMask 0x16502f9036a036e03700372037403a003a203a603e20558055c055e0560056205aa05ac05b005ec07260728072a072e075207540756075a079e0926092a092c092e0942094409460948094a095c095e09600a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1175 r) rfl
  let h25 := pos h (eq1176 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq438 r) rfl
  let h31 := pos h (eq440 r) rfl
  let h32 := pos h (eq441 r) rfl
  let h33 := pos h (eq442 r) rfl
  let h34 := pos h (eq443 r) rfl
  let h35 := pos h (eq1186 r) rfl
  let h36 := pos h (eq1187 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 6 2 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_4_9_up r 2 h7 h8 h9)
    (cut6_9_z_up r 9 4 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_4_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_9_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_9p r 2 h26 h27 h28 h29)
    (cut4_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut4_9_z_up r 2 4 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 4 9 h40)
    (cut9_2_z_up r 4 6 h41)
    (cut9_4_z_up r 4 2 h42)

theorem seed15854 (r : Model) : Yes (asgn r) (seeds 15854) :=
  moveClause r 15854 (sparseMask 0x16902f9036a036e03700372037403a003a203a40558055c055e0560056205aa05ac05ae07260728072a072c075207540756075809940998099a099c09ac09ae09b009b209b409c209c409c60a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq728 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq438 r) rfl
  let h31 := pos h (eq440 r) rfl
  let h32 := pos h (eq441 r) rfl
  let h33 := pos h (eq442 r) rfl
  let h34 := pos h (eq443 r) rfl
  let h35 := pos h (eq1239 r) rfl
  let h36 := pos h (eq1240 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 6 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_4_10_up r 2 h7 h8 h9)
    (cut6_10_z_up r 10 4 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_4_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_10_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_10p r 2 h26 h27 h28 h29)
    (cut4_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut4_10_z_up r 2 4 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 4 10)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)

theorem seed15855 (r : Model) : Yes (asgn r) (seeds 15855) :=
  moveClause r 15855 (sparseMask 0x15d02f90388038a038c038e03a203a403a603b803ba03bc064e06500652065406960698069a06aa06ac06ae0726072a072c072e076a076c076e077c077e078007b107ee07f007f208260828082a082c0838083a083c0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq811 r) rfl
  let h21 := pos h (eq1016 r) rfl
  let h22 := pos h (eq1017 r) rfl
  let h23 := pos h (eq1018 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq453 r) rfl
  let h28 := pos h (eq454 r) rfl
  let h29 := pos h (eq455 r) rfl
  let h30 := pos h (eq456 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq959 r) rfl
  let h36 := pos h (eq960 r) rfl
  let h37 := pos h (eq961 r) rfl
  let h38 := pos h (eq477 r) rfl
  let h39 := pos h (eq478 r) rfl
  let h40 := pos h (eq479 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 6 2 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_5_7_up r 2 h7 h8 h9)
    (cut6_7_z_up r 7 5 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_5_6_up r 2 h17 h18 h19 h20)
    (cut2_7_6_5p r h21 h22 h23)
    (cut5_6_z_7p r 2 h24 h25 h26)
    (cut5_2_z_6p r 2 h27 h28 h29 h30)
    (cut5_7_z_up r 2 5 h31 h32 h33 h34)
    (cut7_6_z_up r 5 7 h35 h36 h37)
    (cut7_2_z_up r 5 6 h38 h39 h40)
    (cut7_5_z_up r 5 2 h41 h42 h43)

theorem seed15856 (r : Model) : Yes (asgn r) (seeds 15856) :=
  moveClause r 15856 (sparseMask 0x16102f90388038a038c038e03a003a403a603ce03d0064e06500652065406940698069a06be06c007260728072c072e0768076c076e078e07900865089c089e08a008ce08d008d208d408de08e008e20a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq811 r) rfl
  let h21 := pos h (eq1103 r) rfl
  let h22 := pos h (eq1104 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq453 r) rfl
  let h28 := pos h (eq454 r) rfl
  let h29 := pos h (eq455 r) rfl
  let h30 := pos h (eq456 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 6 2 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_5_8_up r 2 h7 h8 h9)
    (cut6_8_z_up r 8 5 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_5_6_up r 2 h17 h18 h19 h20)
    (cut2_8_6_5p r h21 h22 h23)
    (cut5_6_z_8p r 2 h24 h25 h26)
    (cut5_2_z_6p r 2 h27 h28 h29 h30)
    (cut5_8_z_up r 2 5 h31 h32 h33 h34)
    (cut8_6_z_up r 5 8 h35 h36)
    (cut8_2_z_up r 5 6 h37 h38)
    (cut8_5_z_up r 5 2 h39 h40)

theorem seed15857 (r : Model) : Yes (asgn r) (seeds 15857) :=
  moveClause r 15857 (sparseMask 0x16502f90388038a038c038e03a003a203a603e2064e06500652065406940696069a06d007260728072a072e0768076a076e079e08fd092a092c092e0950095209540956095c095e09600a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq811 r) rfl
  let h21 := pos h (eq1174 r) rfl
  let h22 := pos h (eq1175 r) rfl
  let h23 := pos h (eq1176 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq453 r) rfl
  let h28 := pos h (eq454 r) rfl
  let h29 := pos h (eq455 r) rfl
  let h30 := pos h (eq456 r) rfl
  let h31 := pos h (eq1193 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq976 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 6 2 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_5_9_up r 2 h7 h8 h9)
    (cut6_9_z_up r 9 5 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_5_6_up r 2 h17 h18 h19 h20)
    (cut2_9_6_5p r h21 h22 h23)
    (cut5_6_z_9p r 2 h24 h25 h26)
    (cut5_2_z_6p r 2 h27 h28 h29 h30)
    (cut5_9_z_up r 2 5 h31 h32 h33 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut9_2_z_up r 5 6 h36)
    (cut9_5_z_up r 5 2 h37)

theorem seed15858 (r : Model) : Yes (asgn r) (seeds 15858) :=
  moveClause r 15858 (sparseMask 0x16902f90388038a038c038e03a003a203a4064e06500652065406940696069807260728072a072c0768076a076c09710998099a099c09b809ba09bc09be09c209c409c60a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq845 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq811 r) rfl
  let h21 := pos h (eq1229 r) rfl
  let h22 := pos h (eq1230 r) rfl
  let h23 := pos h (eq1231 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq951 r) rfl
  let h27 := pos h (eq453 r) rfl
  let h28 := pos h (eq454 r) rfl
  let h29 := pos h (eq455 r) rfl
  let h30 := pos h (eq456 r) rfl
  let h31 := pos h (eq1245 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 6 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_5_10_up r 2 h7 h8 h9)
    (cut6_10_z_up r 10 5 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_5_6_up r 2 h17 h18 h19 h20)
    (cut2_10_6_5p r h21 h22 h23)
    (cut5_6_z_10p r 2 h24 h25 h26)
    (cut5_2_z_6p r 2 h27 h28 h29 h30)
    (cut5_10_z_up r 2 5 h31 h32 h33 h34)
    (cut10_6_z_up r 5 10)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)

theorem seed15859 (r : Model) : Yes (asgn r) (seeds 15859) :=
  moveClause r 15859 (sparseMask 0x16502f903a003a203a603b803ba03bc03e207260728072a072e077c0780079e07ea07ee07f007f20838083c085609050926092c092e095e0960096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1014 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq477 r) rfl
  let h25 := pos h (eq478 r) rfl
  let h26 := pos h (eq479 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1205 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq1068 r) rfl
  fourTest r.q 6 2 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_7_9_up r 2 h7 h8)
    (cut6_9_z_7p r 9 h9 h10)
    (cut2_6_z_9p r 6 h11 h12 h13 h14)
    (cut2_7_6_up r 2 h15 h16 h17 h18)
    (cut2_9_6_7p r h19 h20 h21)
    (cut7_6_z_9p r 2 h22 h23)
    (cut7_2_z_up r 2 6 h24 h25 h26)
    (cut7_9_z_up r 2 7 h27 h28)
    (cut9_6_z_up r 7 9 h29)
    (cut9_2_z_up r 7 6 h30)
    (cut9_7_z_up r 7 2 h31)

theorem seed15860 (r : Model) : Yes (asgn r) (seeds 15860) :=
  moveClause r 15860 (sparseMask 0x16902f903a003a203a403b803ba03bc07260728072a072c077c077e07ea07ee07f007f20838083a09790994099a099c09c409c609ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq1014 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq1227 r) rfl
  let h20 := pos h (eq1230 r) rfl
  let h21 := pos h (eq1231 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq477 r) rfl
  let h25 := pos h (eq478 r) rfl
  let h26 := pos h (eq479 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 6 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_7_10_up r 2 h7 h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut2_7_6_up r 2 h15 h16 h17 h18)
    (cut2_10_6_7p r h19 h20 h21)
    (cut7_6_z_10p r 2 h22 h23)
    (cut7_2_z_up r 2 6 h24 h25 h26)
    (cut7_10_z_up r 2 7 h27 h28)
    (cut10_6_z_up r 7 10)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)

theorem seed15861 (r : Model) : Yes (asgn r) (seeds 15861) :=
  moveClause r 15861 (sparseMask 0x15d02f903a203a403a603ba03bc03ce03d00726072a072c072e077e0780078e079007bb07ea07f007f2083a083c0848084a0898089c089e08a008e008e208ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1101 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq1014 r) rfl
  let h20 := pos h (eq1017 r) rfl
  let h21 := pos h (eq1018 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq488 r) rfl
  let h25 := pos h (eq489 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq960 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq478 r) rfl
  let h31 := pos h (eq479 r) rfl
  let h32 := pos h (eq1143 r) rfl
  let h33 := pos h (eq1144 r) rfl
  fourTest r.q 6 2 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 2 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut2_8_6_up r 2 h15 h16 h17 h18)
    (cut2_7_6_8p r h19 h20 h21)
    (cut8_6_z_up r 2 7 h22 h23)
    (cut8_2_z_up r 2 6 h24 h25)
    (cut8_7_z_up r 2 8 h26 h27)
    (cut7_6_8_up r 7 h28 h29)
    (cut7_2_8_up r 6 h30 h31)
    (cut7_8_z_up r 8 2 h32 h33)

theorem seed15862 (r : Model) : Yes (asgn r) (seeds 15862) :=
  moveClause r 15862 (sparseMask 0x15d02f903a203a403a603b803bc03e20726072a072c072e077c0780079e07c107ea07ee07f20838083c08560926092a092c092e095e0960096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1172 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq1014 r) rfl
  let h20 := pos h (eq1016 r) rfl
  let h21 := pos h (eq1018 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq477 r) rfl
  let h28 := pos h (eq479 r) rfl
  let h29 := pos h (eq1204 r) rfl
  let h30 := pos h (eq1205 r) rfl
  fourTest r.q 6 2 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 2 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut2_9_6_up r 2 h15 h16 h17 h18)
    (cut2_7_6_9p r h19 h20 h21)
    (cut9_6_z_up r 2 7 h22)
    (cut9_2_z_up r 2 6 h23)
    (cut9_7_z_up r 2 9 h24)
    (cut7_6_9_up r 7 h25 h26)
    (cut7_2_9_up r 6 h27 h28)
    (cut7_9_z_up r 9 2 h29 h30)

theorem seed15863 (r : Model) : Yes (asgn r) (seeds 15863) :=
  moveClause r 15863 (sparseMask 0x16102f903a003a403a603d003e207260728072c072e0790079e08730898089c08a008de08e208f60926092a092c092e095c0960096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1172 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1103 r) rfl
  let h21 := pos h (eq1105 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq1208 r) rfl
  fourTest r.q 6 2 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_9_8_up r 2 h7 h8)
    (cut6_8_z_9p r 8 h9 h10)
    (cut2_6_z_8p r 6 h11 h12 h13 h14)
    (cut2_9_6_up r 2 h15 h16 h17 h18)
    (cut2_8_6_9p r h19 h20 h21)
    (cut9_6_z_up r 2 8 h22)
    (cut9_2_z_up r 2 6 h23)
    (cut9_8_z_up r 2 9 h24)
    (cut8_6_9_up r 8 h25)
    (cut8_2_9_up r 6 h26)
    (cut8_9_z_up r 9 2 h27)

theorem seed15864 (r : Model) : Yes (asgn r) (seeds 15864) :=
  moveClause r 15864 (sparseMask 0x16902f903a003a203a403e207260728072a072c0926092a092c092e095c095e098109940998099a09c209c40aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq1172 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq1227 r) rfl
  let h20 := pos h (eq1229 r) rfl
  let h21 := pos h (eq1230 r) rfl
  let h22 := pos h (eq498 r) rfl
  fourTest r.q 6 2 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_10_up r 6 h4 h5 h6)
    (cut6_9_10_up r 2 h7 h8)
    (cut6_10_z_9p r 10 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut2_9_6_up r 2 h15 h16 h17 h18)
    (cut2_10_6_9p r h19 h20 h21)
    (cut9_6_z_10p r 2)
    (cut9_2_z_up r 2 6 h22)
    (cut9_10_z_up r 2 9)
    (cut10_6_z_up r 9 10)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)

theorem seed15865 (r : Model) : Yes (asgn r) (seeds 15865) :=
  moveClause r 15865 (sparseMask 0x15d02f903a203a403a603b803ba0726072a072c072e077c077e07c707ea07ee07f00838083a09940998099a099c09c409c609ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1227 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq1014 r) rfl
  let h20 := pos h (eq1016 r) rfl
  let h21 := pos h (eq1017 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq477 r) rfl
  let h25 := pos h (eq478 r) rfl
  let h26 := pos h (eq1254 r) rfl
  let h27 := pos h (eq1255 r) rfl
  fourTest r.q 6 2 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 2 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut2_10_6_up r 2 h15 h16 h17 h18)
    (cut2_7_6_10p r h19 h20 h21)
    (cut10_6_z_up r 2 7)
    (cut10_2_z_up r 2 6)
    (cut10_7_z_up r 2 10)
    (cut7_6_10_up r 7 h22 h23)
    (cut7_2_10_up r 6 h24 h25)
    (cut7_10_z_up r 10 2 h26 h27)

theorem seed15866 (r : Model) : Yes (asgn r) (seeds 15866) :=
  moveClause r 15866 (sparseMask 0x16102f903a003a403a603ce07260728072c072e078e08790898089c089e08de08e009940998099a099c09c209c609d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1137 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1227 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1103 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq1257 r) rfl
  fourTest r.q 6 2 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_8_up r 6 h4 h5 h6)
    (cut6_10_8_up r 2 h7 h8)
    (cut6_8_z_10p r 8 h9 h10)
    (cut2_6_z_8p r 6 h11 h12 h13 h14)
    (cut2_10_6_up r 2 h15 h16 h17 h18)
    (cut2_8_6_10p r h19 h20 h21)
    (cut10_6_z_up r 2 8)
    (cut10_2_z_up r 2 6)
    (cut10_8_z_up r 2 10)
    (cut8_6_10_up r 8 h22)
    (cut8_2_10_up r 6 h23)
    (cut8_10_z_up r 10 2 h24)

theorem seed15867 (r : Model) : Yes (asgn r) (seeds 15867) :=
  moveClause r 15867 (sparseMask 0x16502f903a003a203a607260728072a072e090f0926092a092c095c095e09940998099a099c09c209c40ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq465 r) rfl
  let h5 := pos h (eq466 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1227 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1174 r) rfl
  let h21 := pos h (eq1175 r) rfl
  fourTest r.q 6 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_2_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 2 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut2_6_z_9p r 6 h11 h12 h13 h14)
    (cut2_10_6_up r 2 h15 h16 h17 h18)
    (cut2_9_6_10p r h19 h20 h21)
    (cut10_6_z_up r 2 9)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)

theorem seed15868 (r : Model) : Yes (asgn r) (seeds 15868) :=
  moveClause r 15868 (sparseMask 0xc800d000d400d800dc015d01640168016c0186018a018e0404040704100416041c042204aa04ac04ae04c004c204c406ea06f606fc0702073c074007420744077c077e078007b407b807be07c407ca07fe0802080408060838083a083c09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq105 r) rfl
  let h19 := pos h (eq107 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq1028 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq892 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq515 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq524 r) rfl
  let h33 := pos h (eq527 r) rfl
  let h34 := pos h (eq530 r) rfl
  let h35 := pos h (eq987 r) rfl
  let h36 := pos h (eq989 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 6 3 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_0_7_up r 3 h7 h8 h9)
    (cut6_7_z_up r 7 0 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_0_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_7_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_7p r 3 h26 h27 h28 h29)
    (cut0_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut0_7_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 0 7 h40 h41 h42)
    (cut7_3_z_up r 0 6 h43 h44 h45)
    (cut7_0_z_up r 0 3 h46 h47 h48)

theorem seed15869 (r : Model) : Yes (asgn r) (seeds 15869) :=
  moveClause r 15869 (sparseMask 0xc800d000d400d800dc016001610168016c01a601aa0404040704100416041c042204a804ac04ae04d604d806ea06f006fc0702073c073e07420744078e07900868086c08700876087c08aa08ae08b008b208de08e008e209e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq105 r) rfl
  let h19 := pos h (eq107 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1113 r) rfl
  let h25 := pos h (eq1114 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq515 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq524 r) rfl
  let h33 := pos h (eq527 r) rfl
  let h34 := pos h (eq530 r) rfl
  let h35 := pos h (eq1077 r) rfl
  let h36 := pos h (eq1079 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq620 r) rfl
  let h43 := pos h (eq621 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 6 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_0_8_up r 3 h7 h8 h9)
    (cut6_8_z_up r 8 0 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_0_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_8_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_8p r 3 h26 h27 h28 h29)
    (cut0_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut0_8_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 0 8 h40 h41)
    (cut8_3_z_up r 0 6 h42 h43)
    (cut8_0_z_up r 0 3 h44 h45)

theorem seed15870 (r : Model) : Yes (asgn r) (seeds 15870) :=
  moveClause r 15870 (sparseMask 0xc800d000d400d800dc016001640165016c01c00404040704100416041c042204a804aa04ae04ea06ea06f006f60702073c073e07400744079e090009040908090c091209340938093a093c095c095e096009e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq101 r) rfl
  let h18 := pos h (eq105 r) rfl
  let h19 := pos h (eq107 r) rfl
  let h20 := pos h (eq109 r) rfl
  let h21 := pos h (eq111 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1182 r) rfl
  let h25 := pos h (eq1183 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq515 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq524 r) rfl
  let h33 := pos h (eq527 r) rfl
  let h34 := pos h (eq530 r) rfl
  let h35 := pos h (eq1153 r) rfl
  let h36 := pos h (eq1155 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 6 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_9_up r 6 h4 h5 h6)
    (cut6_0_9_up r 3 h7 h8 h9)
    (cut6_9_z_up r 9 0 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_0_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_9_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_9p r 3 h26 h27 h28 h29)
    (cut0_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut0_9_z_up r 3 0 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 0 9 h40)
    (cut9_3_z_up r 0 6 h41)
    (cut9_0_z_up r 0 3 h42)

theorem seed15871 (r : Model) : Yes (asgn r) (seeds 15871) :=
  moveClause r 15871 (sparseMask 0x15d023a023e02400242024402940296029802aa02ac02ae040704340438043a043c043e04aa04ac04ae04c004c204c40710071407160718073c074007420744077c077e078007d607d807da07dc07de07fe0802080408060838083a083c0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq1028 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq907 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq539 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq542 r) rfl
  let h33 := pos h (eq543 r) rfl
  let h34 := pos h (eq544 r) rfl
  let h35 := pos h (eq1004 r) rfl
  let h36 := pos h (eq1005 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 6 3 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_1_7_up r 3 h7 h8 h9)
    (cut6_7_z_up r 7 1 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_1_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_7_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_7p r 3 h26 h27 h28 h29)
    (cut1_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut1_7_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 1 7 h40 h41 h42)
    (cut7_3_z_up r 1 6 h43 h44 h45)
    (cut7_1_z_up r 1 3 h46 h47 h48)

theorem seed15872 (r : Model) : Yes (asgn r) (seeds 15872) :=
  moveClause r 15872 (sparseMask 0x161023a023e02400242024402920296029802c002c2040704340438043a043c043e04a804ac04ae04d604d80710071207160718073c073e07420744078e079008860888088a088c088e08aa08ae08b008b208de08e008e20a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1113 r) rfl
  let h25 := pos h (eq1114 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq539 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq542 r) rfl
  let h33 := pos h (eq543 r) rfl
  let h34 := pos h (eq544 r) rfl
  let h35 := pos h (eq1092 r) rfl
  let h36 := pos h (eq1093 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq620 r) rfl
  let h43 := pos h (eq621 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 6 3 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_1_8_up r 3 h7 h8 h9)
    (cut6_8_z_up r 8 1 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_1_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_8_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_8p r 3 h26 h27 h28 h29)
    (cut1_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut1_8_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 1 8 h40 h41)
    (cut8_3_z_up r 1 6 h42 h43)
    (cut8_1_z_up r 1 3 h44 h45)

theorem seed15873 (r : Model) : Yes (asgn r) (seeds 15873) :=
  moveClause r 15873 (sparseMask 0x165023a023e02400242024402920294029802d4040704340438043a043c043e04a804aa04ae04ea0710071207140718073c073e07400744079e0918091a091c091e092009340938093a093c095c095e09600a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1182 r) rfl
  let h25 := pos h (eq1183 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq539 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq542 r) rfl
  let h33 := pos h (eq543 r) rfl
  let h34 := pos h (eq544 r) rfl
  let h35 := pos h (eq1165 r) rfl
  let h36 := pos h (eq1166 r) rfl
  let h37 := pos h (eq1167 r) rfl
  let h38 := pos h (eq1168 r) rfl
  let h39 := pos h (eq1169 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq363 r) rfl
  fourTest r.q 6 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_9_up r 6 h4 h5 h6)
    (cut6_1_9_up r 3 h7 h8 h9)
    (cut6_9_z_up r 9 1 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_1_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_9_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_9p r 3 h26 h27 h28 h29)
    (cut1_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut1_9_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 1 9 h40)
    (cut9_3_z_up r 1 6 h41)
    (cut9_1_z_up r 1 3 h42)

theorem seed15874 (r : Model) : Yes (asgn r) (seeds 15874) :=
  moveClause r 15874 (sparseMask 0x169023a023e024002420244029202940296040704340438043a043c043e04a804aa04ac0710071207140716073c073e074007420988098a098c098e099009a009a409a609a809c209c409c60a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq599 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq332 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq539 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq542 r) rfl
  let h33 := pos h (eq543 r) rfl
  let h34 := pos h (eq544 r) rfl
  let h35 := pos h (eq1221 r) rfl
  let h36 := pos h (eq1222 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 6 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_10_up r 6 h4 h5 h6)
    (cut6_1_10_up r 3 h7 h8 h9)
    (cut6_10_z_up r 10 1 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut3_1_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_10_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_10p r 3 h26 h27 h28 h29)
    (cut1_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut1_10_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 1 10)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed15875 (r : Model) : Yes (asgn r) (seeds 15875) :=
  moveClause r 15875 (sparseMask 0x15d0348034c034e0350035203a203a403a603b803ba03bc04070450045404560458045a04aa04ac04ae04c004c204c40726072a072c072e073c074007420744077c077e078007ea07ec07ee07f007f207fe0802080408060838083a083c0aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq1028 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq918 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq553 r) rfl
  let h31 := pos h (eq555 r) rfl
  let h32 := pos h (eq556 r) rfl
  let h33 := pos h (eq557 r) rfl
  let h34 := pos h (eq558 r) rfl
  let h35 := pos h (eq1014 r) rfl
  let h36 := pos h (eq1015 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 6 3 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_2_7_up r 3 h7 h8 h9)
    (cut6_7_z_up r 7 2 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_2_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_7_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_7p r 3 h26 h27 h28 h29)
    (cut2_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut2_7_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 2 7 h40 h41 h42)
    (cut7_3_z_up r 2 6 h43 h44 h45)
    (cut7_2_z_up r 2 3 h46 h47 h48)

theorem seed15876 (r : Model) : Yes (asgn r) (seeds 15876) :=
  moveClause r 15876 (sparseMask 0x1610348034c034e0350035203a003a403a603ce03d004070450045404560458045a04a804ac04ae04d604d807260728072c072e073c073e07420744078e07900898089a089c089e08a008aa08ae08b008b208de08e008e20aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1113 r) rfl
  let h25 := pos h (eq1114 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq553 r) rfl
  let h31 := pos h (eq555 r) rfl
  let h32 := pos h (eq556 r) rfl
  let h33 := pos h (eq557 r) rfl
  let h34 := pos h (eq558 r) rfl
  let h35 := pos h (eq1101 r) rfl
  let h36 := pos h (eq1102 r) rfl
  let h37 := pos h (eq1103 r) rfl
  let h38 := pos h (eq1104 r) rfl
  let h39 := pos h (eq1105 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq620 r) rfl
  let h43 := pos h (eq621 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  fourTest r.q 6 3 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_2_8_up r 3 h7 h8 h9)
    (cut6_8_z_up r 8 2 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_2_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_8_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_8p r 3 h26 h27 h28 h29)
    (cut2_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut2_8_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 2 8 h40 h41)
    (cut8_3_z_up r 2 6 h42 h43)
    (cut8_2_z_up r 2 3 h44 h45)

theorem seed15877 (r : Model) : Yes (asgn r) (seeds 15877) :=
  moveClause r 15877 (sparseMask 0x1690348034c034e0350035203a003a203a404070450045404560458045a04a804aa04ac07260728072a072c073c073e07400742099409960998099a099c09a009a409a609a809c209c409c60ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq599 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq467 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq553 r) rfl
  let h31 := pos h (eq555 r) rfl
  let h32 := pos h (eq556 r) rfl
  let h33 := pos h (eq557 r) rfl
  let h34 := pos h (eq558 r) rfl
  let h35 := pos h (eq1227 r) rfl
  let h36 := pos h (eq1228 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 6 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_10_up r 6 h4 h5 h6)
    (cut6_2_10_up r 3 h7 h8 h9)
    (cut6_10_z_up r 10 2 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut3_2_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_10_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_10p r 3 h26 h27 h28 h29)
    (cut2_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut2_10_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 2 10)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed15878 (r : Model) : Yes (asgn r) (seeds 15878) :=
  moveClause r 15878 (sparseMask 0x15d0407047204760478047a047c04aa04ac04ae04c004c204c405740578057a057c057e05ac05ae05b005c205c405c6073c074007420744075207560758075a077c077e078007fe0802080408060812081408160818081a0838083a083c0adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq727 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq1028 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq940 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq570 r) rfl
  let h31 := pos h (eq572 r) rfl
  let h32 := pos h (eq573 r) rfl
  let h33 := pos h (eq574 r) rfl
  let h34 := pos h (eq575 r) rfl
  let h35 := pos h (eq1034 r) rfl
  let h36 := pos h (eq1035 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 6 3 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_4_7_up r 3 h7 h8 h9)
    (cut6_7_z_up r 7 4 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_4_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_7_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_7p r 3 h26 h27 h28 h29)
    (cut4_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut4_7_z_up r 3 4 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 4 7 h40 h41 h42)
    (cut7_3_z_up r 4 6 h43 h44 h45)
    (cut7_4_z_up r 4 3 h46 h47 h48)

theorem seed15879 (r : Model) : Yes (asgn r) (seeds 15879) :=
  moveClause r 15879 (sparseMask 0x1650407047204760478047a047c04a804aa04ae04ea05740578057a057c057e05aa05ac05b005ec073c073e07400744075207540756075a079e09340938093a093c0942094409460948094a095c095e09600adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1182 r) rfl
  let h25 := pos h (eq1183 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq570 r) rfl
  let h31 := pos h (eq572 r) rfl
  let h32 := pos h (eq573 r) rfl
  let h33 := pos h (eq574 r) rfl
  let h34 := pos h (eq575 r) rfl
  let h35 := pos h (eq1186 r) rfl
  let h36 := pos h (eq1187 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 6 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_9_up r 6 h4 h5 h6)
    (cut6_4_9_up r 3 h7 h8 h9)
    (cut6_9_z_up r 9 4 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_4_6_up r 3 h17 h18 h19 h20 h21)
    (cut3_9_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_9p r 3 h26 h27 h28 h29)
    (cut4_3_z_6p r 3 h30 h31 h32 h33 h34)
    (cut4_9_z_up r 3 4 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 4 9 h40)
    (cut9_3_z_up r 4 6 h41)
    (cut9_4_z_up r 4 3 h42)

theorem seed15880 (r : Model) : Yes (asgn r) (seeds 15880) :=
  moveClause r 15880 (sparseMask 0x15d0407049004920494049604aa04ac04ae04c004c204c406660668066a066c06960698069a06aa06ac06ae073c074007420744076a076c076e077c077e078007b108020804080608260828082a082c0838083a083c0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq822 r) rfl
  let h20 := pos h (eq823 r) rfl
  let h21 := pos h (eq1026 r) rfl
  let h22 := pos h (eq1027 r) rfl
  let h23 := pos h (eq1028 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq585 r) rfl
  let h28 := pos h (eq586 r) rfl
  let h29 := pos h (eq587 r) rfl
  let h30 := pos h (eq588 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq959 r) rfl
  let h36 := pos h (eq960 r) rfl
  let h37 := pos h (eq961 r) rfl
  let h38 := pos h (eq609 r) rfl
  let h39 := pos h (eq610 r) rfl
  let h40 := pos h (eq611 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 6 3 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_5_7_up r 3 h7 h8 h9)
    (cut6_7_z_up r 7 5 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_5_6_up r 3 h17 h18 h19 h20)
    (cut3_7_6_5p r h21 h22 h23)
    (cut5_6_z_7p r 3 h24 h25 h26)
    (cut5_3_z_6p r 3 h27 h28 h29 h30)
    (cut5_7_z_up r 3 5 h31 h32 h33 h34)
    (cut7_6_z_up r 5 7 h35 h36 h37)
    (cut7_3_z_up r 5 6 h38 h39 h40)
    (cut7_5_z_up r 5 3 h41 h42 h43)

theorem seed15881 (r : Model) : Yes (asgn r) (seeds 15881) :=
  moveClause r 15881 (sparseMask 0x1610407049004920494049604a804ac04ae04d604d806660668066a066c06940698069a06be06c0073c073e074207440768076c076e078e0790086508ae08b008b208ce08d008d208d408de08e008e20aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq822 r) rfl
  let h20 := pos h (eq823 r) rfl
  let h21 := pos h (eq1112 r) rfl
  let h22 := pos h (eq1113 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq585 r) rfl
  let h28 := pos h (eq586 r) rfl
  let h29 := pos h (eq587 r) rfl
  let h30 := pos h (eq588 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq620 r) rfl
  let h38 := pos h (eq621 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 6 3 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_5_8_up r 3 h7 h8 h9)
    (cut6_8_z_up r 8 5 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_5_6_up r 3 h17 h18 h19 h20)
    (cut3_8_6_5p r h21 h22 h23)
    (cut5_6_z_8p r 3 h24 h25 h26)
    (cut5_3_z_6p r 3 h27 h28 h29 h30)
    (cut5_8_z_up r 3 5 h31 h32 h33 h34)
    (cut8_6_z_up r 5 8 h35 h36)
    (cut8_3_z_up r 5 6 h37 h38)
    (cut8_5_z_up r 5 3 h39 h40)

theorem seed15882 (r : Model) : Yes (asgn r) (seeds 15882) :=
  moveClause r 15882 (sparseMask 0x165040704a804aa04ae04c004c204c404ea073c073e07400744077c0780079e07fe0802080408060838083c085609050934093a093c095e0960096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1024 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq609 r) rfl
  let h25 := pos h (eq610 r) rfl
  let h26 := pos h (eq611 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1205 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1068 r) rfl
  fourTest r.q 6 3 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_9_up r 6 h4 h5 h6)
    (cut6_7_9_up r 3 h7 h8)
    (cut6_9_z_7p r 9 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut3_7_6_up r 3 h15 h16 h17 h18)
    (cut3_9_6_7p r h19 h20 h21)
    (cut7_6_z_9p r 3 h22 h23)
    (cut7_3_z_up r 3 6 h24 h25 h26)
    (cut7_9_z_up r 3 7 h27 h28)
    (cut9_6_z_up r 7 9 h29)
    (cut9_3_z_up r 7 6 h30)
    (cut9_7_z_up r 7 3 h31)

theorem seed15883 (r : Model) : Yes (asgn r) (seeds 15883) :=
  moveClause r 15883 (sparseMask 0x15d040704aa04ac04ae04c204c404d604d8073c074007420744077e0780078e079007bb07fe08040806083a083c0848084a08aa08ae08b008b208e008e208ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1110 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq1024 r) rfl
  let h20 := pos h (eq1027 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq620 r) rfl
  let h25 := pos h (eq621 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq960 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq610 r) rfl
  let h31 := pos h (eq611 r) rfl
  let h32 := pos h (eq1143 r) rfl
  let h33 := pos h (eq1144 r) rfl
  fourTest r.q 6 3 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 3 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut3_8_6_up r 3 h15 h16 h17 h18)
    (cut3_7_6_8p r h19 h20 h21)
    (cut8_6_z_up r 3 7 h22 h23)
    (cut8_3_z_up r 3 6 h24 h25)
    (cut8_7_z_up r 3 8 h26 h27)
    (cut7_6_8_up r 7 h28 h29)
    (cut7_3_8_up r 6 h30 h31)
    (cut7_8_z_up r 8 3 h32 h33)

theorem seed15884 (r : Model) : Yes (asgn r) (seeds 15884) :=
  moveClause r 15884 (sparseMask 0x15d040704aa04ac04ae04c004c404ea073c074007420744077c0780079e07c107fe080208060838083c085609340938093a093c095e0960096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq1024 r) rfl
  let h20 := pos h (eq1026 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq611 r) rfl
  let h29 := pos h (eq1204 r) rfl
  let h30 := pos h (eq1205 r) rfl
  fourTest r.q 6 3 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 3 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut3_9_6_up r 3 h15 h16 h17 h18)
    (cut3_7_6_9p r h19 h20 h21)
    (cut9_6_z_up r 3 7 h22)
    (cut9_3_z_up r 3 6 h23)
    (cut9_7_z_up r 3 9 h24)
    (cut7_6_9_up r 7 h25 h26)
    (cut7_3_9_up r 6 h27 h28)
    (cut7_9_z_up r 9 3 h29 h30)

theorem seed15885 (r : Model) : Yes (asgn r) (seeds 15885) :=
  moveClause r 15885 (sparseMask 0x161040704a804ac04ae04d804ea073c073e074207440790079e087308aa08ae08b208de08e208f609340938093a093c095c0960096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1112 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq1208 r) rfl
  fourTest r.q 6 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_9_8_up r 3 h7 h8)
    (cut6_8_z_9p r 8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut3_9_6_up r 3 h15 h16 h17 h18)
    (cut3_8_6_9p r h19 h20 h21)
    (cut9_6_z_up r 3 8 h22)
    (cut9_3_z_up r 3 6 h23)
    (cut9_8_z_up r 3 9 h24)
    (cut8_6_9_up r 8 h25)
    (cut8_3_9_up r 6 h26)
    (cut8_9_z_up r 9 3 h27)

theorem seed15886 (r : Model) : Yes (asgn r) (seeds 15886) :=
  moveClause r 15886 (sparseMask 0x169040704a804aa04ac04ea073c073e0740074209340938093a093c095c095e098109a009a409a609c209c40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq599 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq930 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1235 r) rfl
  let h21 := pos h (eq1236 r) rfl
  let h22 := pos h (eq630 r) rfl
  fourTest r.q 6 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_3_10_up r 6 h4 h5 h6)
    (cut6_9_10_up r 3 h7 h8)
    (cut6_10_z_9p r 10 h9 h10)
    (cut3_6_z_10p r 6 h11 h12 h13 h14)
    (cut3_9_6_up r 3 h15 h16 h17 h18)
    (cut3_10_6_9p r h19 h20 h21)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h22)
    (cut9_10_z_up r 3 9)
    (cut10_6_z_up r 9 10)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed15887 (r : Model) : Yes (asgn r) (seeds 15887) :=
  moveClause r 15887 (sparseMask 0x15d040704aa04ac04ae04c004c2073c074007420744077c077e07c707fe080208040838083a09a009a409a609a809c409c609ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq598 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq1024 r) rfl
  let h20 := pos h (eq1026 r) rfl
  let h21 := pos h (eq1027 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq609 r) rfl
  let h25 := pos h (eq610 r) rfl
  let h26 := pos h (eq1254 r) rfl
  let h27 := pos h (eq1255 r) rfl
  fourTest r.q 6 3 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 3 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut3_10_6_up r 3 h15 h16 h17 h18)
    (cut3_7_6_10p r h19 h20 h21)
    (cut10_6_z_up r 3 7)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut7_6_10_up r 7 h22 h23)
    (cut7_3_10_up r 6 h24 h25)
    (cut7_10_z_up r 10 3 h26 h27)

theorem seed15888 (r : Model) : Yes (asgn r) (seeds 15888) :=
  moveClause r 15888 (sparseMask 0x161040704a804ac04ae04d6073c073e07420744078e087908aa08ae08b008de08e009a009a409a609a809c209c609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq599 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1137 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1112 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq1257 r) rfl
  fourTest r.q 6 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_8_up r 6 h4 h5 h6)
    (cut6_10_8_up r 3 h7 h8)
    (cut6_8_z_10p r 8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut3_10_6_up r 3 h15 h16 h17 h18)
    (cut3_8_6_10p r h19 h20 h21)
    (cut10_6_z_up r 3 8)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_6_10_up r 8 h22)
    (cut8_3_10_up r 6 h23)
    (cut8_10_z_up r 10 3 h24)

theorem seed15889 (r : Model) : Yes (asgn r) (seeds 15889) :=
  moveClause r 15889 (sparseMask 0x165040704a804aa04ae073c073e07400744090f09340938093a095c095e09a009a409a609a809c209c40b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq597 r) rfl
  let h5 := pos h (eq598 r) rfl
  let h6 := pos h (eq600 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1181 r) rfl
  let h21 := pos h (eq1182 r) rfl
  fourTest r.q 6 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_3_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 3 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut3_10_6_up r 3 h15 h16 h17 h18)
    (cut3_9_6_10p r h19 h20 h21)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed15890 (r : Model) : Yes (asgn r) (seeds 15890) :=
  moveClause r 15890 (sparseMask 0x102010a010e01120116015d01640168016c0186018a018e050c050f0518051e0524052a05ac05ae05b005c205c405c606ea06f606fc0702075207560758075a077c077e078007b407b807be07c407ca081208160818081a0838083a083c09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq134 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1037 r) rfl
  let h25 := pos h (eq1038 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq892 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq647 r) rfl
  let h31 := pos h (eq653 r) rfl
  let h32 := pos h (eq656 r) rfl
  let h33 := pos h (eq659 r) rfl
  let h34 := pos h (eq662 r) rfl
  let h35 := pos h (eq987 r) rfl
  let h36 := pos h (eq989 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq738 r) rfl
  let h44 := pos h (eq739 r) rfl
  let h45 := pos h (eq740 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 6 4 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_0_7_up r 4 h7 h8 h9)
    (cut6_7_z_up r 7 0 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_0_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_7_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_7p r 4 h26 h27 h28 h29)
    (cut0_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut0_7_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 0 7 h40 h41 h42)
    (cut7_4_z_up r 0 6 h43 h44 h45)
    (cut7_0_z_up r 0 4 h46 h47 h48)

theorem seed15891 (r : Model) : Yes (asgn r) (seeds 15891) :=
  moveClause r 15891 (sparseMask 0x102010a010e01120116016001610168016c01a601aa050c050f0518051e0524052a05aa05ae05b005d805da06ea06f006fc0702075207540758075a078e07900868086c08700876087c08bc08c008c208c408de08e008e209fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq134 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1121 r) rfl
  let h24 := pos h (eq1122 r) rfl
  let h25 := pos h (eq1123 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq647 r) rfl
  let h31 := pos h (eq653 r) rfl
  let h32 := pos h (eq656 r) rfl
  let h33 := pos h (eq659 r) rfl
  let h34 := pos h (eq662 r) rfl
  let h35 := pos h (eq1077 r) rfl
  let h36 := pos h (eq1079 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq749 r) rfl
  let h43 := pos h (eq750 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 6 4 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_8_up r 6 h4 h5 h6)
    (cut6_0_8_up r 4 h7 h8 h9)
    (cut6_8_z_up r 8 0 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_0_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_8_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_8p r 4 h26 h27 h28 h29)
    (cut0_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut0_8_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 0 8 h40 h41)
    (cut8_4_z_up r 0 6 h42 h43)
    (cut8_0_z_up r 0 4 h44 h45)

theorem seed15892 (r : Model) : Yes (asgn r) (seeds 15892) :=
  moveClause r 15892 (sparseMask 0x102010a010e01120116016001640165016c01c0050c050f0518051e0524052a05aa05ac05b005ec06ea06f006f60702075207540756075a079e090009040908090c0912094209460948094a095c095e096009fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq134 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1188 r) rfl
  let h24 := pos h (eq1189 r) rfl
  let h25 := pos h (eq1190 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq647 r) rfl
  let h31 := pos h (eq653 r) rfl
  let h32 := pos h (eq656 r) rfl
  let h33 := pos h (eq659 r) rfl
  let h34 := pos h (eq662 r) rfl
  let h35 := pos h (eq1153 r) rfl
  let h36 := pos h (eq1155 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq759 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 6 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_0_9_up r 4 h7 h8 h9)
    (cut6_9_z_up r 9 0 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_0_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_9_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_9p r 4 h26 h27 h28 h29)
    (cut0_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut0_9_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 0 9 h40)
    (cut9_4_z_up r 0 6 h41)
    (cut9_0_z_up r 0 4 h42)

theorem seed15893 (r : Model) : Yes (asgn r) (seeds 15893) :=
  moveClause r 15893 (sparseMask 0x102010a010e011201160160016401680169050c050f0518051e0524052a05aa05ac05ae06ea06f006f606fc075207540756075809740978097c0980098409ac09b009b209b409c209c409c609fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq181 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq130 r) rfl
  let h18 := pos h (eq134 r) rfl
  let h19 := pos h (eq136 r) rfl
  let h20 := pos h (eq138 r) rfl
  let h21 := pos h (eq140 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq647 r) rfl
  let h31 := pos h (eq653 r) rfl
  let h32 := pos h (eq656 r) rfl
  let h33 := pos h (eq659 r) rfl
  let h34 := pos h (eq662 r) rfl
  let h35 := pos h (eq1211 r) rfl
  let h36 := pos h (eq1213 r) rfl
  let h37 := pos h (eq1215 r) rfl
  let h38 := pos h (eq1217 r) rfl
  let h39 := pos h (eq1219 r) rfl
  fourTest r.q 6 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_0_10_up r 4 h7 h8 h9)
    (cut6_10_z_up r 10 0 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_0_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_10_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_10p r 4 h26 h27 h28 h29)
    (cut0_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut0_10_z_up r 4 0 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 0 10)
    (cut10_4_z_up r 0 6)
    (cut10_0_z_up r 0 4)

theorem seed15894 (r : Model) : Yes (asgn r) (seeds 15894) :=
  moveClause r 15894 (sparseMask 0x15d025c026002620264026602940296029802aa02ac02ae050f053c054005420544054605ac05ae05b005c205c405c60710071407160718075207560758075a077c077e078007d607d807da07dc07de081208160818081a0838083a083c0a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1037 r) rfl
  let h25 := pos h (eq1038 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq907 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq671 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq675 r) rfl
  let h34 := pos h (eq676 r) rfl
  let h35 := pos h (eq1004 r) rfl
  let h36 := pos h (eq1005 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq738 r) rfl
  let h44 := pos h (eq739 r) rfl
  let h45 := pos h (eq740 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 6 4 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_1_7_up r 4 h7 h8 h9)
    (cut6_7_z_up r 7 1 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_1_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_7_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_7p r 4 h26 h27 h28 h29)
    (cut1_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut1_7_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 1 7 h40 h41 h42)
    (cut7_4_z_up r 1 6 h43 h44 h45)
    (cut7_1_z_up r 1 4 h46 h47 h48)

theorem seed15895 (r : Model) : Yes (asgn r) (seeds 15895) :=
  moveClause r 15895 (sparseMask 0x161025c026002620264026602920296029802c002c2050f053c054005420544054605aa05ae05b005d805da0710071207160718075207540758075a078e079008860888088a088c088e08bc08c008c208c408de08e008e20a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1121 r) rfl
  let h24 := pos h (eq1122 r) rfl
  let h25 := pos h (eq1123 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq671 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq675 r) rfl
  let h34 := pos h (eq676 r) rfl
  let h35 := pos h (eq1092 r) rfl
  let h36 := pos h (eq1093 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq749 r) rfl
  let h43 := pos h (eq750 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 6 4 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_8_up r 6 h4 h5 h6)
    (cut6_1_8_up r 4 h7 h8 h9)
    (cut6_8_z_up r 8 1 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_1_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_8_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_8p r 4 h26 h27 h28 h29)
    (cut1_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut1_8_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 1 8 h40 h41)
    (cut8_4_z_up r 1 6 h42 h43)
    (cut8_1_z_up r 1 4 h44 h45)

theorem seed15896 (r : Model) : Yes (asgn r) (seeds 15896) :=
  moveClause r 15896 (sparseMask 0x165025c026002620264026602920294029802d4050f053c054005420544054605aa05ac05b005ec0710071207140718075207540756075a079e0918091a091c091e0920094209460948094a095c095e09600a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1188 r) rfl
  let h24 := pos h (eq1189 r) rfl
  let h25 := pos h (eq1190 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq671 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq675 r) rfl
  let h34 := pos h (eq676 r) rfl
  let h35 := pos h (eq1165 r) rfl
  let h36 := pos h (eq1166 r) rfl
  let h37 := pos h (eq1167 r) rfl
  let h38 := pos h (eq1168 r) rfl
  let h39 := pos h (eq1169 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq759 r) rfl
  let h42 := pos h (eq363 r) rfl
  fourTest r.q 6 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_1_9_up r 4 h7 h8 h9)
    (cut6_9_z_up r 9 1 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_1_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_9_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_9p r 4 h26 h27 h28 h29)
    (cut1_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut1_9_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 1 9 h40)
    (cut9_4_z_up r 1 6 h41)
    (cut9_1_z_up r 1 4 h42)

theorem seed15897 (r : Model) : Yes (asgn r) (seeds 15897) :=
  moveClause r 15897 (sparseMask 0x169025c0260026202640266029202940296050f053c054005420544054605aa05ac05ae071007120714071607520754075607580988098a098c098e099009ac09b009b209b409c209c409c60a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq331 r) rfl
  let h9 := pos h (eq332 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq671 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq675 r) rfl
  let h34 := pos h (eq676 r) rfl
  let h35 := pos h (eq1221 r) rfl
  let h36 := pos h (eq1222 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 6 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_1_10_up r 4 h7 h8 h9)
    (cut6_10_z_up r 10 1 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_1_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_10_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_10p r 4 h26 h27 h28 h29)
    (cut1_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut1_10_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_1_z_up r 1 4)

theorem seed15898 (r : Model) : Yes (asgn r) (seeds 15898) :=
  moveClause r 15898 (sparseMask 0x15d036a036e03700372037403a203a403a603b803ba03bc050f0558055c055e0560056205ac05ae05b005c205c405c60726072a072c072e075207560758075a077c077e078007ea07ec07ee07f007f2081208160818081a0838083a083c0aa10b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1037 r) rfl
  let h25 := pos h (eq1038 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq918 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq685 r) rfl
  let h31 := pos h (eq687 r) rfl
  let h32 := pos h (eq688 r) rfl
  let h33 := pos h (eq689 r) rfl
  let h34 := pos h (eq690 r) rfl
  let h35 := pos h (eq1014 r) rfl
  let h36 := pos h (eq1015 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq738 r) rfl
  let h44 := pos h (eq739 r) rfl
  let h45 := pos h (eq740 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 6 4 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_2_7_up r 4 h7 h8 h9)
    (cut6_7_z_up r 7 2 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_2_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_7_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_7p r 4 h26 h27 h28 h29)
    (cut2_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut2_7_z_up r 4 2 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 2 7 h40 h41 h42)
    (cut7_4_z_up r 2 6 h43 h44 h45)
    (cut7_2_z_up r 2 4 h46 h47 h48)

theorem seed15899 (r : Model) : Yes (asgn r) (seeds 15899) :=
  moveClause r 15899 (sparseMask 0x161036a036e03700372037403a003a403a603ce03d0050f0558055c055e0560056205aa05ae05b005d805da07260728072c072e075207540758075a078e07900898089a089c089e08a008bc08c008c208c408de08e008e20aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1121 r) rfl
  let h24 := pos h (eq1122 r) rfl
  let h25 := pos h (eq1123 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq685 r) rfl
  let h31 := pos h (eq687 r) rfl
  let h32 := pos h (eq688 r) rfl
  let h33 := pos h (eq689 r) rfl
  let h34 := pos h (eq690 r) rfl
  let h35 := pos h (eq1101 r) rfl
  let h36 := pos h (eq1102 r) rfl
  let h37 := pos h (eq1103 r) rfl
  let h38 := pos h (eq1104 r) rfl
  let h39 := pos h (eq1105 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq749 r) rfl
  let h43 := pos h (eq750 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  fourTest r.q 6 4 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_8_up r 6 h4 h5 h6)
    (cut6_2_8_up r 4 h7 h8 h9)
    (cut6_8_z_up r 8 2 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_2_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_8_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_8p r 4 h26 h27 h28 h29)
    (cut2_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut2_8_z_up r 4 2 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 2 8 h40 h41)
    (cut8_4_z_up r 2 6 h42 h43)
    (cut8_2_z_up r 2 4 h44 h45)

theorem seed15900 (r : Model) : Yes (asgn r) (seeds 15900) :=
  moveClause r 15900 (sparseMask 0x169036a036e03700372037403a003a203a4050f0558055c055e0560056205aa05ac05ae07260728072a072c0752075407560758099409960998099a099c09ac09b009b209b409c209c409c60ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq467 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq685 r) rfl
  let h31 := pos h (eq687 r) rfl
  let h32 := pos h (eq688 r) rfl
  let h33 := pos h (eq689 r) rfl
  let h34 := pos h (eq690 r) rfl
  let h35 := pos h (eq1227 r) rfl
  let h36 := pos h (eq1228 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 6 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_2_10_up r 4 h7 h8 h9)
    (cut6_10_z_up r 10 2 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_2_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_10_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_10p r 4 h26 h27 h28 h29)
    (cut2_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut2_10_z_up r 4 2 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 2 10)
    (cut10_4_z_up r 2 6)
    (cut10_2_z_up r 2 4)

theorem seed15901 (r : Model) : Yes (asgn r) (seeds 15901) :=
  moveClause r 15901 (sparseMask 0x15d047204760478047a047c04aa04ac04ae04c004c204c4050f05740578057a057c057e05ac05ae05b005c205c405c6073c074007420744075207560758075a077c077e078007fe0800080208040806081208160818081a0838083a083c0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1037 r) rfl
  let h25 := pos h (eq1038 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq929 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq699 r) rfl
  let h31 := pos h (eq701 r) rfl
  let h32 := pos h (eq702 r) rfl
  let h33 := pos h (eq703 r) rfl
  let h34 := pos h (eq704 r) rfl
  let h35 := pos h (eq1024 r) rfl
  let h36 := pos h (eq1025 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq738 r) rfl
  let h44 := pos h (eq739 r) rfl
  let h45 := pos h (eq740 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 6 4 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_3_7_up r 4 h7 h8 h9)
    (cut6_7_z_up r 7 3 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_3_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_7_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_7p r 4 h26 h27 h28 h29)
    (cut3_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut3_7_z_up r 4 3 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 3 7 h40 h41 h42)
    (cut7_4_z_up r 3 6 h43 h44 h45)
    (cut7_3_z_up r 3 4 h46 h47 h48)

theorem seed15902 (r : Model) : Yes (asgn r) (seeds 15902) :=
  moveClause r 15902 (sparseMask 0x165047204760478047a047c04a804aa04ae04ea050f05740578057a057c057e05aa05ac05b005ec073c073e07400744075207540756075a079e093409360938093a093c094209460948094a095c095e09600b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1188 r) rfl
  let h24 := pos h (eq1189 r) rfl
  let h25 := pos h (eq1190 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq699 r) rfl
  let h31 := pos h (eq701 r) rfl
  let h32 := pos h (eq702 r) rfl
  let h33 := pos h (eq703 r) rfl
  let h34 := pos h (eq704 r) rfl
  let h35 := pos h (eq1179 r) rfl
  let h36 := pos h (eq1180 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq759 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 6 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_3_9_up r 4 h7 h8 h9)
    (cut6_9_z_up r 9 3 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_3_6_up r 4 h17 h18 h19 h20 h21)
    (cut4_9_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_9p r 4 h26 h27 h28 h29)
    (cut3_4_z_6p r 4 h30 h31 h32 h33 h34)
    (cut3_9_z_up r 4 3 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 3 9 h40)
    (cut9_4_z_up r 3 6 h41)
    (cut9_3_z_up r 3 4 h42)

theorem seed15903 (r : Model) : Yes (asgn r) (seeds 15903) :=
  moveClause r 15903 (sparseMask 0x15d050f059205940596059805ac05ae05b005c205c405c6067e06800682068406960698069a06aa06ac06ae075207560758075a076a076c076e077c077e078007b108160818081a08260828082a082c0838083a083c0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq832 r) rfl
  let h18 := pos h (eq833 r) rfl
  let h19 := pos h (eq834 r) rfl
  let h20 := pos h (eq835 r) rfl
  let h21 := pos h (eq1036 r) rfl
  let h22 := pos h (eq1037 r) rfl
  let h23 := pos h (eq1038 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq714 r) rfl
  let h28 := pos h (eq715 r) rfl
  let h29 := pos h (eq716 r) rfl
  let h30 := pos h (eq717 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq959 r) rfl
  let h36 := pos h (eq960 r) rfl
  let h37 := pos h (eq961 r) rfl
  let h38 := pos h (eq738 r) rfl
  let h39 := pos h (eq739 r) rfl
  let h40 := pos h (eq740 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 6 4 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_5_7_up r 4 h7 h8 h9)
    (cut6_7_z_up r 7 5 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_5_6_up r 4 h17 h18 h19 h20)
    (cut4_7_6_5p r h21 h22 h23)
    (cut5_6_z_7p r 4 h24 h25 h26)
    (cut5_4_z_6p r 4 h27 h28 h29 h30)
    (cut5_7_z_up r 4 5 h31 h32 h33 h34)
    (cut7_6_z_up r 5 7 h35 h36 h37)
    (cut7_4_z_up r 5 6 h38 h39 h40)
    (cut7_5_z_up r 5 4 h41 h42 h43)

theorem seed15904 (r : Model) : Yes (asgn r) (seeds 15904) :=
  moveClause r 15904 (sparseMask 0x165050f05aa05ac05b005c205c405c605ec075207540756075a077c0780079e081208160818081a0838083c0856090509420948094a095e0960096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1034 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq1190 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq738 r) rfl
  let h25 := pos h (eq739 r) rfl
  let h26 := pos h (eq740 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1205 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1068 r) rfl
  fourTest r.q 6 4 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_7_9_up r 4 h7 h8)
    (cut6_9_z_7p r 9 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut4_7_6_up r 4 h15 h16 h17 h18)
    (cut4_9_6_7p r h19 h20 h21)
    (cut7_6_z_9p r 4 h22 h23)
    (cut7_4_z_up r 4 6 h24 h25 h26)
    (cut7_9_z_up r 4 7 h27 h28)
    (cut9_6_z_up r 7 9 h29)
    (cut9_4_z_up r 7 6 h30)
    (cut9_7_z_up r 7 4 h31)

theorem seed15905 (r : Model) : Yes (asgn r) (seeds 15905) :=
  moveClause r 15905 (sparseMask 0x169050f05aa05ac05ae05c205c405c60752075407560758077c077e081208160818081a0838083a097909ac09b209b409c409c609ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq1034 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1242 r) rfl
  let h21 := pos h (eq1243 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq738 r) rfl
  let h25 := pos h (eq739 r) rfl
  let h26 := pos h (eq740 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 6 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_7_10_up r 4 h7 h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut4_7_6_up r 4 h15 h16 h17 h18)
    (cut4_10_6_7p r h19 h20 h21)
    (cut7_6_z_10p r 4 h22 h23)
    (cut7_4_z_up r 4 6 h24 h25 h26)
    (cut7_10_z_up r 4 7 h27 h28)
    (cut10_6_z_up r 7 10)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)

theorem seed15906 (r : Model) : Yes (asgn r) (seeds 15906) :=
  moveClause r 15906 (sparseMask 0x15d050f05ac05ae05b005c405c605d805da075207560758075a077e0780078e079007bb08120818081a083a083c0848084a08bc08c008c208c408e008e208ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1119 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq1034 r) rfl
  let h20 := pos h (eq1037 r) rfl
  let h21 := pos h (eq1038 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq750 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq960 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq739 r) rfl
  let h31 := pos h (eq740 r) rfl
  let h32 := pos h (eq1143 r) rfl
  let h33 := pos h (eq1144 r) rfl
  fourTest r.q 6 4 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 4 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut4_8_6_up r 4 h15 h16 h17 h18)
    (cut4_7_6_8p r h19 h20 h21)
    (cut8_6_z_up r 4 7 h22 h23)
    (cut8_4_z_up r 4 6 h24 h25)
    (cut8_7_z_up r 4 8 h26 h27)
    (cut7_6_8_up r 7 h28 h29)
    (cut7_4_8_up r 6 h30 h31)
    (cut7_8_z_up r 8 4 h32 h33)

theorem seed15907 (r : Model) : Yes (asgn r) (seeds 15907) :=
  moveClause r 15907 (sparseMask 0x165050f05aa05ac05b005d805da05ec075207540756075a0790079e08bc08c008c208c408de08e208f6090909420946094a095c0960096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1119 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1188 r) rfl
  let h21 := pos h (eq1190 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq749 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq1208 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1148 r) rfl
  fourTest r.q 6 4 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_8_9_up r 4 h7 h8)
    (cut6_9_z_8p r 9 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut4_8_6_up r 4 h15 h16 h17 h18)
    (cut4_9_6_8p r h19 h20 h21)
    (cut8_6_z_9p r 4 h22)
    (cut8_4_z_up r 4 6 h23 h24)
    (cut8_9_z_up r 4 8 h25)
    (cut9_6_z_up r 8 9 h26)
    (cut9_4_z_up r 8 6 h27)
    (cut9_8_z_up r 8 4 h28)

theorem seed15908 (r : Model) : Yes (asgn r) (seeds 15908) :=
  moveClause r 15908 (sparseMask 0x169050f05aa05ac05ae05d805da0752075407560758078e08bc08c008c208c408de08e0097d09ac09b009b409c209c609d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq1119 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1241 r) rfl
  let h21 := pos h (eq1243 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq749 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 6 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_8_10_up r 4 h7 h8)
    (cut6_10_z_8p r 10 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut4_8_6_up r 4 h15 h16 h17 h18)
    (cut4_10_6_8p r h19 h20 h21)
    (cut8_6_z_10p r 4 h22)
    (cut8_4_z_up r 4 6 h23 h24)
    (cut8_10_z_up r 4 8 h25)
    (cut10_6_z_up r 8 10)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed15909 (r : Model) : Yes (asgn r) (seeds 15909) :=
  moveClause r 15909 (sparseMask 0x15d050f05ac05ae05b005c205c605ec075207560758075a077c0780079e07c108120816081a0838083c0856094209460948094a095e0960096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1186 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq1034 r) rfl
  let h20 := pos h (eq1036 r) rfl
  let h21 := pos h (eq1038 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq738 r) rfl
  let h28 := pos h (eq740 r) rfl
  let h29 := pos h (eq1204 r) rfl
  let h30 := pos h (eq1205 r) rfl
  fourTest r.q 6 4 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 4 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut4_9_6_up r 4 h15 h16 h17 h18)
    (cut4_7_6_9p r h19 h20 h21)
    (cut9_6_z_up r 4 7 h22)
    (cut9_4_z_up r 4 6 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut7_6_9_up r 7 h25 h26)
    (cut7_4_9_up r 6 h27 h28)
    (cut7_9_z_up r 9 4 h29 h30)

theorem seed15910 (r : Model) : Yes (asgn r) (seeds 15910) :=
  moveClause r 15910 (sparseMask 0x169050f05aa05ac05ae05ec0752075407560758094209460948094a095c095e098109ac09b009b209c209c40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq1186 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1241 r) rfl
  let h21 := pos h (eq1242 r) rfl
  let h22 := pos h (eq759 r) rfl
  fourTest r.q 6 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_4_10_up r 6 h4 h5 h6)
    (cut6_9_10_up r 4 h7 h8)
    (cut6_10_z_9p r 10 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut4_9_6_up r 4 h15 h16 h17 h18)
    (cut4_10_6_9p r h19 h20 h21)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h22)
    (cut9_10_z_up r 4 9)
    (cut10_6_z_up r 9 10)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed15911 (r : Model) : Yes (asgn r) (seeds 15911) :=
  moveClause r 15911 (sparseMask 0x15d050f05ac05ae05b005c205c4075207560758075a077c077e07c70812081608180838083a09ac09b009b209b409c409c609ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq727 r) rfl
  let h5 := pos h (eq728 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1239 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq1034 r) rfl
  let h20 := pos h (eq1036 r) rfl
  let h21 := pos h (eq1037 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq738 r) rfl
  let h25 := pos h (eq739 r) rfl
  let h26 := pos h (eq1254 r) rfl
  let h27 := pos h (eq1255 r) rfl
  fourTest r.q 6 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_4_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 4 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut4_10_6_up r 4 h15 h16 h17 h18)
    (cut4_7_6_10p r h19 h20 h21)
    (cut10_6_z_up r 4 7)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut7_6_10_up r 7 h22 h23)
    (cut7_4_10_up r 6 h24 h25)
    (cut7_10_z_up r 10 4 h26 h27)

theorem seed15912 (r : Model) : Yes (asgn r) (seeds 15912) :=
  moveClause r 15912 (sparseMask 0x165050f05aa05ac05b0075207540756075a090f094209460948095c095e09ac09b009b209b409c209c40b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq726 r) rfl
  let h5 := pos h (eq727 r) rfl
  let h6 := pos h (eq729 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1239 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1188 r) rfl
  let h21 := pos h (eq1189 r) rfl
  fourTest r.q 6 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_4_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 4 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut4_10_6_up r 4 h15 h16 h17 h18)
    (cut4_9_6_10p r h19 h20 h21)
    (cut10_6_z_up r 4 9)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)

theorem seed15913 (r : Model) : Yes (asgn r) (seeds 15913) :=
  moveClause r 15913 (sparseMask 0x330138013c01400144015d01640168016c0186018a018e060906120618061e062406960698069a06aa06ac06ae06f606fc0702076a076c076e077c077e078007b807be07c407ca0828082a082c0838083a083c0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq163 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq892 r) rfl
  let h24 := pos h (eq895 r) rfl
  let h25 := pos h (eq898 r) rfl
  let h26 := pos h (eq778 r) rfl
  let h27 := pos h (eq781 r) rfl
  let h28 := pos h (eq784 r) rfl
  let h29 := pos h (eq787 r) rfl
  let h30 := pos h (eq989 r) rfl
  let h31 := pos h (eq992 r) rfl
  let h32 := pos h (eq995 r) rfl
  let h33 := pos h (eq998 r) rfl
  let h34 := pos h (eq959 r) rfl
  let h35 := pos h (eq960 r) rfl
  let h36 := pos h (eq961 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq196 r) rfl
  let h41 := pos h (eq198 r) rfl
  let h42 := pos h (eq200 r) rfl
  fourTest r.q 6 5 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_0_7_up r 5 h7 h8 h9)
    (cut6_7_z_up r 7 0 h10 h11 h12)
    (cut5_6_z_7p r 6 h13 h14 h15)
    (cut5_0_6_up r 5 h16 h17 h18 h19)
    (cut5_7_6_up r 0 h20 h21 h22)
    (cut0_6_5_7p r h23 h24 h25)
    (cut0_5_z_6p r 5 h26 h27 h28 h29)
    (cut0_7_5_up r 0 h30 h31 h32 h33)
    (cut7_6_z_up r 0 7 h34 h35 h36)
    (cut7_5_z_up r 0 6 h37 h38 h39)
    (cut7_0_z_up r 0 5 h40 h41 h42)

theorem seed15914 (r : Model) : Yes (asgn r) (seeds 15914) :=
  moveClause r 15914 (sparseMask 0x330138013c01400144016001610168016c01a601aa060906120618061e062406940698069a06be06c006f006fc07020768076c076e078e0790086c08700876087c08d008d208d408de08e008e20c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq163 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq895 r) rfl
  let h25 := pos h (eq898 r) rfl
  let h26 := pos h (eq778 r) rfl
  let h27 := pos h (eq781 r) rfl
  let h28 := pos h (eq784 r) rfl
  let h29 := pos h (eq787 r) rfl
  let h30 := pos h (eq1079 r) rfl
  let h31 := pos h (eq1081 r) rfl
  let h32 := pos h (eq1084 r) rfl
  let h33 := pos h (eq1087 r) rfl
  let h34 := pos h (eq968 r) rfl
  let h35 := pos h (eq969 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  let h38 := pos h (eq212 r) rfl
  let h39 := pos h (eq214 r) rfl
  fourTest r.q 6 5 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_0_8_up r 5 h7 h8 h9)
    (cut6_8_z_up r 8 0 h10 h11 h12)
    (cut5_6_z_8p r 6 h13 h14 h15)
    (cut5_0_6_up r 5 h16 h17 h18 h19)
    (cut5_8_6_up r 0 h20 h21 h22)
    (cut0_6_5_8p r h23 h24 h25)
    (cut0_5_z_6p r 5 h26 h27 h28 h29)
    (cut0_8_5_up r 0 h30 h31 h32 h33)
    (cut8_6_z_up r 0 8 h34 h35)
    (cut8_5_z_up r 0 6 h36 h37)
    (cut8_0_z_up r 0 5 h38 h39)

theorem seed15915 (r : Model) : Yes (asgn r) (seeds 15915) :=
  moveClause r 15915 (sparseMask 0x330138013c01400144016001640165016c01c0060906120618061e062406940696069a06d006f006f607020768076a076e079e09040908090c0912095209540956095c095e09600c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq179 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq950 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq157 r) rfl
  let h17 := pos h (eq159 r) rfl
  let h18 := pos h (eq161 r) rfl
  let h19 := pos h (eq163 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq898 r) rfl
  let h26 := pos h (eq778 r) rfl
  let h27 := pos h (eq781 r) rfl
  let h28 := pos h (eq784 r) rfl
  let h29 := pos h (eq787 r) rfl
  let h30 := pos h (eq1155 r) rfl
  let h31 := pos h (eq1157 r) rfl
  let h32 := pos h (eq1159 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 6 5 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_9_up r 6 h4 h5 h6)
    (cut6_0_9_up r 5 h7 h8 h9)
    (cut6_9_z_up r 9 0 h10 h11 h12)
    (cut5_6_z_9p r 6 h13 h14 h15)
    (cut5_0_6_up r 5 h16 h17 h18 h19)
    (cut5_9_6_up r 0 h20 h21 h22)
    (cut0_6_5_9p r h23 h24 h25)
    (cut0_5_z_6p r 5 h26 h27 h28 h29)
    (cut0_9_5_up r 0 h30 h31 h32 h33)
    (cut9_6_z_up r 0 9 h34)
    (cut9_5_z_up r 0 6 h35)
    (cut9_0_z_up r 0 5 h36)

theorem seed15916 (r : Model) : Yes (asgn r) (seeds 15916) :=
  moveClause r 15916 (sparseMask 0x15d01df027a027c027e028002940296029802aa02ac02ae060906360638063a063c06960698069a06aa06ac06ae071407160718076a076c076e077c077e078007d807da07dc07de0828082a082c0838083a083c0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq321 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq907 r) rfl
  let h24 := pos h (eq908 r) rfl
  let h25 := pos h (eq909 r) rfl
  let h26 := pos h (eq796 r) rfl
  let h27 := pos h (eq797 r) rfl
  let h28 := pos h (eq798 r) rfl
  let h29 := pos h (eq799 r) rfl
  let h30 := pos h (eq1005 r) rfl
  let h31 := pos h (eq1006 r) rfl
  let h32 := pos h (eq1007 r) rfl
  let h33 := pos h (eq1008 r) rfl
  let h34 := pos h (eq959 r) rfl
  let h35 := pos h (eq960 r) rfl
  let h36 := pos h (eq961 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq342 r) rfl
  let h41 := pos h (eq343 r) rfl
  let h42 := pos h (eq344 r) rfl
  fourTest r.q 6 5 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_1_7_up r 5 h7 h8 h9)
    (cut6_7_z_up r 7 1 h10 h11 h12)
    (cut5_6_z_7p r 6 h13 h14 h15)
    (cut5_1_6_up r 5 h16 h17 h18 h19)
    (cut5_7_6_up r 1 h20 h21 h22)
    (cut1_6_5_7p r h23 h24 h25)
    (cut1_5_z_6p r 5 h26 h27 h28 h29)
    (cut1_7_5_up r 1 h30 h31 h32 h33)
    (cut7_6_z_up r 1 7 h34 h35 h36)
    (cut7_5_z_up r 1 6 h37 h38 h39)
    (cut7_1_z_up r 1 5 h40 h41 h42)

theorem seed15917 (r : Model) : Yes (asgn r) (seeds 15917) :=
  moveClause r 15917 (sparseMask 0x16101df027a027c027e028002920296029802c002c2060906360638063a063c06940698069a06be06c00712071607180768076c076e078e07900888088a088c088e08d008d208d408de08e008e20a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq321 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq908 r) rfl
  let h25 := pos h (eq909 r) rfl
  let h26 := pos h (eq796 r) rfl
  let h27 := pos h (eq797 r) rfl
  let h28 := pos h (eq798 r) rfl
  let h29 := pos h (eq799 r) rfl
  let h30 := pos h (eq1093 r) rfl
  let h31 := pos h (eq1094 r) rfl
  let h32 := pos h (eq1095 r) rfl
  let h33 := pos h (eq1096 r) rfl
  let h34 := pos h (eq968 r) rfl
  let h35 := pos h (eq969 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  let h38 := pos h (eq353 r) rfl
  let h39 := pos h (eq354 r) rfl
  fourTest r.q 6 5 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_1_8_up r 5 h7 h8 h9)
    (cut6_8_z_up r 8 1 h10 h11 h12)
    (cut5_6_z_8p r 6 h13 h14 h15)
    (cut5_1_6_up r 5 h16 h17 h18 h19)
    (cut5_8_6_up r 1 h20 h21 h22)
    (cut1_6_5_8p r h23 h24 h25)
    (cut1_5_z_6p r 5 h26 h27 h28 h29)
    (cut1_8_5_up r 1 h30 h31 h32 h33)
    (cut8_6_z_up r 1 8 h34 h35)
    (cut8_5_z_up r 1 6 h36 h37)
    (cut8_1_z_up r 1 5 h38 h39)

theorem seed15918 (r : Model) : Yes (asgn r) (seeds 15918) :=
  moveClause r 15918 (sparseMask 0x15d02f30388038a038c038e03a203a403a603b803ba03bc0609064e06500652065406960698069a06aa06ac06ae072a072c072e076a076c076e077c077e078007ec07ee07f007f20828082a082c0838083a083c0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq456 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq918 r) rfl
  let h24 := pos h (eq919 r) rfl
  let h25 := pos h (eq920 r) rfl
  let h26 := pos h (eq808 r) rfl
  let h27 := pos h (eq809 r) rfl
  let h28 := pos h (eq810 r) rfl
  let h29 := pos h (eq811 r) rfl
  let h30 := pos h (eq1015 r) rfl
  let h31 := pos h (eq1016 r) rfl
  let h32 := pos h (eq1017 r) rfl
  let h33 := pos h (eq1018 r) rfl
  let h34 := pos h (eq959 r) rfl
  let h35 := pos h (eq960 r) rfl
  let h36 := pos h (eq961 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq477 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  fourTest r.q 6 5 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_2_7_up r 5 h7 h8 h9)
    (cut6_7_z_up r 7 2 h10 h11 h12)
    (cut5_6_z_7p r 6 h13 h14 h15)
    (cut5_2_6_up r 5 h16 h17 h18 h19)
    (cut5_7_6_up r 2 h20 h21 h22)
    (cut2_6_5_7p r h23 h24 h25)
    (cut2_5_z_6p r 5 h26 h27 h28 h29)
    (cut2_7_5_up r 2 h30 h31 h32 h33)
    (cut7_6_z_up r 2 7 h34 h35 h36)
    (cut7_5_z_up r 2 6 h37 h38 h39)
    (cut7_2_z_up r 2 5 h40 h41 h42)

theorem seed15919 (r : Model) : Yes (asgn r) (seeds 15919) :=
  moveClause r 15919 (sparseMask 0x16102f30388038a038c038e03a003a403a603ce03d00609064e06500652065406940698069a06be06c00728072c072e0768076c076e078e0790089a089c089e08a008d008d208d408de08e008e20aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq456 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq919 r) rfl
  let h25 := pos h (eq920 r) rfl
  let h26 := pos h (eq808 r) rfl
  let h27 := pos h (eq809 r) rfl
  let h28 := pos h (eq810 r) rfl
  let h29 := pos h (eq811 r) rfl
  let h30 := pos h (eq1102 r) rfl
  let h31 := pos h (eq1103 r) rfl
  let h32 := pos h (eq1104 r) rfl
  let h33 := pos h (eq1105 r) rfl
  let h34 := pos h (eq968 r) rfl
  let h35 := pos h (eq969 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  let h38 := pos h (eq488 r) rfl
  let h39 := pos h (eq489 r) rfl
  fourTest r.q 6 5 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_2_8_up r 5 h7 h8 h9)
    (cut6_8_z_up r 8 2 h10 h11 h12)
    (cut5_6_z_8p r 6 h13 h14 h15)
    (cut5_2_6_up r 5 h16 h17 h18 h19)
    (cut5_8_6_up r 2 h20 h21 h22)
    (cut2_6_5_8p r h23 h24 h25)
    (cut2_5_z_6p r 5 h26 h27 h28 h29)
    (cut2_8_5_up r 2 h30 h31 h32 h33)
    (cut8_6_z_up r 2 8 h34 h35)
    (cut8_5_z_up r 2 6 h36 h37)
    (cut8_2_z_up r 2 5 h38 h39)

theorem seed15920 (r : Model) : Yes (asgn r) (seeds 15920) :=
  moveClause r 15920 (sparseMask 0x16502f30388038a038c038e03a003a203a603e20609064e06500652065406940696069a06d00728072a072e0768076a076e079e0928092a092c092e095209540956095c095e09600aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq950 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq456 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq920 r) rfl
  let h26 := pos h (eq808 r) rfl
  let h27 := pos h (eq809 r) rfl
  let h28 := pos h (eq810 r) rfl
  let h29 := pos h (eq811 r) rfl
  let h30 := pos h (eq1173 r) rfl
  let h31 := pos h (eq1174 r) rfl
  let h32 := pos h (eq1175 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 6 5 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_9_up r 6 h4 h5 h6)
    (cut6_2_9_up r 5 h7 h8 h9)
    (cut6_9_z_up r 9 2 h10 h11 h12)
    (cut5_6_z_9p r 6 h13 h14 h15)
    (cut5_2_6_up r 5 h16 h17 h18 h19)
    (cut5_9_6_up r 2 h20 h21 h22)
    (cut2_6_5_9p r h23 h24 h25)
    (cut2_5_z_6p r 5 h26 h27 h28 h29)
    (cut2_9_5_up r 2 h30 h31 h32 h33)
    (cut9_6_z_up r 2 9 h34)
    (cut9_5_z_up r 2 6 h35)
    (cut9_2_z_up r 2 5 h36)

theorem seed15921 (r : Model) : Yes (asgn r) (seeds 15921) :=
  moveClause r 15921 (sparseMask 0x1610401049004920494049604a804ac04ae04d604d8060906660668066a066c06940698069a06be06c0073e074207440768076c076e078e079008ac08ae08b008b208d008d208d408de08e008e20b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq588 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq930 r) rfl
  let h25 := pos h (eq931 r) rfl
  let h26 := pos h (eq820 r) rfl
  let h27 := pos h (eq821 r) rfl
  let h28 := pos h (eq822 r) rfl
  let h29 := pos h (eq823 r) rfl
  let h30 := pos h (eq1111 r) rfl
  let h31 := pos h (eq1112 r) rfl
  let h32 := pos h (eq1113 r) rfl
  let h33 := pos h (eq1114 r) rfl
  let h34 := pos h (eq968 r) rfl
  let h35 := pos h (eq969 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  let h38 := pos h (eq620 r) rfl
  let h39 := pos h (eq621 r) rfl
  fourTest r.q 6 5 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_3_8_up r 5 h7 h8 h9)
    (cut6_8_z_up r 8 3 h10 h11 h12)
    (cut5_6_z_8p r 6 h13 h14 h15)
    (cut5_3_6_up r 5 h16 h17 h18 h19)
    (cut5_8_6_up r 3 h20 h21 h22)
    (cut3_6_5_8p r h23 h24 h25)
    (cut3_5_z_6p r 5 h26 h27 h28 h29)
    (cut3_8_5_up r 3 h30 h31 h32 h33)
    (cut8_6_z_up r 3 8 h34 h35)
    (cut8_5_z_up r 3 6 h36 h37)
    (cut8_3_z_up r 3 5 h38 h39)

theorem seed15922 (r : Model) : Yes (asgn r) (seeds 15922) :=
  moveClause r 15922 (sparseMask 0x1650401049004920494049604a804aa04ae04ea060906660668066a066c06940696069a06d0073e074007440768076a076e079e09360938093a093c095209540956095c095e09600b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq950 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq588 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq931 r) rfl
  let h26 := pos h (eq820 r) rfl
  let h27 := pos h (eq821 r) rfl
  let h28 := pos h (eq822 r) rfl
  let h29 := pos h (eq823 r) rfl
  let h30 := pos h (eq1180 r) rfl
  let h31 := pos h (eq1181 r) rfl
  let h32 := pos h (eq1182 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 6 5 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_9_up r 6 h4 h5 h6)
    (cut6_3_9_up r 5 h7 h8 h9)
    (cut6_9_z_up r 9 3 h10 h11 h12)
    (cut5_6_z_9p r 6 h13 h14 h15)
    (cut5_3_6_up r 5 h16 h17 h18 h19)
    (cut5_9_6_up r 3 h20 h21 h22)
    (cut3_6_5_9p r h23 h24 h25)
    (cut3_5_z_6p r 5 h26 h27 h28 h29)
    (cut3_9_5_up r 3 h30 h31 h32 h33)
    (cut9_6_z_up r 3 9 h34)
    (cut9_5_z_up r 3 6 h35)
    (cut9_3_z_up r 3 5 h36)

theorem seed15923 (r : Model) : Yes (asgn r) (seeds 15923) :=
  moveClause r 15923 (sparseMask 0x1690401049004920494049604a804aa04ac060906660668066a066c069406960698073e074007420768076a076c09a209a409a609a809ba09bc09be09c209c409c60b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq599 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq950 r) rfl
  let h15 := pos h (eq951 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq588 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq820 r) rfl
  let h27 := pos h (eq821 r) rfl
  let h28 := pos h (eq822 r) rfl
  let h29 := pos h (eq823 r) rfl
  let h30 := pos h (eq1234 r) rfl
  let h31 := pos h (eq1235 r) rfl
  let h32 := pos h (eq1236 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 6 5 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_10_up r 6 h4 h5 h6)
    (cut6_3_10_up r 5 h7 h8 h9)
    (cut6_10_z_up r 10 3 h10 h11 h12)
    (cut5_6_z_10p r 6 h13 h14 h15)
    (cut5_3_6_up r 5 h16 h17 h18 h19)
    (cut5_10_6_up r 3 h20 h21 h22)
    (cut3_6_5_10p r h23 h24 h25)
    (cut3_5_z_6p r 5 h26 h27 h28 h29)
    (cut3_10_5_up r 3 h30 h31 h32 h33)
    (cut10_6_z_up r 3 10)
    (cut10_5_z_up r 3 6)
    (cut10_3_z_up r 3 5)

theorem seed15924 (r : Model) : Yes (asgn r) (seeds 15924) :=
  moveClause r 15924 (sparseMask 0x165060906940696069a06aa06ac06ae06d00768076a076e077c0780079e07b10828082a082c0838083c0856090509540956095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1045 r) rfl
  let h15 := pos h (eq1046 r) rfl
  let h16 := pos h (eq1047 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq1196 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq961 r) rfl
  let h21 := pos h (eq854 r) rfl
  let h22 := pos h (eq855 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq1204 r) rfl
  let h25 := pos h (eq1205 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1068 r) rfl
  fourTest r.q 6 5 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_9_up r 6 h4 h5 h6)
    (cut6_7_9_up r 5 h7 h8)
    (cut6_9_z_7p r 9 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut5_7_6_up r 5 h14 h15 h16)
    (cut5_9_6_7p r h17 h18)
    (cut7_6_z_9p r 5 h19 h20)
    (cut7_5_z_up r 5 6 h21 h22 h23)
    (cut7_9_z_up r 5 7 h24 h25)
    (cut9_6_z_up r 7 9 h26)
    (cut9_5_z_up r 7 6 h27)
    (cut9_7_z_up r 7 5 h28)

theorem seed15925 (r : Model) : Yes (asgn r) (seeds 15925) :=
  moveClause r 15925 (sparseMask 0x169060906940696069806aa06ac06ae0768076a076c077c077e07b10828082a082c0838083a097909bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq1045 r) rfl
  let h15 := pos h (eq1046 r) rfl
  let h16 := pos h (eq1047 r) rfl
  let h17 := pos h (eq1247 r) rfl
  let h18 := pos h (eq1248 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq854 r) rfl
  let h22 := pos h (eq855 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq1254 r) rfl
  let h25 := pos h (eq1255 r) rfl
  fourTest r.q 6 5 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_10_up r 6 h4 h5 h6)
    (cut6_7_10_up r 5 h7 h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut5_7_6_up r 5 h14 h15 h16)
    (cut5_10_6_7p r h17 h18)
    (cut7_6_z_10p r 5 h19 h20)
    (cut7_5_z_up r 5 6 h21 h22 h23)
    (cut7_10_z_up r 5 7 h24 h25)
    (cut10_6_z_up r 7 10)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)

theorem seed15926 (r : Model) : Yes (asgn r) (seeds 15926) :=
  moveClause r 15926 (sparseMask 0x15d060906960698069a06ac06ae06be06c0076a076c076e077e0780078e079007bb082a082c083a083c0848084a086508d008d208d408e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1129 r) rfl
  let h15 := pos h (eq1130 r) rfl
  let h16 := pos h (eq1131 r) rfl
  let h17 := pos h (eq1046 r) rfl
  let h18 := pos h (eq1047 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq1061 r) rfl
  let h24 := pos h (eq1062 r) rfl
  let h25 := pos h (eq960 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq855 r) rfl
  let h28 := pos h (eq856 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1144 r) rfl
  fourTest r.q 6 5 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 5 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut5_8_6_up r 5 h14 h15 h16)
    (cut5_7_6_8p r h17 h18)
    (cut8_6_z_up r 5 7 h19 h20)
    (cut8_5_z_up r 5 6 h21 h22)
    (cut8_7_z_up r 5 8 h23 h24)
    (cut7_6_8_up r 7 h25 h26)
    (cut7_5_8_up r 6 h27 h28)
    (cut7_8_z_up r 8 5 h29 h30)

theorem seed15927 (r : Model) : Yes (asgn r) (seeds 15927) :=
  moveClause r 15927 (sparseMask 0x169060906940696069806be06c00768076a076c078e086508d008d208d408de08e0097d09ba09be09c209c609d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq1129 r) rfl
  let h15 := pos h (eq1130 r) rfl
  let h16 := pos h (eq1131 r) rfl
  let h17 := pos h (eq1246 r) rfl
  let h18 := pos h (eq1248 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq864 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 6 5 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_10_up r 6 h4 h5 h6)
    (cut6_8_10_up r 5 h7 h8)
    (cut6_10_z_8p r 10 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut5_8_6_up r 5 h14 h15 h16)
    (cut5_10_6_8p r h17 h18)
    (cut8_6_z_10p r 5 h19)
    (cut8_5_z_up r 5 6 h20 h21)
    (cut8_10_z_up r 5 8 h22)
    (cut10_6_z_up r 8 10)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)

theorem seed15928 (r : Model) : Yes (asgn r) (seeds 15928) :=
  moveClause r 15928 (sparseMask 0x15d060906960698069a06aa06ae06d0076a076c076e077c0780079e07c10828082c0838083c085608fd095209540956095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1194 r) rfl
  let h15 := pos h (eq1195 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1045 r) rfl
  let h18 := pos h (eq1047 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq854 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq1204 r) rfl
  let h27 := pos h (eq1205 r) rfl
  fourTest r.q 6 5 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 5 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut5_9_6_up r 5 h14 h15 h16)
    (cut5_7_6_9p r h17 h18)
    (cut9_6_z_up r 5 7 h19)
    (cut9_5_z_up r 5 6 h20)
    (cut9_7_z_up r 5 9 h21)
    (cut7_6_9_up r 7 h22 h23)
    (cut7_5_9_up r 6 h24 h25)
    (cut7_9_z_up r 9 5 h26 h27)

theorem seed15929 (r : Model) : Yes (asgn r) (seeds 15929) :=
  moveClause r 15929 (sparseMask 0x161060906940698069a06c006d00768076c076e0790079e087308d008d408de08e208f608fd095209540956095c0960096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1194 r) rfl
  let h15 := pos h (eq1195 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1129 r) rfl
  let h18 := pos h (eq1131 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq865 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 6 5 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_9_8_up r 5 h7 h8)
    (cut6_8_z_9p r 8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut5_9_6_up r 5 h14 h15 h16)
    (cut5_8_6_9p r h17 h18)
    (cut9_6_z_up r 5 8 h19)
    (cut9_5_z_up r 5 6 h20)
    (cut9_8_z_up r 5 9 h21)
    (cut8_6_9_up r 8 h22)
    (cut8_5_9_up r 6 h23)
    (cut8_9_z_up r 9 5 h24)

theorem seed15930 (r : Model) : Yes (asgn r) (seeds 15930) :=
  moveClause r 15930 (sparseMask 0x169060906940696069806d00768076a076c08fd095209540956095c095e098109ba09bc09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq1194 r) rfl
  let h15 := pos h (eq1195 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1246 r) rfl
  let h18 := pos h (eq1247 r) rfl
  let h19 := pos h (eq873 r) rfl
  fourTest r.q 6 5 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_5_10_up r 6 h4 h5 h6)
    (cut6_9_10_up r 5 h7 h8)
    (cut6_10_z_9p r 10 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut5_9_6_up r 5 h14 h15 h16)
    (cut5_10_6_9p r h17 h18)
    (cut9_6_z_10p r 5)
    (cut9_5_z_up r 5 6 h19)
    (cut9_10_z_up r 5 9)
    (cut10_6_z_up r 9 10)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)

theorem seed15931 (r : Model) : Yes (asgn r) (seeds 15931) :=
  moveClause r 15931 (sparseMask 0x15d060906960698069a06aa06ac076a076c076e077c077e07c70828082a0838083a097109ba09bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq844 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1246 r) rfl
  let h15 := pos h (eq1247 r) rfl
  let h16 := pos h (eq1248 r) rfl
  let h17 := pos h (eq1045 r) rfl
  let h18 := pos h (eq1046 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq854 r) rfl
  let h22 := pos h (eq855 r) rfl
  let h23 := pos h (eq1254 r) rfl
  let h24 := pos h (eq1255 r) rfl
  fourTest r.q 6 5 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 5 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut5_10_6_up r 5 h14 h15 h16)
    (cut5_7_6_10p r h17 h18)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut7_6_10_up r 7 h19 h20)
    (cut7_5_10_up r 6 h21 h22)
    (cut7_10_z_up r 10 5 h23 h24)

theorem seed15932 (r : Model) : Yes (asgn r) (seeds 15932) :=
  moveClause r 15932 (sparseMask 0x161060906940698069a06be0768076c076e078e087908d008d208de08e0097109ba09bc09be09c209c609d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq845 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1137 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1246 r) rfl
  let h15 := pos h (eq1247 r) rfl
  let h16 := pos h (eq1248 r) rfl
  let h17 := pos h (eq1129 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq864 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 6 5 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_8_up r 6 h4 h5 h6)
    (cut6_10_8_up r 5 h7 h8)
    (cut6_8_z_10p r 8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut5_10_6_up r 5 h14 h15 h16)
    (cut5_8_6_10p r h17 h18)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut8_6_10_up r 8 h19)
    (cut8_5_10_up r 6 h20)
    (cut8_10_z_up r 10 5 h21)

theorem seed15933 (r : Model) : Yes (asgn r) (seeds 15933) :=
  moveClause r 15933 (sparseMask 0x165060906940696069a0768076a076e090f09520954095c095e097109ba09bc09be09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq843 r) rfl
  let h5 := pos h (eq844 r) rfl
  let h6 := pos h (eq846 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq1246 r) rfl
  let h15 := pos h (eq1247 r) rfl
  let h16 := pos h (eq1248 r) rfl
  let h17 := pos h (eq1194 r) rfl
  let h18 := pos h (eq1195 r) rfl
  fourTest r.q 6 5 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_5_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 5 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut5_10_6_up r 5 h14 h15 h16)
    (cut5_9_6_10p r h17 h18)
    (cut10_6_z_up r 5 9)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)

theorem seed15934 (r : Model) : Yes (asgn r) (seeds 15934) :=
  moveClause r 15934 (sparseMask 0x4701610168016c0186018a018e01a601aa06ea06fc0702077e0780078e079007b407b507be07c407ca083a083c0848084a0868086c0876087c08de08e008e208ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1054 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq183 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq960 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq196 r) rfl
  let h14 := pos h (eq198 r) rfl
  let h15 := pos h (eq200 r) rfl
  let h16 := pos h (eq1143 r) rfl
  let h17 := pos h (eq1144 r) rfl
  let h18 := pos h (eq886 r) rfl
  let h19 := pos h (eq895 r) rfl
  let h20 := pos h (eq898 r) rfl
  let h21 := pos h (eq987 r) rfl
  let h22 := pos h (eq992 r) rfl
  let h23 := pos h (eq995 r) rfl
  let h24 := pos h (eq998 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1084 r) rfl
  let h28 := pos h (eq1087 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  fourTest r.q 6 7 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_8_up r 6 h4 h5)
    (cut6_0_8_7p r h6 h7)
    (cut6_8_z_up r 8 0 h8 h9 h10)
    (cut7_6_z_8p r 6 h11 h12)
    (cut7_0_z_up r 6 7 h13 h14 h15)
    (cut7_8_z_up r 6 0 h16 h17)
    (cut0_6_7_8p r h18 h19 h20)
    (cut0_7_z_6p r 7 h21 h22 h23 h24)
    (cut0_8_7_up r 0 h25 h26 h27 h28)
    (cut8_6_z_up r 0 8 h29 h30)
    (cut8_7_z_up r 0 6 h31 h32)
    (cut8_0_z_up r 0 7 h33 h34)

theorem seed15935 (r : Model) : Yes (asgn r) (seeds 15935) :=
  moveClause r 15935 (sparseMask 0x16902ff03a203a403b803ba03bc0726072a072c077c077e07b507ea07ee07f007f20838083a09940996099a099c09c209c409c609ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1054 r) rfl
  let h6 := pos h (eq466 r) rfl
  let h7 := pos h (eq467 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq960 r) rfl
  let h13 := pos h (eq477 r) rfl
  let h14 := pos h (eq478 r) rfl
  let h15 := pos h (eq479 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq916 r) rfl
  let h19 := pos h (eq918 r) rfl
  let h20 := pos h (eq919 r) rfl
  let h21 := pos h (eq1014 r) rfl
  let h22 := pos h (eq1016 r) rfl
  let h23 := pos h (eq1017 r) rfl
  let h24 := pos h (eq1018 r) rfl
  let h25 := pos h (eq1227 r) rfl
  let h26 := pos h (eq1228 r) rfl
  let h27 := pos h (eq1230 r) rfl
  let h28 := pos h (eq1231 r) rfl
  fourTest r.q 6 7 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_10_up r 6 h4 h5)
    (cut6_2_10_7p r h6 h7)
    (cut6_10_z_up r 10 2 h8 h9 h10)
    (cut7_6_z_10p r 6 h11 h12)
    (cut7_2_z_up r 6 7 h13 h14 h15)
    (cut7_10_z_up r 6 2 h16 h17)
    (cut2_6_7_10p r h18 h19 h20)
    (cut2_7_z_6p r 7 h21 h22 h23 h24)
    (cut2_10_7_up r 2 h25 h26 h27 h28)
    (cut10_6_z_up r 2 10)
    (cut10_7_z_up r 2 6)
    (cut10_2_z_up r 2 7)

theorem seed15936 (r : Model) : Yes (asgn r) (seeds 15936) :=
  moveClause r 15936 (sparseMask 0x161040d04ac04ae04c004c204c404d604d8073c07420744077e0780078e079007b507fe080208040806083a083c0848084a08aa08ac08b008b208de08e008e208ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1054 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq599 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq960 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq609 r) rfl
  let h14 := pos h (eq610 r) rfl
  let h15 := pos h (eq611 r) rfl
  let h16 := pos h (eq1143 r) rfl
  let h17 := pos h (eq1144 r) rfl
  let h18 := pos h (eq927 r) rfl
  let h19 := pos h (eq930 r) rfl
  let h20 := pos h (eq931 r) rfl
  let h21 := pos h (eq1024 r) rfl
  let h22 := pos h (eq1026 r) rfl
  let h23 := pos h (eq1027 r) rfl
  let h24 := pos h (eq1028 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1113 r) rfl
  let h28 := pos h (eq1114 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  fourTest r.q 6 7 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_8_up r 6 h4 h5)
    (cut6_3_8_7p r h6 h7)
    (cut6_8_z_up r 8 3 h8 h9 h10)
    (cut7_6_z_8p r 6 h11 h12)
    (cut7_3_z_up r 6 7 h13 h14 h15)
    (cut7_8_z_up r 6 3 h16 h17)
    (cut3_6_7_8p r h18 h19 h20)
    (cut3_7_z_6p r 7 h21 h22 h23 h24)
    (cut3_8_7_up r 3 h25 h26 h27 h28)
    (cut8_6_z_up r 3 8 h29 h30)
    (cut8_7_z_up r 3 6 h31 h32)
    (cut8_3_z_up r 3 7 h33 h34)

theorem seed15937 (r : Model) : Yes (asgn r) (seeds 15937) :=
  moveClause r 15937 (sparseMask 0x165040d04aa04ae04c004c204c404ea073c07400744077c0780079e07b507fe0802080408060838083c085609340936093a093c095c095e0960096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq598 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq609 r) rfl
  let h14 := pos h (eq610 r) rfl
  let h15 := pos h (eq611 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1205 r) rfl
  let h18 := pos h (eq927 r) rfl
  let h19 := pos h (eq929 r) rfl
  let h20 := pos h (eq931 r) rfl
  let h21 := pos h (eq1024 r) rfl
  let h22 := pos h (eq1026 r) rfl
  let h23 := pos h (eq1027 r) rfl
  let h24 := pos h (eq1028 r) rfl
  let h25 := pos h (eq1179 r) rfl
  let h26 := pos h (eq1180 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq630 r) rfl
  fourTest r.q 6 7 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_9_up r 6 h4 h5)
    (cut6_3_9_7p r h6 h7)
    (cut6_9_z_up r 9 3 h8 h9 h10)
    (cut7_6_z_9p r 6 h11 h12)
    (cut7_3_z_up r 6 7 h13 h14 h15)
    (cut7_9_z_up r 6 3 h16 h17)
    (cut3_6_7_9p r h18 h19 h20)
    (cut3_7_z_6p r 7 h21 h22 h23 h24)
    (cut3_9_7_up r 3 h25 h26 h27 h28)
    (cut9_6_z_up r 3 9 h29)
    (cut9_7_z_up r 3 6 h30)
    (cut9_3_z_up r 3 7 h31)

theorem seed15938 (r : Model) : Yes (asgn r) (seeds 15938) :=
  moveClause r 15938 (sparseMask 0x161051505ae05b005c205c405c605d805da07520758075a077e0780078e079007b5081208160818081a083a083c0848084a08bc08be08c208c408de08e008e208ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1054 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq960 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq738 r) rfl
  let h14 := pos h (eq739 r) rfl
  let h15 := pos h (eq740 r) rfl
  let h16 := pos h (eq1143 r) rfl
  let h17 := pos h (eq1144 r) rfl
  let h18 := pos h (eq938 r) rfl
  let h19 := pos h (eq941 r) rfl
  let h20 := pos h (eq942 r) rfl
  let h21 := pos h (eq1034 r) rfl
  let h22 := pos h (eq1036 r) rfl
  let h23 := pos h (eq1037 r) rfl
  let h24 := pos h (eq1038 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1122 r) rfl
  let h28 := pos h (eq1123 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  fourTest r.q 6 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_8_up r 6 h4 h5)
    (cut6_4_8_7p r h6 h7)
    (cut6_8_z_up r 8 4 h8 h9 h10)
    (cut7_6_z_8p r 6 h11 h12)
    (cut7_4_z_up r 6 7 h13 h14 h15)
    (cut7_8_z_up r 6 4 h16 h17)
    (cut4_6_7_8p r h18 h19 h20)
    (cut4_7_z_6p r 7 h21 h22 h23 h24)
    (cut4_8_7_up r 4 h25 h26 h27 h28)
    (cut8_6_z_up r 4 8 h29 h30)
    (cut8_7_z_up r 4 6 h31 h32)
    (cut8_4_z_up r 4 7 h33 h34)

theorem seed15939 (r : Model) : Yes (asgn r) (seeds 15939) :=
  moveClause r 15939 (sparseMask 0x165051505ac05b005c205c405c605ec07520756075a077c0780079e07b5081208160818081a0838083c0856094209440948094a095c095e0960096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq727 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq738 r) rfl
  let h14 := pos h (eq739 r) rfl
  let h15 := pos h (eq740 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1205 r) rfl
  let h18 := pos h (eq938 r) rfl
  let h19 := pos h (eq940 r) rfl
  let h20 := pos h (eq942 r) rfl
  let h21 := pos h (eq1034 r) rfl
  let h22 := pos h (eq1036 r) rfl
  let h23 := pos h (eq1037 r) rfl
  let h24 := pos h (eq1038 r) rfl
  let h25 := pos h (eq1186 r) rfl
  let h26 := pos h (eq1187 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq759 r) rfl
  fourTest r.q 6 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_9_up r 6 h4 h5)
    (cut6_4_9_7p r h6 h7)
    (cut6_9_z_up r 9 4 h8 h9 h10)
    (cut7_6_z_9p r 6 h11 h12)
    (cut7_4_z_up r 6 7 h13 h14 h15)
    (cut7_9_z_up r 6 4 h16 h17)
    (cut4_6_7_9p r h18 h19 h20)
    (cut4_7_z_6p r 7 h21 h22 h23 h24)
    (cut4_9_7_up r 4 h25 h26 h27 h28)
    (cut9_6_z_up r 4 9 h29)
    (cut9_7_z_up r 4 6 h30)
    (cut9_4_z_up r 4 7 h31)

theorem seed15940 (r : Model) : Yes (asgn r) (seeds 15940) :=
  moveClause r 15940 (sparseMask 0x169051505ac05ae05c205c405c6075207560758077c077e07b5081208160818081a0838083a09ac09ae09b209b409c209c409c609ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1054 r) rfl
  let h6 := pos h (eq727 r) rfl
  let h7 := pos h (eq728 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq960 r) rfl
  let h13 := pos h (eq738 r) rfl
  let h14 := pos h (eq739 r) rfl
  let h15 := pos h (eq740 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq938 r) rfl
  let h19 := pos h (eq940 r) rfl
  let h20 := pos h (eq941 r) rfl
  let h21 := pos h (eq1034 r) rfl
  let h22 := pos h (eq1036 r) rfl
  let h23 := pos h (eq1037 r) rfl
  let h24 := pos h (eq1038 r) rfl
  let h25 := pos h (eq1239 r) rfl
  let h26 := pos h (eq1240 r) rfl
  let h27 := pos h (eq1242 r) rfl
  let h28 := pos h (eq1243 r) rfl
  fourTest r.q 6 7 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_10_up r 6 h4 h5)
    (cut6_4_10_7p r h6 h7)
    (cut6_10_z_up r 10 4 h8 h9 h10)
    (cut7_6_z_10p r 6 h11 h12)
    (cut7_4_z_up r 6 7 h13 h14 h15)
    (cut7_10_z_up r 6 4 h16 h17)
    (cut4_6_7_10p r h18 h19 h20)
    (cut4_7_z_6p r 7 h21 h22 h23 h24)
    (cut4_10_7_up r 4 h25 h26 h27 h28)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut10_4_z_up r 4 7)

theorem seed15941 (r : Model) : Yes (asgn r) (seeds 15941) :=
  moveClause r 15941 (sparseMask 0x161060f0698069a06aa06ac06ae06be06c0076c076e077e0780078e079007b50828082a082c083a083c0848084a086508ce08d208d408de08e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1054 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq846 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq960 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq854 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq1143 r) rfl
  let h17 := pos h (eq1144 r) rfl
  let h18 := pos h (eq951 r) rfl
  let h19 := pos h (eq952 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq968 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq864 r) rfl
  let h31 := pos h (eq865 r) rfl
  fourTest r.q 6 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_8_up r 6 h4 h5)
    (cut6_5_8_7p r h6 h7)
    (cut6_8_z_up r 8 5 h8 h9 h10)
    (cut7_6_z_8p r 6 h11 h12)
    (cut7_5_z_up r 6 7 h13 h14 h15)
    (cut7_8_z_up r 6 5 h16 h17)
    (cut5_6_7_8p r h18 h19)
    (cut5_7_z_6p r 7 h20 h21 h22)
    (cut5_8_7_up r 5 h23 h24 h25)
    (cut8_6_z_up r 5 8 h26 h27)
    (cut8_7_z_up r 5 6 h28 h29)
    (cut8_5_z_up r 5 7 h30 h31)

theorem seed15942 (r : Model) : Yes (asgn r) (seeds 15942) :=
  moveClause r 15942 (sparseMask 0x165060f0696069a06aa06ac06ae06d0076a076e077c0780079e07b50828082a082c0838083c085608fd095009540956095c095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq844 r) rfl
  let h7 := pos h (eq846 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq961 r) rfl
  let h13 := pos h (eq854 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1205 r) rfl
  let h18 := pos h (eq950 r) rfl
  let h19 := pos h (eq952 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq873 r) rfl
  fourTest r.q 6 7 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_9_up r 6 h4 h5)
    (cut6_5_9_7p r h6 h7)
    (cut6_9_z_up r 9 5 h8 h9 h10)
    (cut7_6_z_9p r 6 h11 h12)
    (cut7_5_z_up r 6 7 h13 h14 h15)
    (cut7_9_z_up r 6 5 h16 h17)
    (cut5_6_7_9p r h18 h19)
    (cut5_7_z_6p r 7 h20 h21 h22)
    (cut5_9_7_up r 5 h23 h24 h25)
    (cut9_6_z_up r 5 9 h26)
    (cut9_7_z_up r 5 6 h27)
    (cut9_5_z_up r 5 7 h28)

theorem seed15943 (r : Model) : Yes (asgn r) (seeds 15943) :=
  moveClause r 15943 (sparseMask 0x169060f0696069806aa06ac06ae076a076c077c077e07b50828082a082c0838083a097109b809bc09be09c209c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1054 r) rfl
  let h6 := pos h (eq844 r) rfl
  let h7 := pos h (eq845 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq959 r) rfl
  let h12 := pos h (eq960 r) rfl
  let h13 := pos h (eq854 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq950 r) rfl
  let h19 := pos h (eq951 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 6 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_10_up r 6 h4 h5)
    (cut6_5_10_7p r h6 h7)
    (cut6_10_z_up r 10 5 h8 h9 h10)
    (cut7_6_z_10p r 6 h11 h12)
    (cut7_5_z_up r 6 7 h13 h14 h15)
    (cut7_10_z_up r 6 5 h16 h17)
    (cut5_6_7_10p r h18 h19)
    (cut5_7_z_6p r 7 h20 h21 h22)
    (cut5_10_7_up r 5 h23 h24 h25)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut10_5_z_up r 5 7)

theorem seed15944 (r : Model) : Yes (asgn r) (seeds 15944) :=
  moveClause r 15944 (sparseMask 0x169077c077e078e07b50838083a0848084a086d08e008ec08ee097d09c209c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1054 r) rfl
  let h6 := pos h (eq1137 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq959 r) rfl
  let h10 := pos h (eq960 r) rfl
  let h11 := pos h (eq1143 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fourTest r.q 6 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_10_up r 6 h4 h5)
    (cut6_8_10_7p r h6)
    (cut6_10_z_8p r 10 h7 h8)
    (cut7_6_z_10p r 6 h9 h10)
    (cut7_8_z_up r 6 7 h11 h12)
    (cut7_10_z_8p r 6 h13)
    (cut8_6_z_10p r 7 h14)
    (cut8_7_z_up r 7 6 h15 h16)
    (cut8_10_z_up r 7 8 h17)
    (cut10_6_z_up r 8 10)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)

theorem seed15945 (r : Model) : Yes (asgn r) (seeds 15945) :=
  moveClause r 15945 (sparseMask 0x169077c077e07b50838083a08560905095e09660968098109c209c409ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1053 r) rfl
  let h5 := pos h (eq1054 r) rfl
  let h6 := pos h (eq1200 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq959 r) rfl
  let h10 := pos h (eq960 r) rfl
  let h11 := pos h (eq1204 r) rfl
  let h12 := pos h (eq1205 r) rfl
  let h13 := pos h (eq1254 r) rfl
  let h14 := pos h (eq1068 r) rfl
  fourTest r.q 6 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_7_10_up r 6 h4 h5)
    (cut6_9_10_7p r h6)
    (cut6_10_z_9p r 10 h7 h8)
    (cut7_6_z_10p r 6 h9 h10)
    (cut7_9_z_up r 6 7 h11 h12)
    (cut7_10_z_9p r 6 h13)
    (cut9_6_z_10p r 7)
    (cut9_7_z_up r 7 6 h14)
    (cut9_10_z_up r 7 9)
    (cut10_6_z_up r 9 10)
    (cut10_7_z_up r 9 6)
    (cut10_9_z_up r 9 7)

theorem seed15946 (r : Model) : Yes (asgn r) (seeds 15946) :=
  moveClause r 15946 (sparseMask 0x161077e0780078e07b5083a083c0848087908de08e008ec097909c609ca09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1054 r) rfl
  let h5 := pos h (eq1055 r) rfl
  let h6 := pos h (eq1252 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq960 r) rfl
  let h10 := pos h (eq961 r) rfl
  let h11 := pos h (eq1254 r) rfl
  let h12 := pos h (eq1255 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 6 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_7_8_up r 6 h4 h5)
    (cut6_10_8_7p r h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut7_6_z_8p r 6 h9 h10)
    (cut7_10_z_up r 6 7 h11 h12)
    (cut7_8_z_10p r 6 h13)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)
    (cut10_8_z_up r 7 10)
    (cut8_6_10_up r 8 h14)
    (cut8_7_10_up r 6 h15)
    (cut8_10_z_up r 10 7 h16)

theorem seed15947 (r : Model) : Yes (asgn r) (seeds 15947) :=
  moveClause r 15947 (sparseMask 0x51015d0168016c018a018e01a601aa06ea06fc0702077c077e0780078e079007b407b807c407ca0838083a083c0848084a0868086908700876087c08e008e208ec08ee0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq183 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq886 r) rfl
  let h18 := pos h (eq895 r) rfl
  let h19 := pos h (eq898 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1081 r) rfl
  let h22 := pos h (eq1084 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq987 r) rfl
  let h25 := pos h (eq989 r) rfl
  let h26 := pos h (eq995 r) rfl
  let h27 := pos h (eq998 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq198 r) rfl
  let h34 := pos h (eq200 r) rfl
  fourTest r.q 6 8 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_0_7_8p r h6 h7)
    (cut6_7_z_up r 7 0 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_0_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 0 h15 h16)
    (cut0_6_8_7p r h17 h18 h19)
    (cut0_8_z_6p r 8 h20 h21 h22 h23)
    (cut0_7_8_up r 0 h24 h25 h26 h27)
    (cut7_6_z_up r 0 7 h28 h29 h30)
    (cut7_8_z_up r 0 6 h31 h32)
    (cut7_0_z_8p r 0 h33 h34)

theorem seed15948 (r : Model) : Yes (asgn r) (seeds 15948) :=
  moveClause r 15948 (sparseMask 0x15d01f10296029802ac02ae02c002c2071007160718077c077e0780078e079007d607d807dc07de0838083a083c0848084a08690886088a088c088e08e008e208ec08ee0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq333 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq905 r) rfl
  let h18 := pos h (eq908 r) rfl
  let h19 := pos h (eq909 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1094 r) rfl
  let h22 := pos h (eq1095 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq1004 r) rfl
  let h25 := pos h (eq1005 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq1008 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq343 r) rfl
  let h34 := pos h (eq344 r) rfl
  fourTest r.q 6 8 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_1_7_8p r h6 h7)
    (cut6_7_z_up r 7 1 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_1_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 1 h15 h16)
    (cut1_6_8_7p r h17 h18 h19)
    (cut1_8_z_6p r 8 h20 h21 h22 h23)
    (cut1_7_8_up r 1 h24 h25 h26 h27)
    (cut7_6_z_up r 1 7 h28 h29 h30)
    (cut7_8_z_up r 1 6 h31 h32)
    (cut7_1_z_8p r 1 h33 h34)

theorem seed15949 (r : Model) : Yes (asgn r) (seeds 15949) :=
  moveClause r 15949 (sparseMask 0x15d030503a403a603ba03bc03ce03d00726072c072e077c077e0780078e079007ea07ec07f007f20838083a083c0848084a08690898089c089e08a008e008e208ec08ee0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq467 r) rfl
  let h7 := pos h (eq468 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq916 r) rfl
  let h18 := pos h (eq919 r) rfl
  let h19 := pos h (eq920 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1103 r) rfl
  let h22 := pos h (eq1104 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq1014 r) rfl
  let h25 := pos h (eq1015 r) rfl
  let h26 := pos h (eq1017 r) rfl
  let h27 := pos h (eq1018 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq478 r) rfl
  let h34 := pos h (eq479 r) rfl
  fourTest r.q 6 8 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_2_7_8p r h6 h7)
    (cut6_7_z_up r 7 2 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_2_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 2 h15 h16)
    (cut2_6_8_7p r h17 h18 h19)
    (cut2_8_z_6p r 8 h20 h21 h22 h23)
    (cut2_7_8_up r 2 h24 h25 h26 h27)
    (cut7_6_z_up r 2 7 h28 h29 h30)
    (cut7_8_z_up r 2 6 h31 h32)
    (cut7_2_z_8p r 2 h33 h34)

theorem seed15950 (r : Model) : Yes (asgn r) (seeds 15950) :=
  moveClause r 15950 (sparseMask 0x165030503a003a603ce03d003e207260728072e0790079e08690898089c089e08a008de08e208f609260928092a092e095c095e0960096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq465 r) rfl
  let h7 := pos h (eq468 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq969 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq916 r) rfl
  let h16 := pos h (eq917 r) rfl
  let h17 := pos h (eq920 r) rfl
  let h18 := pos h (eq1101 r) rfl
  let h19 := pos h (eq1103 r) rfl
  let h20 := pos h (eq1104 r) rfl
  let h21 := pos h (eq1105 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1176 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq498 r) rfl
  fourTest r.q 6 8 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_9_up r 6 h4 h5)
    (cut6_2_9_8p r h6 h7)
    (cut6_9_z_up r 9 2 h8 h9 h10)
    (cut8_6_z_9p r 6 h11)
    (cut8_2_z_up r 6 8 h12 h13)
    (cut8_9_z_up r 6 2 h14)
    (cut2_6_8_9p r h15 h16 h17)
    (cut2_8_z_6p r 8 h18 h19 h20 h21)
    (cut2_9_8_up r 2 h22 h23 h24 h25)
    (cut9_6_z_up r 2 9 h26)
    (cut9_8_z_up r 2 6 h27)
    (cut9_2_z_up r 2 8 h28)

theorem seed15951 (r : Model) : Yes (asgn r) (seeds 15951) :=
  moveClause r 15951 (sparseMask 0x15d041304ac04ae04c204c404d604d8073c07420744077c077e0780078e079007fe0800080408060838083a083c0848084a086908aa08ae08b008b208e008e208ec08ee0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq599 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq927 r) rfl
  let h18 := pos h (eq930 r) rfl
  let h19 := pos h (eq931 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1112 r) rfl
  let h22 := pos h (eq1113 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq1024 r) rfl
  let h25 := pos h (eq1025 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq1028 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq610 r) rfl
  let h34 := pos h (eq611 r) rfl
  fourTest r.q 6 8 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_3_7_8p r h6 h7)
    (cut6_7_z_up r 7 3 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_3_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 3 h15 h16)
    (cut3_6_8_7p r h17 h18 h19)
    (cut3_8_z_6p r 8 h20 h21 h22 h23)
    (cut3_7_8_up r 3 h24 h25 h26 h27)
    (cut7_6_z_up r 3 7 h28 h29 h30)
    (cut7_8_z_up r 3 6 h31 h32)
    (cut7_3_z_8p r 3 h33 h34)

theorem seed15952 (r : Model) : Yes (asgn r) (seeds 15952) :=
  moveClause r 15952 (sparseMask 0x165041304a804ae04d604d804ea073c073e07440790079e086908aa08ae08b008b208de08e208f6093409360938093c095c095e0960096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq969 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq927 r) rfl
  let h16 := pos h (eq928 r) rfl
  let h17 := pos h (eq931 r) rfl
  let h18 := pos h (eq1110 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1183 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq630 r) rfl
  fourTest r.q 6 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_9_up r 6 h4 h5)
    (cut6_3_9_8p r h6 h7)
    (cut6_9_z_up r 9 3 h8 h9 h10)
    (cut8_6_z_9p r 6 h11)
    (cut8_3_z_up r 6 8 h12 h13)
    (cut8_9_z_up r 6 3 h14)
    (cut3_6_8_9p r h15 h16 h17)
    (cut3_8_z_6p r 8 h18 h19 h20 h21)
    (cut3_9_8_up r 3 h22 h23 h24 h25)
    (cut9_6_z_up r 3 9 h26)
    (cut9_8_z_up r 3 6 h27)
    (cut9_3_z_up r 3 8 h28)

theorem seed15953 (r : Model) : Yes (asgn r) (seeds 15953) :=
  moveClause r 15953 (sparseMask 0x169041304a804ac04d604d8073c073e0742078e086908aa08ae08b008b208de08e009a009a209a409a809c209c409c609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1137 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq599 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq1257 r) rfl
  let h15 := pos h (eq927 r) rfl
  let h16 := pos h (eq928 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq1110 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1237 r) rfl
  fourTest r.q 6 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_10_up r 6 h4 h5)
    (cut6_3_10_8p r h6 h7)
    (cut6_10_z_up r 10 3 h8 h9 h10)
    (cut8_6_z_10p r 6 h11)
    (cut8_3_z_up r 6 8 h12 h13)
    (cut8_10_z_up r 6 3 h14)
    (cut3_6_8_10p r h15 h16 h17)
    (cut3_8_z_6p r 8 h18 h19 h20 h21)
    (cut3_10_8_up r 3 h22 h23 h24 h25)
    (cut10_6_z_up r 3 10)
    (cut10_8_z_up r 3 6)
    (cut10_3_z_up r 3 8)

theorem seed15954 (r : Model) : Yes (asgn r) (seeds 15954) :=
  moveClause r 15954 (sparseMask 0x15d051b05ae05b005c405c605d805da07520758075a077c077e0780078e0790081208140818081a0838083a083c0848084a086908bc08c008c208c408e008e208ec08ee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq728 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq749 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq938 r) rfl
  let h18 := pos h (eq941 r) rfl
  let h19 := pos h (eq942 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1121 r) rfl
  let h22 := pos h (eq1122 r) rfl
  let h23 := pos h (eq1123 r) rfl
  let h24 := pos h (eq1034 r) rfl
  let h25 := pos h (eq1035 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq1038 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq739 r) rfl
  let h34 := pos h (eq740 r) rfl
  fourTest r.q 6 8 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_4_7_8p r h6 h7)
    (cut6_7_z_up r 7 4 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_4_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 4 h15 h16)
    (cut4_6_8_7p r h17 h18 h19)
    (cut4_8_z_6p r 8 h20 h21 h22 h23)
    (cut4_7_8_up r 4 h24 h25 h26 h27)
    (cut7_6_z_up r 4 7 h28 h29 h30)
    (cut7_8_z_up r 4 6 h31 h32)
    (cut7_4_z_8p r 4 h33 h34)

theorem seed15955 (r : Model) : Yes (asgn r) (seeds 15955) :=
  moveClause r 15955 (sparseMask 0x165051b05aa05b005d805da05ec07520754075a0790079e086908bc08c008c208c408de08e208f6094209440946094a095c095e0960096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq726 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq969 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq938 r) rfl
  let h16 := pos h (eq939 r) rfl
  let h17 := pos h (eq942 r) rfl
  let h18 := pos h (eq1119 r) rfl
  let h19 := pos h (eq1121 r) rfl
  let h20 := pos h (eq1122 r) rfl
  let h21 := pos h (eq1123 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1190 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq759 r) rfl
  fourTest r.q 6 8 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_9_up r 6 h4 h5)
    (cut6_4_9_8p r h6 h7)
    (cut6_9_z_up r 9 4 h8 h9 h10)
    (cut8_6_z_9p r 6 h11)
    (cut8_4_z_up r 6 8 h12 h13)
    (cut8_9_z_up r 6 4 h14)
    (cut4_6_8_9p r h15 h16 h17)
    (cut4_8_z_6p r 8 h18 h19 h20 h21)
    (cut4_9_8_up r 4 h22 h23 h24 h25)
    (cut9_6_z_up r 4 9 h26)
    (cut9_8_z_up r 4 6 h27)
    (cut9_4_z_up r 4 8 h28)

theorem seed15956 (r : Model) : Yes (asgn r) (seeds 15956) :=
  moveClause r 15956 (sparseMask 0x169051b05aa05ae05d805da075207540758078e086908bc08c008c208c408de08e009ac09ae09b009b409c209c409c609d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1137 r) rfl
  let h6 := pos h (eq726 r) rfl
  let h7 := pos h (eq728 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq1257 r) rfl
  let h15 := pos h (eq938 r) rfl
  let h16 := pos h (eq939 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq1119 r) rfl
  let h19 := pos h (eq1121 r) rfl
  let h20 := pos h (eq1122 r) rfl
  let h21 := pos h (eq1123 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1243 r) rfl
  fourTest r.q 6 8 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_10_up r 6 h4 h5)
    (cut6_4_10_8p r h6 h7)
    (cut6_10_z_up r 10 4 h8 h9 h10)
    (cut8_6_z_10p r 6 h11)
    (cut8_4_z_up r 6 8 h12 h13)
    (cut8_10_z_up r 6 4 h14)
    (cut4_6_8_10p r h15 h16 h17)
    (cut4_8_z_6p r 8 h18 h19 h20 h21)
    (cut4_10_8_up r 4 h22 h23 h24 h25)
    (cut10_6_z_up r 4 10)
    (cut10_8_z_up r 4 6)
    (cut10_4_z_up r 4 8)

theorem seed15957 (r : Model) : Yes (asgn r) (seeds 15957) :=
  moveClause r 15957 (sparseMask 0x15d06150698069a06ac06ae06be06c0076c076e077c077e0780078e079007b10826082a082c0838083a083c0848084a086908d008d208d408e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq845 r) rfl
  let h7 := pos h (eq846 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq968 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq864 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1061 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq951 r) rfl
  let h18 := pos h (eq952 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1130 r) rfl
  let h21 := pos h (eq1131 r) rfl
  let h22 := pos h (eq1044 r) rfl
  let h23 := pos h (eq1046 r) rfl
  let h24 := pos h (eq1047 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1144 r) rfl
  let h30 := pos h (eq855 r) rfl
  let h31 := pos h (eq856 r) rfl
  fourTest r.q 6 8 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_5_7_8p r h6 h7)
    (cut6_7_z_up r 7 5 h8 h9 h10)
    (cut8_6_z_up r 6 7 h11 h12)
    (cut8_5_z_up r 6 8 h13 h14)
    (cut8_7_z_up r 6 5 h15 h16)
    (cut5_6_8_7p r h17 h18)
    (cut5_8_z_6p r 8 h19 h20 h21)
    (cut5_7_8_up r 5 h22 h23 h24)
    (cut7_6_z_up r 5 7 h25 h26 h27)
    (cut7_8_z_up r 5 6 h28 h29)
    (cut7_5_z_8p r 5 h30 h31)

theorem seed15958 (r : Model) : Yes (asgn r) (seeds 15958) :=
  moveClause r 15958 (sparseMask 0x16506150694069a06be06c006d00768076e0790079e086908d008d208d408de08e208f608fd095009520956095c095e0960096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq843 r) rfl
  let h7 := pos h (eq846 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq969 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq949 r) rfl
  let h16 := pos h (eq952 r) rfl
  let h17 := pos h (eq1129 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq1131 r) rfl
  let h20 := pos h (eq1193 r) rfl
  let h21 := pos h (eq1194 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq873 r) rfl
  fourTest r.q 6 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_9_up r 6 h4 h5)
    (cut6_5_9_8p r h6 h7)
    (cut6_9_z_up r 9 5 h8 h9 h10)
    (cut8_6_z_9p r 6 h11)
    (cut8_5_z_up r 6 8 h12 h13)
    (cut8_9_z_up r 6 5 h14)
    (cut5_6_8_9p r h15 h16)
    (cut5_8_z_6p r 8 h17 h18 h19)
    (cut5_9_8_up r 5 h20 h21 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut9_8_z_up r 5 6 h24)
    (cut9_5_z_up r 5 8 h25)

theorem seed15959 (r : Model) : Yes (asgn r) (seeds 15959) :=
  moveClause r 15959 (sparseMask 0x15d077c0780078e0790079e07c10838083c084a0856086908e008e208ee08f6090909600968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq1201 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1208 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq976 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq959 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1205 r) rfl
  fourTest r.q 6 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_9_7_8p r h6)
    (cut6_7_z_9p r 7 h7 h8)
    (cut8_6_z_up r 6 7 h9 h10)
    (cut8_9_z_up r 6 8 h11)
    (cut8_7_z_9p r 6 h12)
    (cut9_6_z_up r 8 7 h13)
    (cut9_8_z_up r 8 6 h14)
    (cut9_7_z_up r 8 9 h15)
    (cut7_6_9_up r 7 h16 h17)
    (cut7_8_9_up r 6 h18)
    (cut7_9_z_8p r 9 h19)

theorem seed15960 (r : Model) : Yes (asgn r) (seeds 15960) :=
  moveClause r 15960 (sparseMask 0x169078e086908de08e008f60909095c096e098109c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1137 r) rfl
  let h6 := pos h (eq1199 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq1208 r) rfl
  let h11 := pos h (eq1148 r) rfl
  fourTest r.q 6 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_8_10_up r 6 h4 h5)
    (cut6_9_10_8p r h6)
    (cut6_10_z_9p r 10 h7 h8)
    (cut8_6_z_10p r 6 h9)
    (cut8_9_z_up r 6 8 h10)
    (cut8_10_z_9p r 6)
    (cut9_6_z_10p r 8)
    (cut9_8_z_up r 8 6 h11)
    (cut9_10_z_up r 8 9)
    (cut10_6_z_up r 9 10)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)

theorem seed15961 (r : Model) : Yes (asgn r) (seeds 15961) :=
  moveClause r 15961 (sparseMask 0x15d077c077e078e079007c70838083a0848086908e008e208ec097d09c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1137 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq1252 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1257 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq959 r) rfl
  let h14 := pos h (eq960 r) rfl
  let h15 := pos h (eq1143 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fourTest r.q 6 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_8_7_up r 6 h4 h5)
    (cut6_10_7_8p r h6)
    (cut6_7_z_10p r 7 h7 h8)
    (cut8_6_z_up r 6 7 h9 h10)
    (cut8_10_z_up r 6 8 h11)
    (cut8_7_z_10p r 6 h12)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut7_6_10_up r 7 h13 h14)
    (cut7_8_10_up r 6 h15)
    (cut7_10_z_8p r 10 h16)

theorem seed15962 (r : Model) : Yes (asgn r) (seeds 15962) :=
  moveClause r 15962 (sparseMask 0x1650790086908de08e2090f095c095e097d09c209d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1136 r) rfl
  let h5 := pos h (eq1138 r) rfl
  let h6 := pos h (eq1250 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq969 r) rfl
  let h10 := pos h (eq1257 r) rfl
  fourTest r.q 6 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_8_9_up r 6 h4 h5)
    (cut6_10_9_8p r h6)
    (cut6_9_z_10p r 9 h7 h8)
    (cut8_6_z_9p r 6 h9)
    (cut8_10_z_up r 6 8 h10)
    (cut8_9_z_10p r 6)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)
    (cut10_9_z_up r 8 10)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)

theorem seed15963 (r : Model) : Yes (asgn r) (seeds 15963) :=
  moveClause r 15963 (sparseMask 0x5b015d0164016c0186018e01c006ea06f60702077c077e0780079e07b407b807be07ca0838083a083c0856090009010908090c0912095e0960096609680c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq179 r) rfl
  let h7 := pos h (eq183 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1159 r) rfl
  let h20 := pos h (eq1162 r) rfl
  let h21 := pos h (eq987 r) rfl
  let h22 := pos h (eq989 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq998 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq196 r) rfl
  let h31 := pos h (eq200 r) rfl
  fourTest r.q 6 9 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_0_7_9p r h6 h7)
    (cut6_7_z_up r 7 0 h8 h9 h10)
    (cut9_6_z_up r 6 7 h11)
    (cut9_0_z_up r 6 9 h12)
    (cut9_7_z_up r 6 0 h13)
    (cut0_6_9_7p r h14 h15 h16)
    (cut0_9_z_6p r 9 h17 h18 h19 h20)
    (cut0_7_9_up r 0 h21 h22 h23 h24)
    (cut7_6_z_up r 0 7 h25 h26 h27)
    (cut7_9_z_up r 0 6 h28 h29)
    (cut7_0_z_9p r 0 h30 h31)

theorem seed15964 (r : Model) : Yes (asgn r) (seeds 15964) :=
  moveClause r 15964 (sparseMask 0x5b01600161016c01aa01c006ea06f00702078e0790079e0868086c0870087c08de08e008e208f6090009010908090c0912095c0960096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq177 r) rfl
  let h7 := pos h (eq183 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq889 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1159 r) rfl
  let h20 := pos h (eq1162 r) rfl
  let h21 := pos h (eq1077 r) rfl
  let h22 := pos h (eq1079 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1087 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq214 r) rfl
  fourTest r.q 6 9 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_8_up r 6 h4 h5)
    (cut6_0_8_9p r h6 h7)
    (cut6_8_z_up r 8 0 h8 h9 h10)
    (cut9_6_z_up r 6 8 h11)
    (cut9_0_z_up r 6 9 h12)
    (cut9_8_z_up r 6 0 h13)
    (cut0_6_9_8p r h14 h15 h16)
    (cut0_9_z_6p r 9 h17 h18 h19 h20)
    (cut0_8_9_up r 0 h21 h22 h23 h24)
    (cut8_6_z_up r 0 8 h25 h26)
    (cut8_9_z_up r 0 6 h27)
    (cut8_0_z_9p r 0 h28)

theorem seed15965 (r : Model) : Yes (asgn r) (seeds 15965) :=
  moveClause r 15965 (sparseMask 0x5b01600164016901c006ea06f006f6090009010908090c0912095c095e09740978097c098009c209c409c60ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq177 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq886 r) rfl
  let h13 := pos h (eq889 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1213 r) rfl
  let h21 := pos h (eq1215 r) rfl
  let h22 := pos h (eq1217 r) rfl
  fourTest r.q 6 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_10_up r 6 h4 h5)
    (cut6_0_10_9p r h6 h7)
    (cut6_10_z_up r 10 0 h8 h9 h10)
    (cut9_6_z_10p r 6)
    (cut9_0_z_up r 6 9 h11)
    (cut9_10_z_up r 6 0)
    (cut0_6_9_10p r h12 h13 h14)
    (cut0_9_z_6p r 9 h15 h16 h17 h18)
    (cut0_10_9_up r 0 h19 h20 h21 h22)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut10_0_z_up r 0 9)

theorem seed15966 (r : Model) : Yes (asgn r) (seeds 15966) :=
  moveClause r 15966 (sparseMask 0x15d01f70294029802aa02ae02d4071007140718077c077e0780079e07d607d807da07de0838083a083c085609010918091c091e0920095e0960096609680a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq331 r) rfl
  let h7 := pos h (eq333 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq363 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq1165 r) rfl
  let h18 := pos h (eq1167 r) rfl
  let h19 := pos h (eq1168 r) rfl
  let h20 := pos h (eq1169 r) rfl
  let h21 := pos h (eq1004 r) rfl
  let h22 := pos h (eq1005 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1008 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq342 r) rfl
  let h31 := pos h (eq344 r) rfl
  fourTest r.q 6 9 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_1_7_9p r h6 h7)
    (cut6_7_z_up r 7 1 h8 h9 h10)
    (cut9_6_z_up r 6 7 h11)
    (cut9_1_z_up r 6 9 h12)
    (cut9_7_z_up r 6 1 h13)
    (cut1_6_9_7p r h14 h15 h16)
    (cut1_9_z_6p r 9 h17 h18 h19 h20)
    (cut1_7_9_up r 1 h21 h22 h23 h24)
    (cut7_6_z_up r 1 7 h25 h26 h27)
    (cut7_9_z_up r 1 6 h28 h29)
    (cut7_1_z_9p r 1 h30 h31)

theorem seed15967 (r : Model) : Yes (asgn r) (seeds 15967) :=
  moveClause r 15967 (sparseMask 0x15d030b03a203a603b803bc03e20726072a072e077c077e0780079e07ea07ec07ee07f20838083a083c085609010926092a092c092e095e0960096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq466 r) rfl
  let h7 := pos h (eq468 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq1172 r) rfl
  let h18 := pos h (eq1174 r) rfl
  let h19 := pos h (eq1175 r) rfl
  let h20 := pos h (eq1176 r) rfl
  let h21 := pos h (eq1014 r) rfl
  let h22 := pos h (eq1015 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1018 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq479 r) rfl
  fourTest r.q 6 9 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_2_7_9p r h6 h7)
    (cut6_7_z_up r 7 2 h8 h9 h10)
    (cut9_6_z_up r 6 7 h11)
    (cut9_2_z_up r 6 9 h12)
    (cut9_7_z_up r 6 2 h13)
    (cut2_6_9_7p r h14 h15 h16)
    (cut2_9_z_6p r 9 h17 h18 h19 h20)
    (cut2_7_9_up r 2 h21 h22 h23 h24)
    (cut7_6_z_up r 2 7 h25 h26 h27)
    (cut7_9_z_up r 2 6 h28 h29)
    (cut7_2_z_9p r 2 h30 h31)

theorem seed15968 (r : Model) : Yes (asgn r) (seeds 15968) :=
  moveClause r 15968 (sparseMask 0x15d041904aa04ae04c004c404ea073c07400744077c077e0780079e07fe0800080208060838083a083c0856090109340938093a093c095e0960096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq598 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq630 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1182 r) rfl
  let h20 := pos h (eq1183 r) rfl
  let h21 := pos h (eq1024 r) rfl
  let h22 := pos h (eq1025 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1028 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq611 r) rfl
  fourTest r.q 6 9 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_3_7_9p r h6 h7)
    (cut6_7_z_up r 7 3 h8 h9 h10)
    (cut9_6_z_up r 6 7 h11)
    (cut9_3_z_up r 6 9 h12)
    (cut9_7_z_up r 6 3 h13)
    (cut3_6_9_7p r h14 h15 h16)
    (cut3_9_z_6p r 9 h17 h18 h19 h20)
    (cut3_7_9_up r 3 h21 h22 h23 h24)
    (cut7_6_z_up r 3 7 h25 h26 h27)
    (cut7_9_z_up r 3 6 h28 h29)
    (cut7_3_z_9p r 3 h30 h31)

theorem seed15969 (r : Model) : Yes (asgn r) (seeds 15969) :=
  moveClause r 15969 (sparseMask 0x161041904a804ae04d804ea073c073e0744078e0790079e08aa08ac08ae08b208de08e008e208f6090109340938093a093c095c0960096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq600 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq630 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1182 r) rfl
  let h20 := pos h (eq1183 r) rfl
  let h21 := pos h (eq1110 r) rfl
  let h22 := pos h (eq1111 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1114 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq621 r) rfl
  fourTest r.q 6 9 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_8_up r 6 h4 h5)
    (cut6_3_8_9p r h6 h7)
    (cut6_8_z_up r 8 3 h8 h9 h10)
    (cut9_6_z_up r 6 8 h11)
    (cut9_3_z_up r 6 9 h12)
    (cut9_8_z_up r 6 3 h13)
    (cut3_6_9_8p r h14 h15 h16)
    (cut3_9_z_6p r 9 h17 h18 h19 h20)
    (cut3_8_9_up r 3 h21 h22 h23 h24)
    (cut8_6_z_up r 3 8 h25 h26)
    (cut8_9_z_up r 3 6 h27)
    (cut8_3_z_9p r 3 h28)

theorem seed15970 (r : Model) : Yes (asgn r) (seeds 15970) :=
  moveClause r 15970 (sparseMask 0x169041904a804aa04ea073c073e0740090109340938093a093c095c095e09a009a209a409a609c209c409c60b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1234 r) rfl
  let h21 := pos h (eq1235 r) rfl
  let h22 := pos h (eq1236 r) rfl
  fourTest r.q 6 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_10_up r 6 h4 h5)
    (cut6_3_10_9p r h6 h7)
    (cut6_10_z_up r 10 3 h8 h9 h10)
    (cut9_6_z_10p r 6)
    (cut9_3_z_up r 6 9 h11)
    (cut9_10_z_up r 6 3)
    (cut3_6_9_10p r h12 h13 h14)
    (cut3_9_z_6p r 9 h15 h16 h17 h18)
    (cut3_10_9_up r 3 h19 h20 h21 h22)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut10_3_z_up r 3 9)

theorem seed15971 (r : Model) : Yes (asgn r) (seeds 15971) :=
  moveClause r 15971 (sparseMask 0x15d052105ac05b005c205c605ec07520756075a077c077e0780079e081208140816081a0838083a083c08560901094209460948094a095e0960096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq727 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1189 r) rfl
  let h20 := pos h (eq1190 r) rfl
  let h21 := pos h (eq1034 r) rfl
  let h22 := pos h (eq1035 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1038 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq738 r) rfl
  let h31 := pos h (eq740 r) rfl
  fourTest r.q 6 9 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_4_7_9p r h6 h7)
    (cut6_7_z_up r 7 4 h8 h9 h10)
    (cut9_6_z_up r 6 7 h11)
    (cut9_4_z_up r 6 9 h12)
    (cut9_7_z_up r 6 4 h13)
    (cut4_6_9_7p r h14 h15 h16)
    (cut4_9_z_6p r 9 h17 h18 h19 h20)
    (cut4_7_9_up r 4 h21 h22 h23 h24)
    (cut7_6_z_up r 4 7 h25 h26 h27)
    (cut7_9_z_up r 4 6 h28 h29)
    (cut7_4_z_9p r 4 h30 h31)

theorem seed15972 (r : Model) : Yes (asgn r) (seeds 15972) :=
  moveClause r 15972 (sparseMask 0x161052105aa05b005da05ec07520754075a078e0790079e08bc08be08c008c408de08e008e208f60901094209460948094a095c0960096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq726 r) rfl
  let h7 := pos h (eq729 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq976 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1189 r) rfl
  let h20 := pos h (eq1190 r) rfl
  let h21 := pos h (eq1119 r) rfl
  let h22 := pos h (eq1120 r) rfl
  let h23 := pos h (eq1121 r) rfl
  let h24 := pos h (eq1123 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq750 r) rfl
  fourTest r.q 6 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_8_up r 6 h4 h5)
    (cut6_4_8_9p r h6 h7)
    (cut6_8_z_up r 8 4 h8 h9 h10)
    (cut9_6_z_up r 6 8 h11)
    (cut9_4_z_up r 6 9 h12)
    (cut9_8_z_up r 6 4 h13)
    (cut4_6_9_8p r h14 h15 h16)
    (cut4_9_z_6p r 9 h17 h18 h19 h20)
    (cut4_8_9_up r 4 h21 h22 h23 h24)
    (cut8_6_z_up r 4 8 h25 h26)
    (cut8_9_z_up r 4 6 h27)
    (cut8_4_z_9p r 4 h28)

theorem seed15973 (r : Model) : Yes (asgn r) (seeds 15973) :=
  moveClause r 15973 (sparseMask 0x169077c07c1083808560901095c095e09660968097909c409c609ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq1053 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1068 r) rfl
  let h10 := pos h (eq959 r) rfl
  let h11 := pos h (eq1204 r) rfl
  let h12 := pos h (eq1205 r) rfl
  let h13 := pos h (eq1254 r) rfl
  fourTest r.q 6 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_9_10_up r 6 h4 h5)
    (cut6_7_10_9p r h6)
    (cut6_10_z_7p r 10 h7 h8)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h9)
    (cut9_10_z_up r 6 7)
    (cut7_6_9_10p r h10)
    (cut7_9_z_up r 9 6 h11 h12)
    (cut7_10_9_up r 7 h13)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed15974 (r : Model) : Yes (asgn r) (seeds 15974) :=
  moveClause r 15974 (sparseMask 0x15d077e07800790079e07bb083a083c084a0856087308e208ee08f60901095e09600968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq1138 r) rfl
  let h7 := pos h (eq1054 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq969 r) rfl
  let h13 := pos h (eq1208 r) rfl
  let h14 := pos h (eq1062 r) rfl
  let h15 := pos h (eq960 r) rfl
  let h16 := pos h (eq961 r) rfl
  let h17 := pos h (eq1205 r) rfl
  let h18 := pos h (eq1144 r) rfl
  fourTest r.q 6 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_8_7_9p r h6)
    (cut6_7_z_8p r 7 h7 h8)
    (cut9_6_z_up r 6 7 h9)
    (cut9_8_z_up r 6 9 h10)
    (cut9_7_z_up r 6 8 h11)
    (cut8_6_9_up r 7 h12)
    (cut8_9_z_up r 9 6 h13)
    (cut8_7_9_up r 8 h14)
    (cut7_6_8_up r 7 h15 h16)
    (cut7_9_8_up r 6 h17)
    (cut7_8_z_9p r 8 h18)

theorem seed15975 (r : Model) : Yes (asgn r) (seeds 15975) :=
  moveClause r 15975 (sparseMask 0x15d077c077e079e07c70838083a0901095e09600966098109c409ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1200 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq1251 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq959 r) rfl
  let h11 := pos h (eq960 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq1254 r) rfl
  fourTest r.q 6 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_9_7_up r 6 h4 h5)
    (cut6_10_7_9p r h6)
    (cut6_7_z_10p r 7 h7 h8)
    (cut9_6_z_up r 6 7 h9)
    (cut9_10_z_up r 6 9)
    (cut9_7_z_10p r 6)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)
    (cut10_7_z_up r 9 10)
    (cut7_6_10_up r 7 h10 h11)
    (cut7_9_10_up r 6 h12)
    (cut7_10_z_9p r 10 h13)

theorem seed15976 (r : Model) : Yes (asgn r) (seeds 15976) :=
  moveClause r 15976 (sparseMask 0x161078e079e087908de08e00901095c0960098109c2) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1201 r) rfl
  let h6 := pos h (eq1250 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq968 r) rfl
  fourTest r.q 6 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_9_8_up r 6 h4 h5)
    (cut6_10_8_9p r h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut9_6_z_up r 6 8 h9)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut8_6_10_up r 8 h10)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)

theorem seed15977 (r : Model) : Yes (asgn r) (seeds 15977) :=
  moveClause r 15977 (sparseMask 0x65015d016401680186018a06ea06f606fc077c077e078007b407b807be07c40838083a083c09740975097c0980098409c409c609ca09cc0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq179 r) rfl
  let h7 := pos h (eq181 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq892 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1219 r) rfl
  let h18 := pos h (eq987 r) rfl
  let h19 := pos h (eq989 r) rfl
  let h20 := pos h (eq992 r) rfl
  let h21 := pos h (eq995 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq196 r) rfl
  let h28 := pos h (eq198 r) rfl
  fourTest r.q 6 10 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_0_7_10p r h6 h7)
    (cut6_7_z_up r 7 0 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut0_6_10_7p r h11 h12 h13)
    (cut0_10_z_6p r 10 h14 h15 h16 h17)
    (cut0_7_10_up r 0 h18 h19 h20 h21)
    (cut7_6_z_up r 0 7 h22 h23 h24)
    (cut7_10_z_up r 0 6 h25 h26)
    (cut7_0_z_10p r 0 h27 h28)

theorem seed15978 (r : Model) : Yes (asgn r) (seeds 15978) :=
  moveClause r 15978 (sparseMask 0x6501600164016506ea06f006f6079e090009040908090c095c095e096009740975097c0980098409c209c40c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq177 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq1211 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1219 r) rfl
  let h18 := pos h (eq1153 r) rfl
  let h19 := pos h (eq1155 r) rfl
  let h20 := pos h (eq1157 r) rfl
  let h21 := pos h (eq1159 r) rfl
  let h22 := pos h (eq976 r) rfl
  fourTest r.q 6 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_0_9_10p r h6 h7)
    (cut6_9_z_up r 9 0 h8 h9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut0_6_10_9p r h11 h12 h13)
    (cut0_10_z_6p r 10 h14 h15 h16 h17)
    (cut0_9_10_up r 0 h18 h19 h20 h21)
    (cut9_6_z_up r 0 9 h22)
    (cut9_10_z_up r 0 6)
    (cut9_0_z_10p r 0)

theorem seed15979 (r : Model) : Yes (asgn r) (seeds 15979) :=
  moveClause r 15979 (sparseMask 0x15d01fd0294029602aa02ac071007140716077c077e078007d607d807da07dc0838083a083c09750988098c098e099009c409c609ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq331 r) rfl
  let h7 := pos h (eq332 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq1225 r) rfl
  let h18 := pos h (eq1004 r) rfl
  let h19 := pos h (eq1005 r) rfl
  let h20 := pos h (eq1006 r) rfl
  let h21 := pos h (eq1007 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq342 r) rfl
  let h28 := pos h (eq343 r) rfl
  fourTest r.q 6 10 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_1_7_10p r h6 h7)
    (cut6_7_z_up r 7 1 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut1_6_10_7p r h11 h12 h13)
    (cut1_10_z_6p r 10 h14 h15 h16 h17)
    (cut1_7_10_up r 1 h18 h19 h20 h21)
    (cut7_6_z_up r 1 7 h22 h23 h24)
    (cut7_10_z_up r 1 6 h25 h26)
    (cut7_1_z_10p r 1 h27 h28)

theorem seed15980 (r : Model) : Yes (asgn r) (seeds 15980) :=
  moveClause r 15980 (sparseMask 0x15d031103a203a403b803ba0726072a072c077c077e078007ea07ec07ee07f00838083a083c097509940998099a099c09c409c609ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq466 r) rfl
  let h7 := pos h (eq467 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1231 r) rfl
  let h18 := pos h (eq1014 r) rfl
  let h19 := pos h (eq1015 r) rfl
  let h20 := pos h (eq1016 r) rfl
  let h21 := pos h (eq1017 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq477 r) rfl
  let h28 := pos h (eq478 r) rfl
  fourTest r.q 6 10 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_2_7_10p r h6 h7)
    (cut6_7_z_up r 7 2 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_2_z_up r 6 10)
    (cut10_7_z_up r 6 2)
    (cut2_6_10_7p r h11 h12 h13)
    (cut2_10_z_6p r 10 h14 h15 h16 h17)
    (cut2_7_10_up r 2 h18 h19 h20 h21)
    (cut7_6_z_up r 2 7 h22 h23 h24)
    (cut7_10_z_up r 2 6 h25 h26)
    (cut7_2_z_10p r 2 h27 h28)

theorem seed15981 (r : Model) : Yes (asgn r) (seeds 15981) :=
  moveClause r 15981 (sparseMask 0x161031103a003a403ce07260728072c078e07900898089a089c089e08de08e008e2097509940998099a099c09c209c609d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq465 r) rfl
  let h7 := pos h (eq467 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1231 r) rfl
  let h18 := pos h (eq1101 r) rfl
  let h19 := pos h (eq1102 r) rfl
  let h20 := pos h (eq1103 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq1257 r) rfl
  let h25 := pos h (eq488 r) rfl
  fourTest r.q 6 10 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_8_up r 6 h4 h5)
    (cut6_2_8_10p r h6 h7)
    (cut6_8_z_up r 8 2 h8 h9 h10)
    (cut10_6_z_up r 6 8)
    (cut10_2_z_up r 6 10)
    (cut10_8_z_up r 6 2)
    (cut2_6_10_8p r h11 h12 h13)
    (cut2_10_z_6p r 10 h14 h15 h16 h17)
    (cut2_8_10_up r 2 h18 h19 h20 h21)
    (cut8_6_z_up r 2 8 h22 h23)
    (cut8_10_z_up r 2 6 h24)
    (cut8_2_z_10p r 2 h25)

theorem seed15982 (r : Model) : Yes (asgn r) (seeds 15982) :=
  moveClause r 15982 (sparseMask 0x165031103a003a207260728072a079e09260928092a092c095c095e0960097509940998099a099c09c209c40aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq465 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1231 r) rfl
  let h18 := pos h (eq1172 r) rfl
  let h19 := pos h (eq1173 r) rfl
  let h20 := pos h (eq1174 r) rfl
  let h21 := pos h (eq1175 r) rfl
  let h22 := pos h (eq976 r) rfl
  fourTest r.q 6 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_2_9_10p r h6 h7)
    (cut6_9_z_up r 9 2 h8 h9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_2_z_up r 6 10)
    (cut10_9_z_up r 6 2)
    (cut2_6_10_9p r h11 h12 h13)
    (cut2_10_z_6p r 10 h14 h15 h16 h17)
    (cut2_9_10_up r 2 h18 h19 h20 h21)
    (cut9_6_z_up r 2 9 h22)
    (cut9_10_z_up r 2 6)
    (cut9_2_z_10p r 2)

theorem seed15983 (r : Model) : Yes (asgn r) (seeds 15983) :=
  moveClause r 15983 (sparseMask 0x15d041f04aa04ac04c004c2073c07400742077c077e078007fe0800080208040838083a083c097509a009a409a609a809c409c609ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq598 r) rfl
  let h7 := pos h (eq599 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1024 r) rfl
  let h19 := pos h (eq1025 r) rfl
  let h20 := pos h (eq1026 r) rfl
  let h21 := pos h (eq1027 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq610 r) rfl
  fourTest r.q 6 10 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_3_7_10p r h6 h7)
    (cut6_7_z_up r 7 3 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut3_6_10_7p r h11 h12 h13)
    (cut3_10_z_6p r 10 h14 h15 h16 h17)
    (cut3_7_10_up r 3 h18 h19 h20 h21)
    (cut7_6_z_up r 3 7 h22 h23 h24)
    (cut7_10_z_up r 3 6 h25 h26)
    (cut7_3_z_10p r 3 h27 h28)

theorem seed15984 (r : Model) : Yes (asgn r) (seeds 15984) :=
  moveClause r 15984 (sparseMask 0x161041f04a804ac04d6073c073e0742078e079008aa08ac08ae08b008de08e008e2097509a009a409a609a809c209c609d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq599 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1110 r) rfl
  let h19 := pos h (eq1111 r) rfl
  let h20 := pos h (eq1112 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq1257 r) rfl
  let h25 := pos h (eq620 r) rfl
  fourTest r.q 6 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_8_up r 6 h4 h5)
    (cut6_3_8_10p r h6 h7)
    (cut6_8_z_up r 8 3 h8 h9 h10)
    (cut10_6_z_up r 6 8)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut3_6_10_8p r h11 h12 h13)
    (cut3_10_z_6p r 10 h14 h15 h16 h17)
    (cut3_8_10_up r 3 h18 h19 h20 h21)
    (cut8_6_z_up r 3 8 h22 h23)
    (cut8_10_z_up r 3 6 h24)
    (cut8_3_z_10p r 3 h25)

theorem seed15985 (r : Model) : Yes (asgn r) (seeds 15985) :=
  moveClause r 15985 (sparseMask 0x165041f04a804aa073c073e0740079e093409360938093a095c095e0960097509a009a409a609a809c209c40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1179 r) rfl
  let h19 := pos h (eq1180 r) rfl
  let h20 := pos h (eq1181 r) rfl
  let h21 := pos h (eq1182 r) rfl
  let h22 := pos h (eq976 r) rfl
  fourTest r.q 6 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_3_9_10p r h6 h7)
    (cut6_9_z_up r 9 3 h8 h9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut3_6_10_9p r h11 h12 h13)
    (cut3_10_z_6p r 10 h14 h15 h16 h17)
    (cut3_9_10_up r 3 h18 h19 h20 h21)
    (cut9_6_z_up r 3 9 h22)
    (cut9_10_z_up r 3 6)
    (cut9_3_z_10p r 3)

theorem seed15986 (r : Model) : Yes (asgn r) (seeds 15986) :=
  moveClause r 15986 (sparseMask 0x15d052705ac05ae05c205c4075207560758077c077e078008120814081608180838083a083c097509ac09b009b209b409c409c609ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq727 r) rfl
  let h7 := pos h (eq728 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1243 r) rfl
  let h18 := pos h (eq1034 r) rfl
  let h19 := pos h (eq1035 r) rfl
  let h20 := pos h (eq1036 r) rfl
  let h21 := pos h (eq1037 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq738 r) rfl
  let h28 := pos h (eq739 r) rfl
  fourTest r.q 6 10 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_4_7_10p r h6 h7)
    (cut6_7_z_up r 7 4 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut4_6_10_7p r h11 h12 h13)
    (cut4_10_z_6p r 10 h14 h15 h16 h17)
    (cut4_7_10_up r 4 h18 h19 h20 h21)
    (cut7_6_z_up r 4 7 h22 h23 h24)
    (cut7_10_z_up r 4 6 h25 h26)
    (cut7_4_z_10p r 4 h27 h28)

theorem seed15987 (r : Model) : Yes (asgn r) (seeds 15987) :=
  moveClause r 15987 (sparseMask 0x161052705aa05ae05d8075207540758078e079008bc08be08c008c208de08e008e2097509ac09b009b209b409c209c609d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq726 r) rfl
  let h7 := pos h (eq728 r) rfl
  let h8 := pos h (eq1136 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1243 r) rfl
  let h18 := pos h (eq1119 r) rfl
  let h19 := pos h (eq1120 r) rfl
  let h20 := pos h (eq1121 r) rfl
  let h21 := pos h (eq1122 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq1257 r) rfl
  let h25 := pos h (eq749 r) rfl
  fourTest r.q 6 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_8_up r 6 h4 h5)
    (cut6_4_8_10p r h6 h7)
    (cut6_8_z_up r 8 4 h8 h9 h10)
    (cut10_6_z_up r 6 8)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut4_6_10_8p r h11 h12 h13)
    (cut4_10_z_6p r 10 h14 h15 h16 h17)
    (cut4_8_10_up r 4 h18 h19 h20 h21)
    (cut8_6_z_up r 4 8 h22 h23)
    (cut8_10_z_up r 4 6 h24)
    (cut8_4_z_10p r 4 h25)

theorem seed15988 (r : Model) : Yes (asgn r) (seeds 15988) :=
  moveClause r 15988 (sparseMask 0x165052705aa05ac075207540756079e0942094409460948095c095e0960097509ac09b009b209b409c209c40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq726 r) rfl
  let h7 := pos h (eq727 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1243 r) rfl
  let h18 := pos h (eq1186 r) rfl
  let h19 := pos h (eq1187 r) rfl
  let h20 := pos h (eq1188 r) rfl
  let h21 := pos h (eq1189 r) rfl
  let h22 := pos h (eq976 r) rfl
  fourTest r.q 6 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_4_9_10p r h6 h7)
    (cut6_9_z_up r 9 4 h8 h9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut4_6_10_9p r h11 h12 h13)
    (cut4_10_z_6p r 10 h14 h15 h16 h17)
    (cut4_9_10_up r 4 h18 h19 h20 h21)
    (cut9_6_z_up r 4 9 h22)
    (cut9_10_z_up r 4 6)
    (cut9_4_z_10p r 4)

theorem seed15989 (r : Model) : Yes (asgn r) (seeds 15989) :=
  moveClause r 15989 (sparseMask 0x15d06210696069806aa06ac076a076c077c077e078007b108260828082a0838083a083c097509ba09bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq844 r) rfl
  let h7 := pos h (eq845 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq1044 r) rfl
  let h17 := pos h (eq1045 r) rfl
  let h18 := pos h (eq1046 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq961 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq854 r) rfl
  let h25 := pos h (eq855 r) rfl
  fourTest r.q 6 10 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_5_7_10p r h6 h7)
    (cut6_7_z_up r 7 5 h8 h9 h10)
    (cut10_6_z_up r 6 7)
    (cut10_5_z_up r 6 10)
    (cut10_7_z_up r 6 5)
    (cut5_6_10_7p r h11 h12)
    (cut5_10_z_6p r 10 h13 h14 h15)
    (cut5_7_10_up r 5 h16 h17 h18)
    (cut7_6_z_up r 5 7 h19 h20 h21)
    (cut7_10_z_up r 5 6 h22 h23)
    (cut7_5_z_10p r 5 h24 h25)

theorem seed15990 (r : Model) : Yes (asgn r) (seeds 15990) :=
  moveClause r 15990 (sparseMask 0x1650621069406960768076a079e08fd095009520954095c095e0960097509ba09bc09be09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq843 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq1193 r) rfl
  let h17 := pos h (eq1194 r) rfl
  let h18 := pos h (eq1195 r) rfl
  let h19 := pos h (eq976 r) rfl
  fourTest r.q 6 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_5_9_10p r h6 h7)
    (cut6_9_z_up r 9 5 h8 h9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut5_6_10_9p r h11 h12)
    (cut5_10_z_6p r 10 h13 h14 h15)
    (cut5_9_10_up r 5 h16 h17 h18)
    (cut9_6_z_up r 5 9 h19)
    (cut9_10_z_up r 5 6)
    (cut9_5_z_10p r 5)

theorem seed15991 (r : Model) : Yes (asgn r) (seeds 15991) :=
  moveClause r 15991 (sparseMask 0x165077c079e07c708380905095e09600966097509c209c409ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1251 r) rfl
  let h6 := pos h (eq1053 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq959 r) rfl
  let h10 := pos h (eq1254 r) rfl
  let h11 := pos h (eq1255 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq976 r) rfl
  fourTest r.q 6 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_10_9_up r 6 h4 h5)
    (cut6_7_9_10p r h6)
    (cut6_9_z_7p r 9 h7 h8)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut7_6_10_9p r h9)
    (cut7_10_z_up r 10 6 h10 h11)
    (cut7_9_10_up r 7 h12)
    (cut9_6_z_up r 7 9 h13)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)

theorem seed15992 (r : Model) : Yes (asgn r) (seeds 15992) :=
  moveClause r 15992 (sparseMask 0x15d077e0780078e07bb083a083c0848087908e008ec097509c409c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq1137 r) rfl
  let h7 := pos h (eq1054 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq1257 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq960 r) rfl
  let h13 := pos h (eq961 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1143 r) rfl
  fourTest r.q 6 10 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_8_7_10p r h6)
    (cut6_7_z_8p r 7 h7 h8)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut8_6_10_up r 7 h9)
    (cut8_10_z_up r 10 6 h10)
    (cut8_7_10_up r 8 h11)
    (cut7_6_8_up r 7 h12 h13)
    (cut7_10_8_up r 6 h14)
    (cut7_8_z_10p r 8 h15)

theorem seed15993 (r : Model) : Yes (asgn r) (seeds 15993) :=
  moveClause r 15993 (sparseMask 0x15d077c078007c10838083c090f095e0966097509c409c609ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1251 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq1200 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq959 r) rfl
  let h10 := pos h (eq961 r) rfl
  let h11 := pos h (eq1254 r) rfl
  let h12 := pos h (eq1204 r) rfl
  fourTest r.q 6 10 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_10_7_up r 6 h4 h5)
    (cut6_9_7_10p r h6)
    (cut6_7_z_9p r 7 h7 h8)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)
    (cut9_7_10_up r 9)
    (cut7_6_9_up r 7 h9 h10)
    (cut7_10_9_up r 6 h11)
    (cut7_9_z_10p r 9 h12)

theorem seed15994 (r : Model) : Yes (asgn r) (seeds 15994) :=
  moveClause r 15994 (sparseMask 0x1610790087308de08e2090f095c097509c209c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1250 r) rfl
  let h5 := pos h (eq1252 r) rfl
  let h6 := pos h (eq1199 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq969 r) rfl
  fourTest r.q 6 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_10_8_up r 6 h4 h5)
    (cut6_9_8_10p r h6)
    (cut6_8_z_9p r 8 h7 h8)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)
    (cut9_8_10_up r 9)
    (cut8_6_9_up r 8 h9)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)

theorem seed15995 (r : Model) : Yes (asgn r) (seeds 15995) :=
  moveClause r 15995 (sparseMask 0x36004000470054005e00680183018a018e01a601aa01e201e801f401fa020002ac02ae02c002c207b407b807c407ca07d607d807dc07de0848084a0868086c0876087c08860888088a088c088e08ec08ee09e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq242 r) rfl
  let h15 := pos h (eq245 r) rfl
  let h16 := pos h (eq251 r) rfl
  let h17 := pos h (eq254 r) rfl
  let h18 := pos h (eq257 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1079 r) rfl
  let h21 := pos h (eq1084 r) rfl
  let h22 := pos h (eq1087 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq28 r) rfl
  let h28 := pos h (eq33 r) rfl
  let h29 := pos h (eq43 r) rfl
  let h30 := pos h (eq48 r) rfl
  let h31 := pos h (eq53 r) rfl
  let h32 := pos h (eq1092 r) rfl
  let h33 := pos h (eq1093 r) rfl
  let h34 := pos h (eq1094 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq212 r) rfl
  let h40 := pos h (eq214 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 7 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_1_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_1_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_8_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_8p r 0 h23 h24 h25 h26)
    (cut1_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut1_8_z_up r 0 1 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 1 8 h37 h38)
    (cut8_0_z_up r 1 7 h39 h40)
    (cut8_1_z_up r 1 0 h41 h42)

theorem seed15996 (r : Model) : Yes (asgn r) (seeds 15996) :=
  moveClause r 15996 (sparseMask 0x47008e0092009a009e00a20183018a018e01a601aa02f602fc0308030e031403ba03bc03ce03d007b407b807c407ca07ea07ec07f007f20848084a0868086c0876087c0898089a089c089e08a008ec08ee0a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq380 r) rfl
  let h15 := pos h (eq383 r) rfl
  let h16 := pos h (eq389 r) rfl
  let h17 := pos h (eq392 r) rfl
  let h18 := pos h (eq395 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1079 r) rfl
  let h21 := pos h (eq1084 r) rfl
  let h22 := pos h (eq1087 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq74 r) rfl
  let h29 := pos h (eq78 r) rfl
  let h30 := pos h (eq80 r) rfl
  let h31 := pos h (eq82 r) rfl
  let h32 := pos h (eq1101 r) rfl
  let h33 := pos h (eq1102 r) rfl
  let h34 := pos h (eq1103 r) rfl
  let h35 := pos h (eq1104 r) rfl
  let h36 := pos h (eq1105 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq212 r) rfl
  let h40 := pos h (eq214 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  fourTest r.q 7 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_2_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_2_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_8_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_8p r 0 h23 h24 h25 h26)
    (cut2_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut2_8_z_up r 0 2 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 2 8 h37 h38)
    (cut8_0_z_up r 2 7 h39 h40)
    (cut8_2_z_up r 2 0 h41 h42)

theorem seed15997 (r : Model) : Yes (asgn r) (seeds 15997) :=
  moveClause r 15997 (sparseMask 0x47008e0092009a009e00a201860187018e01c002f602fc0308030e031403b803bc03e207b407b807be07ca07ea07ec07ee07f2085609000904090c091209260928092a092c092e096609680a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq380 r) rfl
  let h15 := pos h (eq383 r) rfl
  let h16 := pos h (eq389 r) rfl
  let h17 := pos h (eq392 r) rfl
  let h18 := pos h (eq395 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1159 r) rfl
  let h22 := pos h (eq1162 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq74 r) rfl
  let h29 := pos h (eq78 r) rfl
  let h30 := pos h (eq80 r) rfl
  let h31 := pos h (eq82 r) rfl
  let h32 := pos h (eq1172 r) rfl
  let h33 := pos h (eq1173 r) rfl
  let h34 := pos h (eq1174 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 7 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_2_9_up r 0 h6 h7)
    (cut7_9_z_up r 9 2 h8 h9)
    (cut0_7_z_9p r 7 h10 h11 h12 h13)
    (cut0_2_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_9_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_9p r 0 h23 h24 h25 h26)
    (cut2_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut2_9_z_up r 0 2 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 2 9 h37)
    (cut9_0_z_up r 2 7 h38)
    (cut9_2_z_up r 2 0 h39)

theorem seed15998 (r : Model) : Yes (asgn r) (seeds 15998) :=
  moveClause r 15998 (sparseMask 0x47008e0092009a009e00a20186018a018b02f602fc0308030e031403b803ba07b407b807be07c407ea07ec07ee07f00974097809800984099409960998099a099c09ca09cc0a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq478 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq380 r) rfl
  let h15 := pos h (eq383 r) rfl
  let h16 := pos h (eq389 r) rfl
  let h17 := pos h (eq392 r) rfl
  let h18 := pos h (eq395 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1213 r) rfl
  let h21 := pos h (eq1217 r) rfl
  let h22 := pos h (eq1219 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1017 r) rfl
  let h27 := pos h (eq72 r) rfl
  let h28 := pos h (eq74 r) rfl
  let h29 := pos h (eq78 r) rfl
  let h30 := pos h (eq80 r) rfl
  let h31 := pos h (eq82 r) rfl
  let h32 := pos h (eq1227 r) rfl
  let h33 := pos h (eq1228 r) rfl
  let h34 := pos h (eq1229 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 7 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_2_10_up r 0 h6 h7)
    (cut7_10_z_up r 10 2 h8 h9)
    (cut0_7_z_10p r 7 h10 h11 h12 h13)
    (cut0_2_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_10_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_10p r 0 h23 h24 h25 h26)
    (cut2_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut2_10_z_up r 0 2 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 2 10)
    (cut10_0_z_up r 2 7)
    (cut10_2_z_up r 2 0)

theorem seed15999 (r : Model) : Yes (asgn r) (seeds 15999) :=
  moveClause r 15999 (sparseMask 0x4700c800cc00d400d800dc0183018a018e01a601aa0404040a0416041c042204c204c404d604d807b407b807c407ca07fe0800080408060848084a0868086c0876087c08aa08ac08ae08b008b208ec08ee0ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq515 r) rfl
  let h15 := pos h (eq518 r) rfl
  let h16 := pos h (eq524 r) rfl
  let h17 := pos h (eq527 r) rfl
  let h18 := pos h (eq530 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1079 r) rfl
  let h21 := pos h (eq1084 r) rfl
  let h22 := pos h (eq1087 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq103 r) rfl
  let h29 := pos h (eq107 r) rfl
  let h30 := pos h (eq109 r) rfl
  let h31 := pos h (eq111 r) rfl
  let h32 := pos h (eq1110 r) rfl
  let h33 := pos h (eq1111 r) rfl
  let h34 := pos h (eq1112 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq212 r) rfl
  let h40 := pos h (eq214 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 7 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_3_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_3_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_8_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_8p r 0 h23 h24 h25 h26)
    (cut3_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut3_8_z_up r 0 3 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 3 8 h37 h38)
    (cut8_0_z_up r 3 7 h39 h40)
    (cut8_3_z_up r 3 0 h41 h42)

end ElevenFiveSAT
