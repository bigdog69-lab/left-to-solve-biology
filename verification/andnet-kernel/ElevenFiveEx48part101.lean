import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16160 (r : Model) : Yes (asgn r) (seeds 16160) :=
  moveClause r 16160 (sparseMask 0x51008e00920096009e00a201a301aa01c002f602fc0302030e031403d003e20868086c0870087c0898089a089c08a008f6090009040908091209260928092a092c092e096e0a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq380 r) rfl
  let h12 := pos h (eq383 r) rfl
  let h13 := pos h (eq386 r) rfl
  let h14 := pos h (eq392 r) rfl
  let h15 := pos h (eq395 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1162 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq80 r) rfl
  let h28 := pos h (eq82 r) rfl
  let h29 := pos h (eq1172 r) rfl
  let h30 := pos h (eq1173 r) rfl
  let h31 := pos h (eq1174 r) rfl
  let h32 := pos h (eq1175 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 8 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_2_9_up r 0 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_2_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_9_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_9p r 0 h20 h21 h22 h23)
    (cut2_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut2_9_z_up r 0 2 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 2 9 h34)
    (cut9_0_z_up r 2 8 h35)
    (cut9_2_z_up r 2 0 h36)

theorem seed16161 (r : Model) : Yes (asgn r) (seeds 16161) :=
  moveClause r 16161 (sparseMask 0x51008e00920096009e00a201a601a702f602fc0302030e031403ce0868086c087008760898089a089c089e09740978097c0984099409960998099a099c09d00a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq488 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq380 r) rfl
  let h12 := pos h (eq383 r) rfl
  let h13 := pos h (eq386 r) rfl
  let h14 := pos h (eq392 r) rfl
  let h15 := pos h (eq395 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1219 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1104 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq80 r) rfl
  let h28 := pos h (eq82 r) rfl
  let h29 := pos h (eq1227 r) rfl
  let h30 := pos h (eq1228 r) rfl
  let h31 := pos h (eq1229 r) rfl
  let h32 := pos h (eq1230 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 8 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_2_10_up r 0 h5)
    (cut8_10_z_up r 10 2 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_2_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_10_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_10p r 0 h20 h21 h22 h23)
    (cut2_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut2_10_z_up r 0 2 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 2 10)
    (cut10_0_z_up r 2 8)
    (cut10_2_z_up r 2 0)

theorem seed16162 (r : Model) : Yes (asgn r) (seeds 16162) :=
  moveClause r 16162 (sparseMask 0x5100c800cc00d000d800dc01a301aa01c00404040a0410041c042204d804ea0868086c0870087c08aa08ac08ae08b208f60900090409080912093409360938093a093c096e0ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq515 r) rfl
  let h12 := pos h (eq518 r) rfl
  let h13 := pos h (eq521 r) rfl
  let h14 := pos h (eq527 r) rfl
  let h15 := pos h (eq530 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1162 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq109 r) rfl
  let h28 := pos h (eq111 r) rfl
  let h29 := pos h (eq1179 r) rfl
  let h30 := pos h (eq1180 r) rfl
  let h31 := pos h (eq1181 r) rfl
  let h32 := pos h (eq1182 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 8 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_3_9_up r 0 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_3_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_9_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_9p r 0 h20 h21 h22 h23)
    (cut3_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut3_9_z_up r 0 3 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 3 9 h34)
    (cut9_0_z_up r 3 8 h35)
    (cut9_3_z_up r 3 0 h36)

theorem seed16163 (r : Model) : Yes (asgn r) (seeds 16163) :=
  moveClause r 16163 (sparseMask 0x5100c800cc00d000d800dc01a601a70404040a0410041c042204d60868086c0870087608aa08ac08ae08b009740978097c098409a009a209a409a609a809d00ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq515 r) rfl
  let h12 := pos h (eq518 r) rfl
  let h13 := pos h (eq521 r) rfl
  let h14 := pos h (eq527 r) rfl
  let h15 := pos h (eq530 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1219 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq109 r) rfl
  let h28 := pos h (eq111 r) rfl
  let h29 := pos h (eq1233 r) rfl
  let h30 := pos h (eq1234 r) rfl
  let h31 := pos h (eq1235 r) rfl
  let h32 := pos h (eq1236 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 8 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_3_10_up r 0 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_3_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_10_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_10p r 0 h20 h21 h22 h23)
    (cut3_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut3_10_z_up r 0 3 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 3 10)
    (cut10_0_z_up r 3 8)
    (cut10_3_z_up r 3 0)

theorem seed16164 (r : Model) : Yes (asgn r) (seeds 16164) :=
  moveClause r 16164 (sparseMask 0x5101020106010a0112011601a301aa01c0050c051205180524052a05da05ec0868086c0870087c08bc08be08c008c408f609000904090809120942094409460948094a096e0b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq647 r) rfl
  let h12 := pos h (eq650 r) rfl
  let h13 := pos h (eq653 r) rfl
  let h14 := pos h (eq659 r) rfl
  let h15 := pos h (eq662 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1162 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1123 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq138 r) rfl
  let h28 := pos h (eq140 r) rfl
  let h29 := pos h (eq1186 r) rfl
  let h30 := pos h (eq1187 r) rfl
  let h31 := pos h (eq1188 r) rfl
  let h32 := pos h (eq1189 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 8 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_4_9_up r 0 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_4_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_9_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_9p r 0 h20 h21 h22 h23)
    (cut4_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut4_9_z_up r 0 4 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 4 9 h34)
    (cut9_0_z_up r 4 8 h35)
    (cut9_4_z_up r 4 0 h36)

theorem seed16165 (r : Model) : Yes (asgn r) (seeds 16165) :=
  moveClause r 16165 (sparseMask 0x5101020106010a0112011601a601a7050c051205180524052a05d80868086c0870087608bc08be08c008c209740978097c098409ac09ae09b009b209b409d00b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq749 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq647 r) rfl
  let h12 := pos h (eq650 r) rfl
  let h13 := pos h (eq653 r) rfl
  let h14 := pos h (eq659 r) rfl
  let h15 := pos h (eq662 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1219 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq138 r) rfl
  let h28 := pos h (eq140 r) rfl
  let h29 := pos h (eq1239 r) rfl
  let h30 := pos h (eq1240 r) rfl
  let h31 := pos h (eq1241 r) rfl
  let h32 := pos h (eq1242 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 8 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_4_10_up r 0 h5)
    (cut8_10_z_up r 10 4 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_4_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_10_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_10p r 0 h20 h21 h22 h23)
    (cut4_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut4_10_z_up r 0 4 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 4 10)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)

theorem seed16166 (r : Model) : Yes (asgn r) (seeds 16166) :=
  moveClause r 16166 (sparseMask 0x51013401380140014401a301aa01c0060c0612061e062406c006d00868086c0870087c08ce08d008d408f608fd0904090809120950095209540956096e0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq865 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq775 r) rfl
  let h12 := pos h (eq778 r) rfl
  let h13 := pos h (eq784 r) rfl
  let h14 := pos h (eq787 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1162 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1131 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq161 r) rfl
  let h24 := pos h (eq163 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1195 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq1148 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 8 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_5_9_up r 0 h5)
    (cut8_9_z_up r 9 5 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_5_8_up r 0 h11 h12 h13 h14)
    (cut0_9_8_5p r h15 h16 h17)
    (cut5_8_z_9p r 0 h18 h19 h20)
    (cut5_0_z_8p r 0 h21 h22 h23 h24)
    (cut5_9_z_up r 0 5 h25 h26 h27 h28)
    (cut9_8_z_up r 5 9 h29)
    (cut9_0_z_up r 5 8 h30)
    (cut9_5_z_up r 5 0 h31)

theorem seed16167 (r : Model) : Yes (asgn r) (seeds 16167) :=
  moveClause r 16167 (sparseMask 0x51013401380140014401a601a7060c0612061e062406be0868086c0870087608ce08d008d209710978097c098409b809ba09bc09be09d00b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq864 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq775 r) rfl
  let h12 := pos h (eq778 r) rfl
  let h13 := pos h (eq784 r) rfl
  let h14 := pos h (eq787 r) rfl
  let h15 := pos h (eq1213 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1219 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1130 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq161 r) rfl
  let h24 := pos h (eq163 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1246 r) rfl
  let h27 := pos h (eq1247 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 8 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_5_10_up r 0 h5)
    (cut8_10_z_up r 10 5 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_5_8_up r 0 h11 h12 h13 h14)
    (cut0_10_8_5p r h15 h16 h17)
    (cut5_8_z_10p r 0 h18 h19 h20)
    (cut5_0_z_8p r 0 h21 h22 h23 h24)
    (cut5_10_z_up r 0 5 h25 h26 h27 h28)
    (cut10_8_z_up r 5 10)
    (cut10_0_z_up r 5 8)
    (cut10_5_z_up r 5 0)

theorem seed16168 (r : Model) : Yes (asgn r) (seeds 16168) :=
  moveClause r 16168 (sparseMask 0x5101600168016c01a301aa01c006ea06f006fc07020790079e0868086c0870087c08de08e208f60900090109080912095c095e0960096e0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq969 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1162 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1138 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq181 r) rfl
  let h22 := pos h (eq183 r) rfl
  let h23 := pos h (eq1199 r) rfl
  let h24 := pos h (eq1200 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 8 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_6_9_up r 0 h5)
    (cut8_9_z_up r 9 6 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_6_8_up r 0 h11 h12 h13 h14)
    (cut0_9_8_6p r h15 h16 h17)
    (cut6_8_z_9p r 0 h18 h19)
    (cut6_0_z_8p r 0 h20 h21 h22)
    (cut6_9_z_up r 0 6 h23 h24 h25)
    (cut9_8_z_up r 6 9 h26)
    (cut9_0_z_up r 6 8 h27)
    (cut9_6_z_up r 6 0 h28)

theorem seed16169 (r : Model) : Yes (asgn r) (seeds 16169) :=
  moveClause r 16169 (sparseMask 0x5101600168016c01a601a706ea06f006fc0702078e0868086c0870087608de08e009740975097c098409c209c409c609d00bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq968 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1211 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1219 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq181 r) rfl
  let h22 := pos h (eq183 r) rfl
  let h23 := pos h (eq1250 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 8 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_6_10_up r 0 h5)
    (cut8_10_z_up r 10 6 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_6_8_up r 0 h11 h12 h13 h14)
    (cut0_10_8_6p r h15 h16 h17)
    (cut6_8_z_10p r 0 h18 h19)
    (cut6_0_z_8p r 0 h20 h21 h22)
    (cut6_10_z_up r 0 6 h23 h24 h25)
    (cut10_8_z_up r 6 10)
    (cut10_0_z_up r 6 8)
    (cut10_6_z_up r 6 0)

theorem seed16170 (r : Model) : Yes (asgn r) (seeds 16170) :=
  moveClause r 16170 (sparseMask 0x51018a018e01a301aa01c007b407b807c407ca084a08560868086c0870087c08ee08f6090009040905091209660968096e0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq1062 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq987 r) rfl
  let h12 := pos h (eq989 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq998 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1155 r) rfl
  let h17 := pos h (eq1162 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq198 r) rfl
  let h20 := pos h (eq200 r) rfl
  let h21 := pos h (eq1204 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 8 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_7_9_up r 0 h5)
    (cut8_9_z_up r 9 7 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_7_8_up r 0 h11 h12 h13 h14)
    (cut0_9_8_7p r h15 h16 h17)
    (cut7_8_z_9p r 0 h18)
    (cut7_0_z_8p r 0 h19 h20)
    (cut7_9_z_up r 0 7 h21 h22)
    (cut9_8_z_up r 7 9 h23)
    (cut9_0_z_up r 7 8 h24)
    (cut9_7_z_up r 7 0 h25)

theorem seed16171 (r : Model) : Yes (asgn r) (seeds 16171) :=
  moveClause r 16171 (sparseMask 0x51018a018e01a601a707b407b807c407ca08480868086c0870087608ec097409780979098409ca09cc09d00c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq987 r) rfl
  let h12 := pos h (eq989 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq998 r) rfl
  let h15 := pos h (eq1211 r) rfl
  let h16 := pos h (eq1213 r) rfl
  let h17 := pos h (eq1219 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq198 r) rfl
  let h20 := pos h (eq200 r) rfl
  let h21 := pos h (eq1254 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 8 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_7_10_up r 0 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_7_8_up r 0 h11 h12 h13 h14)
    (cut0_10_8_7p r h15 h16 h17)
    (cut7_8_z_10p r 0 h18)
    (cut7_0_z_8p r 0 h19 h20)
    (cut7_10_z_up r 0 7 h21 h22)
    (cut10_8_z_up r 7 10)
    (cut10_0_z_up r 7 8)
    (cut10_7_z_up r 7 0)

theorem seed16172 (r : Model) : Yes (asgn r) (seeds 16172) :=
  moveClause r 16172 (sparseMask 0x5101a601a701c00868086c08700876090009040908091209740978097c09810c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq1077 r) rfl
  let h6 := pos h (eq1079 r) rfl
  let h7 := pos h (eq1081 r) rfl
  let h8 := pos h (eq1084 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1162 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq225 r) rfl
  fourTest r.q 8 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut0_8_z_10p r 8 h5 h6 h7 h8)
    (cut0_9_8_up r 0 h9 h10 h11 h12)
    (cut0_10_8_9p r h13 h14 h15)
    (cut9_8_z_10p r 0)
    (cut9_0_z_up r 0 8 h16)
    (cut9_10_z_up r 0 9)
    (cut10_8_z_up r 9 10)
    (cut10_0_z_up r 9 8)
    (cut10_9_z_up r 9 0)

theorem seed16173 (r : Model) : Yes (asgn r) (seeds 16173) :=
  moveClause r 16173 (sparseMask 0x5101a301aa0868086c0870087c090009040908090f09740978097c09840ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq1077 r) rfl
  let h6 := pos h (eq1079 r) rfl
  let h7 := pos h (eq1081 r) rfl
  let h8 := pos h (eq1087 r) rfl
  let h9 := pos h (eq1211 r) rfl
  let h10 := pos h (eq1213 r) rfl
  let h11 := pos h (eq1215 r) rfl
  let h12 := pos h (eq1219 r) rfl
  let h13 := pos h (eq1153 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  fourTest r.q 8 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_10_9_up r 0)
    (cut8_9_z_10p r 9)
    (cut0_8_z_9p r 8 h5 h6 h7 h8)
    (cut0_10_8_up r 0 h9 h10 h11 h12)
    (cut0_9_8_10p r h13 h14 h15)
    (cut10_8_z_up r 0 9)
    (cut10_0_z_up r 0 8)
    (cut10_9_z_up r 0 10)
    (cut9_8_10_up r 9)
    (cut9_0_10_up r 8)
    (cut9_10_z_up r 10 0)

theorem seed16174 (r : Model) : Yes (asgn r) (seeds 16174) :=
  moveClause r 16174 (sparseMask 0x360040004a005e006801a301aa01c001e201e801ee01f101fa020002c202d40868086c0870087c08860888088a088e08f6090009040908090c09120918091a091c0920096e0a4f0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq28 r) rfl
  let h12 := pos h (eq33 r) rfl
  let h13 := pos h (eq38 r) rfl
  let h14 := pos h (eq48 r) rfl
  let h15 := pos h (eq53 r) rfl
  let h16 := pos h (eq1165 r) rfl
  let h17 := pos h (eq1166 r) rfl
  let h18 := pos h (eq1167 r) rfl
  let h19 := pos h (eq1169 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq254 r) rfl
  let h28 := pos h (eq257 r) rfl
  let h29 := pos h (eq1153 r) rfl
  let h30 := pos h (eq1155 r) rfl
  let h31 := pos h (eq1157 r) rfl
  let h32 := pos h (eq1159 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 8 1 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_0_9_up r 1 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_0_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_9_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_9p r 1 h20 h21 h22 h23)
    (cut0_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut0_9_z_up r 1 0 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 0 9 h34)
    (cut9_1_z_up r 0 8 h35)
    (cut9_0_z_up r 0 1 h36)

theorem seed16175 (r : Model) : Yes (asgn r) (seeds 16175) :=
  moveClause r 16175 (sparseMask 0x360040004a005e006801a601a701e201e801ee01f101fa020002c00868086c0870087608860888088a088c09740978097c098009840988098a098c099009d00a4f0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq28 r) rfl
  let h12 := pos h (eq33 r) rfl
  let h13 := pos h (eq38 r) rfl
  let h14 := pos h (eq48 r) rfl
  let h15 := pos h (eq53 r) rfl
  let h16 := pos h (eq1221 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1225 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq254 r) rfl
  let h28 := pos h (eq257 r) rfl
  let h29 := pos h (eq1211 r) rfl
  let h30 := pos h (eq1213 r) rfl
  let h31 := pos h (eq1215 r) rfl
  let h32 := pos h (eq1217 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 8 1 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_0_10_up r 1 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_0_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_10_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_10p r 1 h20 h21 h22 h23)
    (cut0_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut0_10_z_up r 1 0 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 0 10)
    (cut10_1_z_up r 0 8)
    (cut10_0_z_up r 0 1)

theorem seed16176 (r : Model) : Yes (asgn r) (seeds 16176) :=
  moveClause r 16176 (sparseMask 0x1a301f10218021a021c0220022202c202d403260328032a032e033003d003e208860888088a088e0898089a089c08a008f60918091a091c092009260928092a092c092e096e09e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq404 r) rfl
  let h12 := pos h (eq405 r) rfl
  let h13 := pos h (eq406 r) rfl
  let h14 := pos h (eq408 r) rfl
  let h15 := pos h (eq409 r) rfl
  let h16 := pos h (eq1165 r) rfl
  let h17 := pos h (eq1166 r) rfl
  let h18 := pos h (eq1167 r) rfl
  let h19 := pos h (eq1169 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq273 r) rfl
  let h28 := pos h (eq274 r) rfl
  let h29 := pos h (eq1172 r) rfl
  let h30 := pos h (eq1173 r) rfl
  let h31 := pos h (eq1174 r) rfl
  let h32 := pos h (eq1175 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 8 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_2_9_up r 1 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_2_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_9_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_9p r 1 h20 h21 h22 h23)
    (cut2_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut2_9_z_up r 1 2 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 2 9 h34)
    (cut9_1_z_up r 2 8 h35)
    (cut9_2_z_up r 2 1 h36)

theorem seed16177 (r : Model) : Yes (asgn r) (seeds 16177) :=
  moveClause r 16177 (sparseMask 0x1a701f10218021a021c0220022202c003260328032a032e033003ce08860888088a088c0898089a089c089e0988098a098c0990099409960998099a099c09d009e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq488 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq404 r) rfl
  let h12 := pos h (eq405 r) rfl
  let h13 := pos h (eq406 r) rfl
  let h14 := pos h (eq408 r) rfl
  let h15 := pos h (eq409 r) rfl
  let h16 := pos h (eq1221 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1225 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1104 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq273 r) rfl
  let h28 := pos h (eq274 r) rfl
  let h29 := pos h (eq1227 r) rfl
  let h30 := pos h (eq1228 r) rfl
  let h31 := pos h (eq1229 r) rfl
  let h32 := pos h (eq1230 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 8 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_2_10_up r 1 h5)
    (cut8_10_z_up r 10 2 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_2_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_10_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_10p r 1 h20 h21 h22 h23)
    (cut2_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut2_10_z_up r 1 2 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 2 10)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)

theorem seed16178 (r : Model) : Yes (asgn r) (seeds 16178) :=
  moveClause r 16178 (sparseMask 0x1a301f1023a023c023e0242024402c202d4043404360438043c043e04d804ea08860888088a088e08aa08ac08ae08b208f60918091a091c0920093409360938093a093c096e09f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq539 r) rfl
  let h12 := pos h (eq540 r) rfl
  let h13 := pos h (eq541 r) rfl
  let h14 := pos h (eq543 r) rfl
  let h15 := pos h (eq544 r) rfl
  let h16 := pos h (eq1165 r) rfl
  let h17 := pos h (eq1166 r) rfl
  let h18 := pos h (eq1167 r) rfl
  let h19 := pos h (eq1169 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq290 r) rfl
  let h28 := pos h (eq291 r) rfl
  let h29 := pos h (eq1179 r) rfl
  let h30 := pos h (eq1180 r) rfl
  let h31 := pos h (eq1181 r) rfl
  let h32 := pos h (eq1182 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 8 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_3_9_up r 1 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_3_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_9_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_9p r 1 h20 h21 h22 h23)
    (cut3_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut3_9_z_up r 1 3 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 3 9 h34)
    (cut9_1_z_up r 3 8 h35)
    (cut9_3_z_up r 3 1 h36)

theorem seed16179 (r : Model) : Yes (asgn r) (seeds 16179) :=
  moveClause r 16179 (sparseMask 0x1a701f1023a023c023e0242024402c0043404360438043c043e04d608860888088a088c08aa08ac08ae08b00988098a098c099009a009a209a409a609a809d009f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq539 r) rfl
  let h12 := pos h (eq540 r) rfl
  let h13 := pos h (eq541 r) rfl
  let h14 := pos h (eq543 r) rfl
  let h15 := pos h (eq544 r) rfl
  let h16 := pos h (eq1221 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1225 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq290 r) rfl
  let h28 := pos h (eq291 r) rfl
  let h29 := pos h (eq1233 r) rfl
  let h30 := pos h (eq1234 r) rfl
  let h31 := pos h (eq1235 r) rfl
  let h32 := pos h (eq1236 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 8 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_3_10_up r 1 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_3_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_10_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_10p r 1 h20 h21 h22 h23)
    (cut3_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut3_10_z_up r 1 3 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 3 10)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)

theorem seed16180 (r : Model) : Yes (asgn r) (seeds 16180) :=
  moveClause r 16180 (sparseMask 0x1a301f1025c025e02600264026602c202d4053c053e05400544054605da05ec08860888088a088e08bc08be08c008c408f60918091a091c09200942094409460948094a096e0a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq671 r) rfl
  let h12 := pos h (eq672 r) rfl
  let h13 := pos h (eq673 r) rfl
  let h14 := pos h (eq675 r) rfl
  let h15 := pos h (eq676 r) rfl
  let h16 := pos h (eq1165 r) rfl
  let h17 := pos h (eq1166 r) rfl
  let h18 := pos h (eq1167 r) rfl
  let h19 := pos h (eq1169 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1123 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq307 r) rfl
  let h28 := pos h (eq308 r) rfl
  let h29 := pos h (eq1186 r) rfl
  let h30 := pos h (eq1187 r) rfl
  let h31 := pos h (eq1188 r) rfl
  let h32 := pos h (eq1189 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 8 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_4_9_up r 1 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_4_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_9_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_9p r 1 h20 h21 h22 h23)
    (cut4_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut4_9_z_up r 1 4 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 4 9 h34)
    (cut9_1_z_up r 4 8 h35)
    (cut9_4_z_up r 4 1 h36)

theorem seed16181 (r : Model) : Yes (asgn r) (seeds 16181) :=
  moveClause r 16181 (sparseMask 0x1a701f1025c025e02600264026602c0053c053e05400544054605d808860888088a088c08bc08be08c008c20988098a098c099009ac09ae09b009b209b409d00a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq749 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq671 r) rfl
  let h12 := pos h (eq672 r) rfl
  let h13 := pos h (eq673 r) rfl
  let h14 := pos h (eq675 r) rfl
  let h15 := pos h (eq676 r) rfl
  let h16 := pos h (eq1221 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1225 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq307 r) rfl
  let h28 := pos h (eq308 r) rfl
  let h29 := pos h (eq1239 r) rfl
  let h30 := pos h (eq1240 r) rfl
  let h31 := pos h (eq1241 r) rfl
  let h32 := pos h (eq1242 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 8 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_4_10_up r 1 h5)
    (cut8_10_z_up r 10 4 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_4_8_up r 1 h11 h12 h13 h14 h15)
    (cut1_10_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_10p r 1 h20 h21 h22 h23)
    (cut4_1_z_8p r 1 h24 h25 h26 h27 h28)
    (cut4_10_z_up r 1 4 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 4 10)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)

theorem seed16182 (r : Model) : Yes (asgn r) (seeds 16182) :=
  moveClause r 16182 (sparseMask 0x1a301f10278027a027e028002c202d406340636063a063c06c006d008860888088a088e08ce08d008d408f608fd091a091c09200950095209540956096e0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq865 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq795 r) rfl
  let h12 := pos h (eq796 r) rfl
  let h13 := pos h (eq798 r) rfl
  let h14 := pos h (eq799 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1169 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1131 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq320 r) rfl
  let h24 := pos h (eq321 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1195 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq1148 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 8 1 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_5_9_up r 1 h5)
    (cut8_9_z_up r 9 5 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_5_8_up r 1 h11 h12 h13 h14)
    (cut1_9_8_5p r h15 h16 h17)
    (cut5_8_z_9p r 1 h18 h19 h20)
    (cut5_1_z_8p r 1 h21 h22 h23 h24)
    (cut5_9_z_up r 1 5 h25 h26 h27 h28)
    (cut9_8_z_up r 5 9 h29)
    (cut9_1_z_up r 5 8 h30)
    (cut9_5_z_up r 5 1 h31)

theorem seed16183 (r : Model) : Yes (asgn r) (seeds 16183) :=
  moveClause r 16183 (sparseMask 0x1a701f10278027a027e028002c006340636063a063c06be08860888088a088c08ce08d008d20971098a098c099009b809ba09bc09be09d00a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq864 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq795 r) rfl
  let h12 := pos h (eq796 r) rfl
  let h13 := pos h (eq798 r) rfl
  let h14 := pos h (eq799 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1225 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1130 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq320 r) rfl
  let h24 := pos h (eq321 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1246 r) rfl
  let h27 := pos h (eq1247 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 8 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_5_10_up r 1 h5)
    (cut8_10_z_up r 10 5 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_5_8_up r 1 h11 h12 h13 h14)
    (cut1_10_8_5p r h15 h16 h17)
    (cut5_8_z_10p r 1 h18 h19 h20)
    (cut5_1_z_8p r 1 h21 h22 h23 h24)
    (cut5_10_z_up r 1 5 h25 h26 h27 h28)
    (cut10_8_z_up r 5 10)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)

theorem seed16184 (r : Model) : Yes (asgn r) (seeds 16184) :=
  moveClause r 16184 (sparseMask 0x1a301f102ac02ae02c202d407d607d807dc07de084a085608860888088a088e08ee08f609050918091a092009660968096e0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq1062 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq1165 r) rfl
  let h16 := pos h (eq1166 r) rfl
  let h17 := pos h (eq1169 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq343 r) rfl
  let h20 := pos h (eq344 r) rfl
  let h21 := pos h (eq1204 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 8 1 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_9_up r 8 h4)
    (cut8_7_9_up r 1 h5)
    (cut8_9_z_up r 9 7 h6)
    (cut1_8_z_9p r 8 h7 h8 h9 h10)
    (cut1_7_8_up r 1 h11 h12 h13 h14)
    (cut1_9_8_7p r h15 h16 h17)
    (cut7_8_z_9p r 1 h18)
    (cut7_1_z_8p r 1 h19 h20)
    (cut7_9_z_up r 1 7 h21 h22)
    (cut9_8_z_up r 7 9 h23)
    (cut9_1_z_up r 7 8 h24)
    (cut9_7_z_up r 7 1 h25)

theorem seed16185 (r : Model) : Yes (asgn r) (seeds 16185) :=
  moveClause r 16185 (sparseMask 0x1a701f102ac02ae02c007d607d807dc07de084808860888088a088c08ec09790988098a099009ca09cc09d00a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1092 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq1221 r) rfl
  let h16 := pos h (eq1222 r) rfl
  let h17 := pos h (eq1225 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq343 r) rfl
  let h20 := pos h (eq344 r) rfl
  let h21 := pos h (eq1254 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 8 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_7_10_up r 1 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut1_8_z_10p r 8 h7 h8 h9 h10)
    (cut1_7_8_up r 1 h11 h12 h13 h14)
    (cut1_10_8_7p r h15 h16 h17)
    (cut7_8_z_10p r 1 h18)
    (cut7_1_z_8p r 1 h19 h20)
    (cut7_10_z_up r 1 7 h21 h22)
    (cut10_8_z_up r 7 10)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)

theorem seed16186 (r : Model) : Yes (asgn r) (seeds 16186) :=
  moveClause r 16186 (sparseMask 0x1a701f102c002d408860888088a088c0918091a091c092009810988098a098c0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq353 r) rfl
  let h5 := pos h (eq1092 r) rfl
  let h6 := pos h (eq1093 r) rfl
  let h7 := pos h (eq1094 r) rfl
  let h8 := pos h (eq1095 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq363 r) rfl
  fourTest r.q 8 1 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_1_10_up r 8 h4)
    (cut8_9_10_up r 1)
    (cut8_10_z_9p r 10)
    (cut1_8_z_10p r 8 h5 h6 h7 h8)
    (cut1_9_8_up r 1 h9 h10 h11 h12)
    (cut1_10_8_9p r h13 h14 h15)
    (cut9_8_z_10p r 1)
    (cut9_1_z_up r 1 8 h16)
    (cut9_10_z_up r 1 9)
    (cut10_8_z_up r 9 10)
    (cut10_1_z_up r 9 8)
    (cut10_9_z_up r 9 1)

theorem seed16187 (r : Model) : Yes (asgn r) (seeds 16187) :=
  moveClause r 16187 (sparseMask 0x8e00920096009e00a201a301aa01c002f602fc03020305030e031403d003e20868086c0870087c0898089a089c08a008f6090009040908090c091209260928092a092e096e09d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq72 r) rfl
  let h12 := pos h (eq74 r) rfl
  let h13 := pos h (eq76 r) rfl
  let h14 := pos h (eq80 r) rfl
  let h15 := pos h (eq82 r) rfl
  let h16 := pos h (eq1172 r) rfl
  let h17 := pos h (eq1173 r) rfl
  let h18 := pos h (eq1174 r) rfl
  let h19 := pos h (eq1176 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq392 r) rfl
  let h28 := pos h (eq395 r) rfl
  let h29 := pos h (eq1153 r) rfl
  let h30 := pos h (eq1155 r) rfl
  let h31 := pos h (eq1157 r) rfl
  let h32 := pos h (eq1159 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 8 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_0_9_up r 2 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_0_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_9_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_9p r 2 h20 h21 h22 h23)
    (cut0_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut0_9_z_up r 2 0 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 0 9 h34)
    (cut9_2_z_up r 0 8 h35)
    (cut9_0_z_up r 0 2 h36)

theorem seed16188 (r : Model) : Yes (asgn r) (seeds 16188) :=
  moveClause r 16188 (sparseMask 0x8e00920096009e00a201a601a702f602fc03020305030e031403ce0868086c087008760898089a089c089e09740978097c09800984099409960998099c09d009d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq72 r) rfl
  let h12 := pos h (eq74 r) rfl
  let h13 := pos h (eq76 r) rfl
  let h14 := pos h (eq80 r) rfl
  let h15 := pos h (eq82 r) rfl
  let h16 := pos h (eq1227 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1231 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq392 r) rfl
  let h28 := pos h (eq395 r) rfl
  let h29 := pos h (eq1211 r) rfl
  let h30 := pos h (eq1213 r) rfl
  let h31 := pos h (eq1215 r) rfl
  let h32 := pos h (eq1217 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 8 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_0_10_up r 2 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_0_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_10_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_10p r 2 h20 h21 h22 h23)
    (cut0_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut0_10_z_up r 2 0 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 0 10)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)

theorem seed16189 (r : Model) : Yes (asgn r) (seeds 16189) :=
  moveClause r 16189 (sparseMask 0x1a30218021a021c0220022202c202d4030503260328032a032e033003d003e208860888088a088e0898089a089c08a008f60918091a091c091e092009260928092a092e096e0a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq269 r) rfl
  let h12 := pos h (eq270 r) rfl
  let h13 := pos h (eq271 r) rfl
  let h14 := pos h (eq273 r) rfl
  let h15 := pos h (eq274 r) rfl
  let h16 := pos h (eq1172 r) rfl
  let h17 := pos h (eq1173 r) rfl
  let h18 := pos h (eq1174 r) rfl
  let h19 := pos h (eq1176 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq408 r) rfl
  let h28 := pos h (eq409 r) rfl
  let h29 := pos h (eq1165 r) rfl
  let h30 := pos h (eq1166 r) rfl
  let h31 := pos h (eq1167 r) rfl
  let h32 := pos h (eq1168 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 8 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_1_9_up r 2 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_1_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_9_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_9p r 2 h20 h21 h22 h23)
    (cut1_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut1_9_z_up r 2 1 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 1 9 h34)
    (cut9_2_z_up r 1 8 h35)
    (cut9_1_z_up r 1 2 h36)

theorem seed16190 (r : Model) : Yes (asgn r) (seeds 16190) :=
  moveClause r 16190 (sparseMask 0x1a70218021a021c0220022202c0030503260328032a032e033003ce08860888088a088c0898089a089c089e0988098a098c098e0990099409960998099c09d00a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq269 r) rfl
  let h12 := pos h (eq270 r) rfl
  let h13 := pos h (eq271 r) rfl
  let h14 := pos h (eq273 r) rfl
  let h15 := pos h (eq274 r) rfl
  let h16 := pos h (eq1227 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1231 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq408 r) rfl
  let h28 := pos h (eq409 r) rfl
  let h29 := pos h (eq1221 r) rfl
  let h30 := pos h (eq1222 r) rfl
  let h31 := pos h (eq1223 r) rfl
  let h32 := pos h (eq1224 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 8 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_1_10_up r 2 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_1_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_10_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_10p r 2 h20 h21 h22 h23)
    (cut1_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut1_10_z_up r 2 1 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 1 10)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)

theorem seed16191 (r : Model) : Yes (asgn r) (seeds 16191) :=
  moveClause r 16191 (sparseMask 0x1a303050348034a034c0350035203d003e20450045204540458045a04d804ea0898089a089c08a008aa08ac08ae08b208f609260928092a092e093409360938093a093c096e0a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq553 r) rfl
  let h12 := pos h (eq554 r) rfl
  let h13 := pos h (eq555 r) rfl
  let h14 := pos h (eq557 r) rfl
  let h15 := pos h (eq558 r) rfl
  let h16 := pos h (eq1172 r) rfl
  let h17 := pos h (eq1173 r) rfl
  let h18 := pos h (eq1174 r) rfl
  let h19 := pos h (eq1176 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq425 r) rfl
  let h28 := pos h (eq426 r) rfl
  let h29 := pos h (eq1179 r) rfl
  let h30 := pos h (eq1180 r) rfl
  let h31 := pos h (eq1181 r) rfl
  let h32 := pos h (eq1182 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 8 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_3_9_up r 2 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_3_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_9_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_9p r 2 h20 h21 h22 h23)
    (cut3_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut3_9_z_up r 2 3 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 3 9 h34)
    (cut9_2_z_up r 3 8 h35)
    (cut9_3_z_up r 3 2 h36)

theorem seed16192 (r : Model) : Yes (asgn r) (seeds 16192) :=
  moveClause r 16192 (sparseMask 0x1a703050348034a034c0350035203ce0450045204540458045a04d60898089a089c089e08aa08ac08ae08b0099409960998099c09a009a209a409a609a809d00a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq553 r) rfl
  let h12 := pos h (eq554 r) rfl
  let h13 := pos h (eq555 r) rfl
  let h14 := pos h (eq557 r) rfl
  let h15 := pos h (eq558 r) rfl
  let h16 := pos h (eq1227 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1231 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq425 r) rfl
  let h28 := pos h (eq426 r) rfl
  let h29 := pos h (eq1233 r) rfl
  let h30 := pos h (eq1234 r) rfl
  let h31 := pos h (eq1235 r) rfl
  let h32 := pos h (eq1236 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 8 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_3_10_up r 2 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_3_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_10_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_10p r 2 h20 h21 h22 h23)
    (cut3_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut3_10_z_up r 2 3 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed16193 (r : Model) : Yes (asgn r) (seeds 16193) :=
  moveClause r 16193 (sparseMask 0x1a30305036a036c036e0372037403d003e20558055a055c0560056205da05ec0898089a089c08a008bc08be08c008c408f609260928092a092e0942094409460948094a096e0a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq685 r) rfl
  let h12 := pos h (eq686 r) rfl
  let h13 := pos h (eq687 r) rfl
  let h14 := pos h (eq689 r) rfl
  let h15 := pos h (eq690 r) rfl
  let h16 := pos h (eq1172 r) rfl
  let h17 := pos h (eq1173 r) rfl
  let h18 := pos h (eq1174 r) rfl
  let h19 := pos h (eq1176 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1123 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq442 r) rfl
  let h28 := pos h (eq443 r) rfl
  let h29 := pos h (eq1186 r) rfl
  let h30 := pos h (eq1187 r) rfl
  let h31 := pos h (eq1188 r) rfl
  let h32 := pos h (eq1189 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 8 2 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_4_9_up r 2 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_4_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_9_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_9p r 2 h20 h21 h22 h23)
    (cut4_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut4_9_z_up r 2 4 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 4 9 h34)
    (cut9_2_z_up r 4 8 h35)
    (cut9_4_z_up r 4 2 h36)

theorem seed16194 (r : Model) : Yes (asgn r) (seeds 16194) :=
  moveClause r 16194 (sparseMask 0x1a70305036a036c036e0372037403ce0558055a055c0560056205d80898089a089c089e08bc08be08c008c2099409960998099c09ac09ae09b009b209b409d00a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq749 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq685 r) rfl
  let h12 := pos h (eq686 r) rfl
  let h13 := pos h (eq687 r) rfl
  let h14 := pos h (eq689 r) rfl
  let h15 := pos h (eq690 r) rfl
  let h16 := pos h (eq1227 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1231 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq442 r) rfl
  let h28 := pos h (eq443 r) rfl
  let h29 := pos h (eq1239 r) rfl
  let h30 := pos h (eq1240 r) rfl
  let h31 := pos h (eq1241 r) rfl
  let h32 := pos h (eq1242 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 8 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_4_10_up r 2 h5)
    (cut8_10_z_up r 10 4 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_4_8_up r 2 h11 h12 h13 h14 h15)
    (cut2_10_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_10p r 2 h20 h21 h22 h23)
    (cut4_2_z_8p r 2 h24 h25 h26 h27 h28)
    (cut4_10_z_up r 2 4 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 4 10)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

theorem seed16195 (r : Model) : Yes (asgn r) (seeds 16195) :=
  moveClause r 16195 (sparseMask 0x1a3030503860388038c038e03d003e2064c064e0652065406c006d00898089a089c08a008ce08d008d408f608fd0928092a092e0950095209540956096e0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq865 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1176 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1131 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq455 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1195 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq1148 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 8 2 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_5_9_up r 2 h5)
    (cut8_9_z_up r 9 5 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_5_8_up r 2 h11 h12 h13 h14)
    (cut2_9_8_5p r h15 h16 h17)
    (cut5_8_z_9p r 2 h18 h19 h20)
    (cut5_2_z_8p r 2 h21 h22 h23 h24)
    (cut5_9_z_up r 2 5 h25 h26 h27 h28)
    (cut9_8_z_up r 5 9 h29)
    (cut9_2_z_up r 5 8 h30)
    (cut9_5_z_up r 5 2 h31)

theorem seed16196 (r : Model) : Yes (asgn r) (seeds 16196) :=
  moveClause r 16196 (sparseMask 0x1a7030503860388038c038e03ce064c064e0652065406be0898089a089c089e08ce08d008d2097109960998099c09b809ba09bc09be09d00a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq864 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1231 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1130 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq455 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1246 r) rfl
  let h27 := pos h (eq1247 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 8 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_5_10_up r 2 h5)
    (cut8_10_z_up r 10 5 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_5_8_up r 2 h11 h12 h13 h14)
    (cut2_10_8_5p r h15 h16 h17)
    (cut5_8_z_10p r 2 h18 h19 h20)
    (cut5_2_z_8p r 2 h21 h22 h23 h24)
    (cut5_10_z_up r 2 5 h25 h26 h27 h28)
    (cut10_8_z_up r 5 10)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed16197 (r : Model) : Yes (asgn r) (seeds 16197) :=
  moveClause r 16197 (sparseMask 0x1a3030503a003a403a603d003e207260728072c072e0790079e0898089a089c08a008de08e208f609010926092a092e095c095e0960096e0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq969 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1172 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1176 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1138 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq467 r) rfl
  let h22 := pos h (eq468 r) rfl
  let h23 := pos h (eq1199 r) rfl
  let h24 := pos h (eq1200 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 8 2 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_6_9_up r 2 h5)
    (cut8_9_z_up r 9 6 h6)
    (cut2_8_z_9p r 8 h7 h8 h9 h10)
    (cut2_6_8_up r 2 h11 h12 h13 h14)
    (cut2_9_8_6p r h15 h16 h17)
    (cut6_8_z_9p r 2 h18 h19)
    (cut6_2_z_8p r 2 h20 h21 h22)
    (cut6_9_z_up r 2 6 h23 h24 h25)
    (cut9_8_z_up r 6 9 h26)
    (cut9_2_z_up r 6 8 h27)
    (cut9_6_z_up r 6 2 h28)

theorem seed16198 (r : Model) : Yes (asgn r) (seeds 16198) :=
  moveClause r 16198 (sparseMask 0x1a7030503a003a403a603ce07260728072c072e078e0898089a089c089e08de08e0097509940998099c09c209c409c609d00a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq488 r) rfl
  let h5 := pos h (eq968 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1101 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq1227 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1231 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq467 r) rfl
  let h22 := pos h (eq468 r) rfl
  let h23 := pos h (eq1250 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 8 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_2_10_up r 8 h4)
    (cut8_6_10_up r 2 h5)
    (cut8_10_z_up r 10 6 h6)
    (cut2_8_z_10p r 8 h7 h8 h9 h10)
    (cut2_6_8_up r 2 h11 h12 h13 h14)
    (cut2_10_8_6p r h15 h16 h17)
    (cut6_8_z_10p r 2 h18 h19)
    (cut6_2_z_8p r 2 h20 h21 h22)
    (cut6_10_z_up r 2 6 h23 h24 h25)
    (cut10_8_z_up r 6 10)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed16199 (r : Model) : Yes (asgn r) (seeds 16199) :=
  moveClause r 16199 (sparseMask 0x1a3030503d00898089a089c08a0090f09260928092a099409960998099c0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq1101 r) rfl
  let h6 := pos h (eq1102 r) rfl
  let h7 := pos h (eq1103 r) rfl
  let h8 := pos h (eq1105 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  fourTest r.q 8 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_2_9_up r 8 h4)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9p r 8 h5 h6 h7 h8)
    (cut2_10_8_up r 2 h9 h10 h11 h12)
    (cut2_9_8_10p r h13 h14 h15)
    (cut10_8_z_up r 2 9)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed16200 (r : Model) : Yes (asgn r) (seeds 16200) :=
  moveClause r 16200 (sparseMask 0xc800cc00d000d800dc01a301aa01c00404040a04100413041c042204d804ea0868086c0870087c08aa08ac08ae08b208f6090009040908090c0912093409360938093c096e09e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq101 r) rfl
  let h12 := pos h (eq103 r) rfl
  let h13 := pos h (eq105 r) rfl
  let h14 := pos h (eq109 r) rfl
  let h15 := pos h (eq111 r) rfl
  let h16 := pos h (eq1179 r) rfl
  let h17 := pos h (eq1180 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1183 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq527 r) rfl
  let h28 := pos h (eq530 r) rfl
  let h29 := pos h (eq1153 r) rfl
  let h30 := pos h (eq1155 r) rfl
  let h31 := pos h (eq1157 r) rfl
  let h32 := pos h (eq1159 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 8 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_0_9_up r 3 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_0_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_9_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_9p r 3 h20 h21 h22 h23)
    (cut0_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut0_9_z_up r 3 0 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 0 9 h34)
    (cut9_3_z_up r 0 8 h35)
    (cut9_0_z_up r 0 3 h36)

theorem seed16201 (r : Model) : Yes (asgn r) (seeds 16201) :=
  moveClause r 16201 (sparseMask 0xc800cc00d000d800dc01a601a70404040a04100413041c042204d60868086c0870087608aa08ac08ae08b009740978097c0980098409a009a209a409a809d009e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq101 r) rfl
  let h12 := pos h (eq103 r) rfl
  let h13 := pos h (eq105 r) rfl
  let h14 := pos h (eq109 r) rfl
  let h15 := pos h (eq111 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1237 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq527 r) rfl
  let h28 := pos h (eq530 r) rfl
  let h29 := pos h (eq1211 r) rfl
  let h30 := pos h (eq1213 r) rfl
  let h31 := pos h (eq1215 r) rfl
  let h32 := pos h (eq1217 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 8 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_0_10_up r 3 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_0_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_10_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_10p r 3 h20 h21 h22 h23)
    (cut0_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut0_10_z_up r 3 0 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 0 10)
    (cut10_3_z_up r 0 8)
    (cut10_0_z_up r 0 3)

theorem seed16202 (r : Model) : Yes (asgn r) (seeds 16202) :=
  moveClause r 16202 (sparseMask 0x1a3023a023c023e0242024402c202d40413043404360438043c043e04d804ea08860888088a088e08aa08ac08ae08b208f60918091a091c091e0920093409360938093c096e0a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq286 r) rfl
  let h12 := pos h (eq287 r) rfl
  let h13 := pos h (eq288 r) rfl
  let h14 := pos h (eq290 r) rfl
  let h15 := pos h (eq291 r) rfl
  let h16 := pos h (eq1179 r) rfl
  let h17 := pos h (eq1180 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1183 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq543 r) rfl
  let h28 := pos h (eq544 r) rfl
  let h29 := pos h (eq1165 r) rfl
  let h30 := pos h (eq1166 r) rfl
  let h31 := pos h (eq1167 r) rfl
  let h32 := pos h (eq1168 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 8 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_1_9_up r 3 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_1_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_9_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_9p r 3 h20 h21 h22 h23)
    (cut1_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut1_9_z_up r 3 1 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 1 9 h34)
    (cut9_3_z_up r 1 8 h35)
    (cut9_1_z_up r 1 3 h36)

theorem seed16203 (r : Model) : Yes (asgn r) (seeds 16203) :=
  moveClause r 16203 (sparseMask 0x1a7023a023c023e0242024402c00413043404360438043c043e04d608860888088a088c08aa08ac08ae08b00988098a098c098e099009a009a209a409a809d00a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq286 r) rfl
  let h12 := pos h (eq287 r) rfl
  let h13 := pos h (eq288 r) rfl
  let h14 := pos h (eq290 r) rfl
  let h15 := pos h (eq291 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1237 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq543 r) rfl
  let h28 := pos h (eq544 r) rfl
  let h29 := pos h (eq1221 r) rfl
  let h30 := pos h (eq1222 r) rfl
  let h31 := pos h (eq1223 r) rfl
  let h32 := pos h (eq1224 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 8 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_1_10_up r 3 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_1_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_10_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_10p r 3 h20 h21 h22 h23)
    (cut1_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut1_10_z_up r 3 1 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 1 10)
    (cut10_3_z_up r 1 8)
    (cut10_1_z_up r 1 3)

theorem seed16204 (r : Model) : Yes (asgn r) (seeds 16204) :=
  moveClause r 16204 (sparseMask 0x1a30348034a034c0350035203d003e204130450045204540458045a04d804ea0898089a089c08a008aa08ac08ae08b208f609260928092a092c092e093409360938093c096e0aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq421 r) rfl
  let h12 := pos h (eq422 r) rfl
  let h13 := pos h (eq423 r) rfl
  let h14 := pos h (eq425 r) rfl
  let h15 := pos h (eq426 r) rfl
  let h16 := pos h (eq1179 r) rfl
  let h17 := pos h (eq1180 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1183 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq557 r) rfl
  let h28 := pos h (eq558 r) rfl
  let h29 := pos h (eq1172 r) rfl
  let h30 := pos h (eq1173 r) rfl
  let h31 := pos h (eq1174 r) rfl
  let h32 := pos h (eq1175 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 8 3 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_2_9_up r 3 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_2_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_9_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_9p r 3 h20 h21 h22 h23)
    (cut2_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut2_9_z_up r 3 2 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 2 9 h34)
    (cut9_3_z_up r 2 8 h35)
    (cut9_2_z_up r 2 3 h36)

theorem seed16205 (r : Model) : Yes (asgn r) (seeds 16205) :=
  moveClause r 16205 (sparseMask 0x1a70348034a034c0350035203ce04130450045204540458045a04d60898089a089c089e08aa08ac08ae08b0099409960998099a099c09a009a209a409a809d00ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq488 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq421 r) rfl
  let h12 := pos h (eq422 r) rfl
  let h13 := pos h (eq423 r) rfl
  let h14 := pos h (eq425 r) rfl
  let h15 := pos h (eq426 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1237 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1104 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq557 r) rfl
  let h28 := pos h (eq558 r) rfl
  let h29 := pos h (eq1227 r) rfl
  let h30 := pos h (eq1228 r) rfl
  let h31 := pos h (eq1229 r) rfl
  let h32 := pos h (eq1230 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 8 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_2_10_up r 3 h5)
    (cut8_10_z_up r 10 2 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_2_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_10_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_10p r 3 h20 h21 h22 h23)
    (cut2_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut2_10_z_up r 3 2 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 2 10)
    (cut10_3_z_up r 2 8)
    (cut10_2_z_up r 2 3)

theorem seed16206 (r : Model) : Yes (asgn r) (seeds 16206) :=
  moveClause r 16206 (sparseMask 0x1a30413047204740476047a047c04d804ea057405760578057c057e05da05ec08aa08ac08ae08b208bc08be08c008c408f6093409360938093c0942094409460948094a096e0adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq699 r) rfl
  let h12 := pos h (eq700 r) rfl
  let h13 := pos h (eq701 r) rfl
  let h14 := pos h (eq703 r) rfl
  let h15 := pos h (eq704 r) rfl
  let h16 := pos h (eq1179 r) rfl
  let h17 := pos h (eq1180 r) rfl
  let h18 := pos h (eq1181 r) rfl
  let h19 := pos h (eq1183 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1123 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq574 r) rfl
  let h28 := pos h (eq575 r) rfl
  let h29 := pos h (eq1186 r) rfl
  let h30 := pos h (eq1187 r) rfl
  let h31 := pos h (eq1188 r) rfl
  let h32 := pos h (eq1189 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 8 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_4_9_up r 3 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_4_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_9_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_9p r 3 h20 h21 h22 h23)
    (cut4_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut4_9_z_up r 3 4 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 4 9 h34)
    (cut9_3_z_up r 4 8 h35)
    (cut9_4_z_up r 4 3 h36)

theorem seed16207 (r : Model) : Yes (asgn r) (seeds 16207) :=
  moveClause r 16207 (sparseMask 0x1a70413047204740476047a047c04d6057405760578057c057e05d808aa08ac08ae08b008bc08be08c008c209a009a209a409a809ac09ae09b009b209b409d00adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq749 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq699 r) rfl
  let h12 := pos h (eq700 r) rfl
  let h13 := pos h (eq701 r) rfl
  let h14 := pos h (eq703 r) rfl
  let h15 := pos h (eq704 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1237 r) rfl
  let h20 := pos h (eq1119 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq574 r) rfl
  let h28 := pos h (eq575 r) rfl
  let h29 := pos h (eq1239 r) rfl
  let h30 := pos h (eq1240 r) rfl
  let h31 := pos h (eq1241 r) rfl
  let h32 := pos h (eq1242 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 8 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_4_10_up r 3 h5)
    (cut8_10_z_up r 10 4 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_4_8_up r 3 h11 h12 h13 h14 h15)
    (cut3_10_8_up r 4 h16 h17 h18 h19)
    (cut4_8_z_10p r 3 h20 h21 h22 h23)
    (cut4_3_z_8p r 3 h24 h25 h26 h27 h28)
    (cut4_10_z_up r 3 4 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 4 10)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)

theorem seed16208 (r : Model) : Yes (asgn r) (seeds 16208) :=
  moveClause r 16208 (sparseMask 0x1a30413048e04900494049604d804ea06640666066a066c06c006d008aa08ac08ae08b208ce08d008d408f608fd09360938093c0950095209540956096e0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq865 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1183 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1131 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq587 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1195 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq1148 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 8 3 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_5_9_up r 3 h5)
    (cut8_9_z_up r 9 5 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_5_8_up r 3 h11 h12 h13 h14)
    (cut3_9_8_5p r h15 h16 h17)
    (cut5_8_z_9p r 3 h18 h19 h20)
    (cut5_3_z_8p r 3 h21 h22 h23 h24)
    (cut5_9_z_up r 3 5 h25 h26 h27 h28)
    (cut9_8_z_up r 5 9 h29)
    (cut9_3_z_up r 5 8 h30)
    (cut9_5_z_up r 5 3 h31)

theorem seed16209 (r : Model) : Yes (asgn r) (seeds 16209) :=
  moveClause r 16209 (sparseMask 0x1a70413048e04900494049604d606640666066a066c06be08aa08ac08ae08b008ce08d008d2097109a209a409a809b809ba09bc09be09d00aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq864 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1130 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq587 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1246 r) rfl
  let h27 := pos h (eq1247 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 8 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_5_10_up r 3 h5)
    (cut8_10_z_up r 10 5 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_5_8_up r 3 h11 h12 h13 h14)
    (cut3_10_8_5p r h15 h16 h17)
    (cut5_8_z_10p r 3 h18 h19 h20)
    (cut5_3_z_8p r 3 h21 h22 h23 h24)
    (cut5_10_z_up r 3 5 h25 h26 h27 h28)
    (cut10_8_z_up r 5 10)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)

theorem seed16210 (r : Model) : Yes (asgn r) (seeds 16210) :=
  moveClause r 16210 (sparseMask 0x1a7041304a804ac04ae04d6073c073e07420744078e08aa08ac08ae08b008de08e0097509a009a409a809c209c409c609d00af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq968 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq599 r) rfl
  let h22 := pos h (eq600 r) rfl
  let h23 := pos h (eq1250 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 8 3 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_6_10_up r 3 h5)
    (cut8_10_z_up r 10 6 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_6_8_up r 3 h11 h12 h13 h14)
    (cut3_10_8_6p r h15 h16 h17)
    (cut6_8_z_10p r 3 h18 h19)
    (cut6_3_z_8p r 3 h20 h21 h22)
    (cut6_10_z_up r 3 6 h23 h24 h25)
    (cut10_8_z_up r 6 10)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)

theorem seed16211 (r : Model) : Yes (asgn r) (seeds 16211) :=
  moveClause r 16211 (sparseMask 0x1a3041304c204c404d804ea07fe080008040806084a085608aa08ac08ae08b208ee08f6090509340936093c09660968096e0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq1062 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1180 r) rfl
  let h17 := pos h (eq1183 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq610 r) rfl
  let h20 := pos h (eq611 r) rfl
  let h21 := pos h (eq1204 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 8 3 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_7_9_up r 3 h5)
    (cut8_9_z_up r 9 7 h6)
    (cut3_8_z_9p r 8 h7 h8 h9 h10)
    (cut3_7_8_up r 3 h11 h12 h13 h14)
    (cut3_9_8_7p r h15 h16 h17)
    (cut7_8_z_9p r 3 h18)
    (cut7_3_z_8p r 3 h19 h20)
    (cut7_9_z_up r 3 7 h21 h22)
    (cut9_8_z_up r 7 9 h23)
    (cut9_3_z_up r 7 8 h24)
    (cut9_7_z_up r 7 3 h25)

theorem seed16212 (r : Model) : Yes (asgn r) (seeds 16212) :=
  moveClause r 16212 (sparseMask 0x1a7041304c204c404d607fe080008040806084808aa08ac08ae08b008ec097909a009a209a809ca09cc09d00b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1110 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1234 r) rfl
  let h17 := pos h (eq1237 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq610 r) rfl
  let h20 := pos h (eq611 r) rfl
  let h21 := pos h (eq1254 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 8 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_7_10_up r 3 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut3_8_z_10p r 8 h7 h8 h9 h10)
    (cut3_7_8_up r 3 h11 h12 h13 h14)
    (cut3_10_8_7p r h15 h16 h17)
    (cut7_8_z_10p r 3 h18)
    (cut7_3_z_8p r 3 h19 h20)
    (cut7_10_z_up r 3 7 h21 h22)
    (cut10_8_z_up r 7 10)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)

theorem seed16213 (r : Model) : Yes (asgn r) (seeds 16213) :=
  moveClause r 16213 (sparseMask 0x1a7041304d604ea08aa08ac08ae08b0093409360938093c098109a009a209a40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq620 r) rfl
  let h5 := pos h (eq1110 r) rfl
  let h6 := pos h (eq1111 r) rfl
  let h7 := pos h (eq1112 r) rfl
  let h8 := pos h (eq1113 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq630 r) rfl
  fourTest r.q 8 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_3_10_up r 8 h4)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut3_8_z_10p r 8 h5 h6 h7 h8)
    (cut3_9_8_up r 3 h9 h10 h11 h12)
    (cut3_10_8_9p r h13 h14 h15)
    (cut9_8_z_10p r 3)
    (cut9_3_z_up r 3 8 h16)
    (cut9_10_z_up r 3 9)
    (cut10_8_z_up r 9 10)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)

theorem seed16214 (r : Model) : Yes (asgn r) (seeds 16214) :=
  moveClause r 16214 (sparseMask 0x1a3041304d808aa08ac08ae08b2090f09340936093809a009a209a409a80b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq1110 r) rfl
  let h6 := pos h (eq1111 r) rfl
  let h7 := pos h (eq1112 r) rfl
  let h8 := pos h (eq1114 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  fourTest r.q 8 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_3_9_up r 8 h4)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut3_8_z_9p r 8 h5 h6 h7 h8)
    (cut3_10_8_up r 3 h9 h10 h11 h12)
    (cut3_9_8_10p r h13 h14 h15)
    (cut10_8_z_up r 3 9)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed16215 (r : Model) : Yes (asgn r) (seeds 16215) :=
  moveClause r 16215 (sparseMask 0x1020106010a0112011601a301aa01c0050c05120518051b0524052a05da05ec0868086c0870087c08bc08be08c008c408f6090009040908090c0912094209440946094a096e09fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq130 r) rfl
  let h12 := pos h (eq132 r) rfl
  let h13 := pos h (eq134 r) rfl
  let h14 := pos h (eq138 r) rfl
  let h15 := pos h (eq140 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1190 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq659 r) rfl
  let h28 := pos h (eq662 r) rfl
  let h29 := pos h (eq1153 r) rfl
  let h30 := pos h (eq1155 r) rfl
  let h31 := pos h (eq1157 r) rfl
  let h32 := pos h (eq1159 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 8 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_0_9_up r 4 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_0_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_9_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_9p r 4 h20 h21 h22 h23)
    (cut0_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut0_9_z_up r 4 0 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 0 9 h34)
    (cut9_4_z_up r 0 8 h35)
    (cut9_0_z_up r 0 4 h36)

theorem seed16216 (r : Model) : Yes (asgn r) (seeds 16216) :=
  moveClause r 16216 (sparseMask 0x1020106010a0112011601a601a7050c05120518051b0524052a05d80868086c0870087608bc08be08c008c209740978097c0980098409ac09ae09b009b409d009fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq130 r) rfl
  let h12 := pos h (eq132 r) rfl
  let h13 := pos h (eq134 r) rfl
  let h14 := pos h (eq138 r) rfl
  let h15 := pos h (eq140 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1243 r) rfl
  let h20 := pos h (eq1077 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq659 r) rfl
  let h28 := pos h (eq662 r) rfl
  let h29 := pos h (eq1211 r) rfl
  let h30 := pos h (eq1213 r) rfl
  let h31 := pos h (eq1215 r) rfl
  let h32 := pos h (eq1217 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 8 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_0_10_up r 4 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_0_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_10_8_up r 0 h16 h17 h18 h19)
    (cut0_8_z_10p r 4 h20 h21 h22 h23)
    (cut0_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut0_10_z_up r 4 0 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 0 10)
    (cut10_4_z_up r 0 8)
    (cut10_0_z_up r 0 4)

theorem seed16217 (r : Model) : Yes (asgn r) (seeds 16217) :=
  moveClause r 16217 (sparseMask 0x1a3025c025e02600264026602c202d4051b053c053e05400544054605da05ec08860888088a088e08bc08be08c008c408f60918091a091c091e0920094209440946094a096e0a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq303 r) rfl
  let h12 := pos h (eq304 r) rfl
  let h13 := pos h (eq305 r) rfl
  let h14 := pos h (eq307 r) rfl
  let h15 := pos h (eq308 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1190 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq675 r) rfl
  let h28 := pos h (eq676 r) rfl
  let h29 := pos h (eq1165 r) rfl
  let h30 := pos h (eq1166 r) rfl
  let h31 := pos h (eq1167 r) rfl
  let h32 := pos h (eq1168 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 8 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_1_9_up r 4 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_1_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_9_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_9p r 4 h20 h21 h22 h23)
    (cut1_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut1_9_z_up r 4 1 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 1 9 h34)
    (cut9_4_z_up r 1 8 h35)
    (cut9_1_z_up r 1 4 h36)

theorem seed16218 (r : Model) : Yes (asgn r) (seeds 16218) :=
  moveClause r 16218 (sparseMask 0x1a7025c025e02600264026602c0051b053c053e05400544054605d808860888088a088c08bc08be08c008c20988098a098c098e099009ac09ae09b009b409d00a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq303 r) rfl
  let h12 := pos h (eq304 r) rfl
  let h13 := pos h (eq305 r) rfl
  let h14 := pos h (eq307 r) rfl
  let h15 := pos h (eq308 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1243 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq675 r) rfl
  let h28 := pos h (eq676 r) rfl
  let h29 := pos h (eq1221 r) rfl
  let h30 := pos h (eq1222 r) rfl
  let h31 := pos h (eq1223 r) rfl
  let h32 := pos h (eq1224 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 8 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_1_10_up r 4 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_1_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_10_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_10p r 4 h20 h21 h22 h23)
    (cut1_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut1_10_z_up r 4 1 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut10_1_z_up r 1 4)

theorem seed16219 (r : Model) : Yes (asgn r) (seeds 16219) :=
  moveClause r 16219 (sparseMask 0x1a3036a036c036e0372037403d003e2051b0558055a055c0560056205da05ec0898089a089c08a008bc08be08c008c408f609260928092a092c092e094209440946094a096e0aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq438 r) rfl
  let h12 := pos h (eq439 r) rfl
  let h13 := pos h (eq440 r) rfl
  let h14 := pos h (eq442 r) rfl
  let h15 := pos h (eq443 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1190 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1105 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq689 r) rfl
  let h28 := pos h (eq690 r) rfl
  let h29 := pos h (eq1172 r) rfl
  let h30 := pos h (eq1173 r) rfl
  let h31 := pos h (eq1174 r) rfl
  let h32 := pos h (eq1175 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 8 4 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_2_9_up r 4 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_2_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_9_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_9p r 4 h20 h21 h22 h23)
    (cut2_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut2_9_z_up r 4 2 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 2 9 h34)
    (cut9_4_z_up r 2 8 h35)
    (cut9_2_z_up r 2 4 h36)

theorem seed16220 (r : Model) : Yes (asgn r) (seeds 16220) :=
  moveClause r 16220 (sparseMask 0x1a7036a036c036e0372037403ce051b0558055a055c0560056205d80898089a089c089e08bc08be08c008c2099409960998099a099c09ac09ae09b009b409d00ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq488 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq438 r) rfl
  let h12 := pos h (eq439 r) rfl
  let h13 := pos h (eq440 r) rfl
  let h14 := pos h (eq442 r) rfl
  let h15 := pos h (eq443 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1243 r) rfl
  let h20 := pos h (eq1101 r) rfl
  let h21 := pos h (eq1102 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1104 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq689 r) rfl
  let h28 := pos h (eq690 r) rfl
  let h29 := pos h (eq1227 r) rfl
  let h30 := pos h (eq1228 r) rfl
  let h31 := pos h (eq1229 r) rfl
  let h32 := pos h (eq1230 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 8 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_2_10_up r 4 h5)
    (cut8_10_z_up r 10 2 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_2_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_10_8_up r 2 h16 h17 h18 h19)
    (cut2_8_z_10p r 4 h20 h21 h22 h23)
    (cut2_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut2_10_z_up r 4 2 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 2 10)
    (cut10_4_z_up r 2 8)
    (cut10_2_z_up r 2 4)

theorem seed16221 (r : Model) : Yes (asgn r) (seeds 16221) :=
  moveClause r 16221 (sparseMask 0x1a3047204740476047a047c04d804ea051b057405760578057c057e05da05ec08aa08ac08ae08b208bc08be08c008c408f6093409360938093a093c094209440946094a096e0b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq570 r) rfl
  let h12 := pos h (eq571 r) rfl
  let h13 := pos h (eq572 r) rfl
  let h14 := pos h (eq574 r) rfl
  let h15 := pos h (eq575 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1188 r) rfl
  let h19 := pos h (eq1190 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1114 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq703 r) rfl
  let h28 := pos h (eq704 r) rfl
  let h29 := pos h (eq1179 r) rfl
  let h30 := pos h (eq1180 r) rfl
  let h31 := pos h (eq1181 r) rfl
  let h32 := pos h (eq1182 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 8 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_3_9_up r 4 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_3_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_9_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_9p r 4 h20 h21 h22 h23)
    (cut3_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut3_9_z_up r 4 3 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 3 9 h34)
    (cut9_4_z_up r 3 8 h35)
    (cut9_3_z_up r 3 4 h36)

theorem seed16222 (r : Model) : Yes (asgn r) (seeds 16222) :=
  moveClause r 16222 (sparseMask 0x1a7047204740476047a047c04d6051b057405760578057c057e05d808aa08ac08ae08b008bc08be08c008c209a009a209a409a609a809ac09ae09b009b409d00b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq570 r) rfl
  let h12 := pos h (eq571 r) rfl
  let h13 := pos h (eq572 r) rfl
  let h14 := pos h (eq574 r) rfl
  let h15 := pos h (eq575 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1243 r) rfl
  let h20 := pos h (eq1110 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq703 r) rfl
  let h28 := pos h (eq704 r) rfl
  let h29 := pos h (eq1233 r) rfl
  let h30 := pos h (eq1234 r) rfl
  let h31 := pos h (eq1235 r) rfl
  let h32 := pos h (eq1236 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 8 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_3_10_up r 4 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_3_8_up r 4 h11 h12 h13 h14 h15)
    (cut4_10_8_up r 3 h16 h17 h18 h19)
    (cut3_8_z_10p r 4 h20 h21 h22 h23)
    (cut3_4_z_8p r 4 h24 h25 h26 h27 h28)
    (cut3_10_z_up r 4 3 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 3 10)
    (cut10_4_z_up r 3 8)
    (cut10_3_z_up r 3 4)

theorem seed16223 (r : Model) : Yes (asgn r) (seeds 16223) :=
  moveClause r 16223 (sparseMask 0x1a3051b059005920596059805da05ec067c067e0682068406c006d008bc08be08c008c408ce08d008d408f608fd09440946094a0950095209540956096e0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq865 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1190 r) rfl
  let h18 := pos h (eq1128 r) rfl
  let h19 := pos h (eq1129 r) rfl
  let h20 := pos h (eq1131 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq716 r) rfl
  let h24 := pos h (eq717 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1195 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq1148 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 8 4 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_5_9_up r 4 h5)
    (cut8_9_z_up r 9 5 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_5_8_up r 4 h11 h12 h13 h14)
    (cut4_9_8_5p r h15 h16 h17)
    (cut5_8_z_9p r 4 h18 h19 h20)
    (cut5_4_z_8p r 4 h21 h22 h23 h24)
    (cut5_9_z_up r 4 5 h25 h26 h27 h28)
    (cut9_8_z_up r 5 9 h29)
    (cut9_4_z_up r 5 8 h30)
    (cut9_5_z_up r 5 4 h31)

theorem seed16224 (r : Model) : Yes (asgn r) (seeds 16224) :=
  moveClause r 16224 (sparseMask 0x1a3051b05aa05ae05b005da05ec075207540758075a0790079e08bc08be08c008c408de08e208f6090109420946094a095c095e0960096e0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq969 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1186 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1190 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1138 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq728 r) rfl
  let h22 := pos h (eq729 r) rfl
  let h23 := pos h (eq1199 r) rfl
  let h24 := pos h (eq1200 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 8 4 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_6_9_up r 4 h5)
    (cut8_9_z_up r 9 6 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_6_8_up r 4 h11 h12 h13 h14)
    (cut4_9_8_6p r h15 h16 h17)
    (cut6_8_z_9p r 4 h18 h19)
    (cut6_4_z_8p r 4 h20 h21 h22)
    (cut6_9_z_up r 4 6 h23 h24 h25)
    (cut9_8_z_up r 6 9 h26)
    (cut9_4_z_up r 6 8 h27)
    (cut9_6_z_up r 6 4 h28)

theorem seed16225 (r : Model) : Yes (asgn r) (seeds 16225) :=
  moveClause r 16225 (sparseMask 0x1a7051b05aa05ae05b005d8075207540758075a078e08bc08be08c008c208de08e0097509ac09b009b409c209c409c609d00b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq968 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq1239 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1243 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq728 r) rfl
  let h22 := pos h (eq729 r) rfl
  let h23 := pos h (eq1250 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 8 4 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_6_10_up r 4 h5)
    (cut8_10_z_up r 10 6 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_6_8_up r 4 h11 h12 h13 h14)
    (cut4_10_8_6p r h15 h16 h17)
    (cut6_8_z_10p r 4 h18 h19)
    (cut6_4_z_8p r 4 h20 h21 h22)
    (cut6_10_z_up r 4 6 h23 h24 h25)
    (cut10_8_z_up r 6 10)
    (cut10_4_z_up r 6 8)
    (cut10_6_z_up r 6 4)

theorem seed16226 (r : Model) : Yes (asgn r) (seeds 16226) :=
  moveClause r 16226 (sparseMask 0x1a3051b05c405c605da05ec081208140818081a084a085608bc08be08c008c408ee08f6090509420944094a09660968096e0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq1062 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq1186 r) rfl
  let h16 := pos h (eq1187 r) rfl
  let h17 := pos h (eq1190 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq739 r) rfl
  let h20 := pos h (eq740 r) rfl
  let h21 := pos h (eq1204 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 8 4 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_7_9_up r 4 h5)
    (cut8_9_z_up r 9 7 h6)
    (cut4_8_z_9p r 8 h7 h8 h9 h10)
    (cut4_7_8_up r 4 h11 h12 h13 h14)
    (cut4_9_8_7p r h15 h16 h17)
    (cut7_8_z_9p r 4 h18)
    (cut7_4_z_8p r 4 h19 h20)
    (cut7_9_z_up r 4 7 h21 h22)
    (cut9_8_z_up r 7 9 h23)
    (cut9_4_z_up r 7 8 h24)
    (cut9_7_z_up r 7 4 h25)

theorem seed16227 (r : Model) : Yes (asgn r) (seeds 16227) :=
  moveClause r 16227 (sparseMask 0x1a7051b05c405c605d8081208140818081a084808bc08be08c008c208ec097909ac09ae09b409ca09cc09d00b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1119 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq1239 r) rfl
  let h16 := pos h (eq1240 r) rfl
  let h17 := pos h (eq1243 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq739 r) rfl
  let h20 := pos h (eq740 r) rfl
  let h21 := pos h (eq1254 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 8 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_7_10_up r 4 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut4_8_z_10p r 8 h7 h8 h9 h10)
    (cut4_7_8_up r 4 h11 h12 h13 h14)
    (cut4_10_8_7p r h15 h16 h17)
    (cut7_8_z_10p r 4 h18)
    (cut7_4_z_8p r 4 h19 h20)
    (cut7_10_z_up r 4 7 h21 h22)
    (cut10_8_z_up r 7 10)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed16228 (r : Model) : Yes (asgn r) (seeds 16228) :=
  moveClause r 16228 (sparseMask 0x1a7051b05d805ec08bc08be08c008c2094209440946094a098109ac09ae09b00b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq749 r) rfl
  let h5 := pos h (eq1119 r) rfl
  let h6 := pos h (eq1120 r) rfl
  let h7 := pos h (eq1121 r) rfl
  let h8 := pos h (eq1122 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq759 r) rfl
  fourTest r.q 8 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_4_10_up r 8 h4)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)
    (cut4_8_z_10p r 8 h5 h6 h7 h8)
    (cut4_9_8_up r 4 h9 h10 h11 h12)
    (cut4_10_8_9p r h13 h14 h15)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h16)
    (cut9_10_z_up r 4 9)
    (cut10_8_z_up r 9 10)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed16229 (r : Model) : Yes (asgn r) (seeds 16229) :=
  moveClause r 16229 (sparseMask 0x1a3051b05da08bc08be08c008c4090f09420944094609ac09ae09b009b40b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq750 r) rfl
  let h5 := pos h (eq1119 r) rfl
  let h6 := pos h (eq1120 r) rfl
  let h7 := pos h (eq1121 r) rfl
  let h8 := pos h (eq1123 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  fourTest r.q 8 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_4_9_up r 8 h4)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut4_8_z_9p r 8 h5 h6 h7 h8)
    (cut4_10_8_up r 4 h9 h10 h11 h12)
    (cut4_9_8_10p r h13 h14 h15)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed16230 (r : Model) : Yes (asgn r) (seeds 16230) :=
  moveClause r 16230 (sparseMask 0x33013401380140014401a301aa01c0060c06120615061e062406c006d0086c0870087c08ce08d008d408f609040908090c0912095009520956096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq155 r) rfl
  let h11 := pos h (eq157 r) rfl
  let h12 := pos h (eq161 r) rfl
  let h13 := pos h (eq163 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1194 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1079 r) rfl
  let h18 := pos h (eq1081 r) rfl
  let h19 := pos h (eq1087 r) rfl
  let h20 := pos h (eq775 r) rfl
  let h21 := pos h (eq778 r) rfl
  let h22 := pos h (eq784 r) rfl
  let h23 := pos h (eq787 r) rfl
  let h24 := pos h (eq1155 r) rfl
  let h25 := pos h (eq1157 r) rfl
  let h26 := pos h (eq1159 r) rfl
  let h27 := pos h (eq1162 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq225 r) rfl
  fourTest r.q 8 5 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_0_9_up r 5 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_0_8_up r 5 h10 h11 h12 h13)
    (cut5_9_8_up r 0 h14 h15 h16)
    (cut0_8_5_9p r h17 h18 h19)
    (cut0_5_z_8p r 5 h20 h21 h22 h23)
    (cut0_9_5_up r 0 h24 h25 h26 h27)
    (cut9_8_z_up r 0 9 h28)
    (cut9_5_z_up r 0 8 h29)
    (cut9_0_z_up r 0 5 h30)

theorem seed16231 (r : Model) : Yes (asgn r) (seeds 16231) :=
  moveClause r 16231 (sparseMask 0x1a301df0278027a027e028002c202d4061506340636063a063c06c006d00888088a088e08ce08d008d408f6091a091c091e0920095009520956096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq317 r) rfl
  let h11 := pos h (eq318 r) rfl
  let h12 := pos h (eq320 r) rfl
  let h13 := pos h (eq321 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1194 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1093 r) rfl
  let h18 := pos h (eq1094 r) rfl
  let h19 := pos h (eq1096 r) rfl
  let h20 := pos h (eq795 r) rfl
  let h21 := pos h (eq796 r) rfl
  let h22 := pos h (eq798 r) rfl
  let h23 := pos h (eq799 r) rfl
  let h24 := pos h (eq1166 r) rfl
  let h25 := pos h (eq1167 r) rfl
  let h26 := pos h (eq1168 r) rfl
  let h27 := pos h (eq1169 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 8 5 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_1_9_up r 5 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_1_8_up r 5 h10 h11 h12 h13)
    (cut5_9_8_up r 1 h14 h15 h16)
    (cut1_8_5_9p r h17 h18 h19)
    (cut1_5_z_8p r 5 h20 h21 h22 h23)
    (cut1_9_5_up r 1 h24 h25 h26 h27)
    (cut9_8_z_up r 1 9 h28)
    (cut9_5_z_up r 1 8 h29)
    (cut9_1_z_up r 1 5 h30)

theorem seed16232 (r : Model) : Yes (asgn r) (seeds 16232) :=
  moveClause r 16232 (sparseMask 0x1a701df0278027a027e028002c0061506340636063a063c06be0888088a088c08ce08d008d2098a098c098e099009b809ba09be09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq864 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq317 r) rfl
  let h11 := pos h (eq318 r) rfl
  let h12 := pos h (eq320 r) rfl
  let h13 := pos h (eq321 r) rfl
  let h14 := pos h (eq1245 r) rfl
  let h15 := pos h (eq1246 r) rfl
  let h16 := pos h (eq1248 r) rfl
  let h17 := pos h (eq1093 r) rfl
  let h18 := pos h (eq1094 r) rfl
  let h19 := pos h (eq1095 r) rfl
  let h20 := pos h (eq795 r) rfl
  let h21 := pos h (eq796 r) rfl
  let h22 := pos h (eq798 r) rfl
  let h23 := pos h (eq799 r) rfl
  let h24 := pos h (eq1222 r) rfl
  let h25 := pos h (eq1223 r) rfl
  let h26 := pos h (eq1224 r) rfl
  let h27 := pos h (eq1225 r) rfl
  fourTest r.q 8 5 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_10_up r 8 h4)
    (cut8_1_10_up r 5 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut5_8_z_10p r 8 h7 h8 h9)
    (cut5_1_8_up r 5 h10 h11 h12 h13)
    (cut5_10_8_up r 1 h14 h15 h16)
    (cut1_8_5_10p r h17 h18 h19)
    (cut1_5_z_8p r 5 h20 h21 h22 h23)
    (cut1_10_5_up r 1 h24 h25 h26 h27)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_1_z_up r 1 5)

theorem seed16233 (r : Model) : Yes (asgn r) (seeds 16233) :=
  moveClause r 16233 (sparseMask 0x1a302f303860388038c038e03d003e20615064c064e0652065406c006d0089a089c08a008ce08d008d408f60928092a092c092e095009520956096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq452 r) rfl
  let h11 := pos h (eq453 r) rfl
  let h12 := pos h (eq455 r) rfl
  let h13 := pos h (eq456 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1194 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1102 r) rfl
  let h18 := pos h (eq1103 r) rfl
  let h19 := pos h (eq1105 r) rfl
  let h20 := pos h (eq807 r) rfl
  let h21 := pos h (eq808 r) rfl
  let h22 := pos h (eq810 r) rfl
  let h23 := pos h (eq811 r) rfl
  let h24 := pos h (eq1173 r) rfl
  let h25 := pos h (eq1174 r) rfl
  let h26 := pos h (eq1175 r) rfl
  let h27 := pos h (eq1176 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq498 r) rfl
  fourTest r.q 8 5 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_2_9_up r 5 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_2_8_up r 5 h10 h11 h12 h13)
    (cut5_9_8_up r 2 h14 h15 h16)
    (cut2_8_5_9p r h17 h18 h19)
    (cut2_5_z_8p r 5 h20 h21 h22 h23)
    (cut2_9_5_up r 2 h24 h25 h26 h27)
    (cut9_8_z_up r 2 9 h28)
    (cut9_5_z_up r 2 8 h29)
    (cut9_2_z_up r 2 5 h30)

theorem seed16234 (r : Model) : Yes (asgn r) (seeds 16234) :=
  moveClause r 16234 (sparseMask 0x1a702f303860388038c038e03ce0615064c064e0652065406be089a089c089e08ce08d008d209960998099a099c09b809ba09be09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq864 r) rfl
  let h5 := pos h (eq488 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq452 r) rfl
  let h11 := pos h (eq453 r) rfl
  let h12 := pos h (eq455 r) rfl
  let h13 := pos h (eq456 r) rfl
  let h14 := pos h (eq1245 r) rfl
  let h15 := pos h (eq1246 r) rfl
  let h16 := pos h (eq1248 r) rfl
  let h17 := pos h (eq1102 r) rfl
  let h18 := pos h (eq1103 r) rfl
  let h19 := pos h (eq1104 r) rfl
  let h20 := pos h (eq807 r) rfl
  let h21 := pos h (eq808 r) rfl
  let h22 := pos h (eq810 r) rfl
  let h23 := pos h (eq811 r) rfl
  let h24 := pos h (eq1228 r) rfl
  let h25 := pos h (eq1229 r) rfl
  let h26 := pos h (eq1230 r) rfl
  let h27 := pos h (eq1231 r) rfl
  fourTest r.q 8 5 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_10_up r 8 h4)
    (cut8_2_10_up r 5 h5)
    (cut8_10_z_up r 10 2 h6)
    (cut5_8_z_10p r 8 h7 h8 h9)
    (cut5_2_8_up r 5 h10 h11 h12 h13)
    (cut5_10_8_up r 2 h14 h15 h16)
    (cut2_8_5_10p r h17 h18 h19)
    (cut2_5_z_8p r 5 h20 h21 h22 h23)
    (cut2_10_5_up r 2 h24 h25 h26 h27)
    (cut10_8_z_up r 2 10)
    (cut10_5_z_up r 2 8)
    (cut10_2_z_up r 2 5)

theorem seed16235 (r : Model) : Yes (asgn r) (seeds 16235) :=
  moveClause r 16235 (sparseMask 0x1a30401048e04900494049604d804ea061506640666066a066c06c006d008ac08ae08b208ce08d008d408f609360938093a093c095009520956096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq584 r) rfl
  let h11 := pos h (eq585 r) rfl
  let h12 := pos h (eq587 r) rfl
  let h13 := pos h (eq588 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1194 r) rfl
  let h16 := pos h (eq1196 r) rfl
  let h17 := pos h (eq1111 r) rfl
  let h18 := pos h (eq1112 r) rfl
  let h19 := pos h (eq1114 r) rfl
  let h20 := pos h (eq819 r) rfl
  let h21 := pos h (eq820 r) rfl
  let h22 := pos h (eq822 r) rfl
  let h23 := pos h (eq823 r) rfl
  let h24 := pos h (eq1180 r) rfl
  let h25 := pos h (eq1181 r) rfl
  let h26 := pos h (eq1182 r) rfl
  let h27 := pos h (eq1183 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq630 r) rfl
  fourTest r.q 8 5 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_3_9_up r 5 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_3_8_up r 5 h10 h11 h12 h13)
    (cut5_9_8_up r 3 h14 h15 h16)
    (cut3_8_5_9p r h17 h18 h19)
    (cut3_5_z_8p r 5 h20 h21 h22 h23)
    (cut3_9_5_up r 3 h24 h25 h26 h27)
    (cut9_8_z_up r 3 9 h28)
    (cut9_5_z_up r 3 8 h29)
    (cut9_3_z_up r 3 5 h30)

theorem seed16236 (r : Model) : Yes (asgn r) (seeds 16236) :=
  moveClause r 16236 (sparseMask 0x1a3061506ac06ae06c006d007b10826082a082c084a085608ce08d008d408ee08f609050950095609660968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq1062 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq1193 r) rfl
  let h14 := pos h (eq1196 r) rfl
  let h15 := pos h (eq1144 r) rfl
  let h16 := pos h (eq855 r) rfl
  let h17 := pos h (eq856 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  fourTest r.q 8 5 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_7_9_up r 5 h5)
    (cut8_9_z_up r 9 7 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_7_8_up r 5 h10 h11 h12)
    (cut5_9_8_7p r h13 h14)
    (cut7_8_z_9p r 5 h15)
    (cut7_5_z_8p r 5 h16 h17)
    (cut7_9_z_up r 5 7 h18 h19)
    (cut9_8_z_up r 7 9 h20)
    (cut9_5_z_up r 7 8 h21)
    (cut9_7_z_up r 7 5 h22)

theorem seed16237 (r : Model) : Yes (asgn r) (seeds 16237) :=
  moveClause r 16237 (sparseMask 0x1a7061506ac06ae06be07b10826082a082c084808ce08d008d208ec097909b809be09ca09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq864 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq1245 r) rfl
  let h14 := pos h (eq1248 r) rfl
  let h15 := pos h (eq1143 r) rfl
  let h16 := pos h (eq855 r) rfl
  let h17 := pos h (eq856 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 8 5 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_5_10_up r 8 h4)
    (cut8_7_10_up r 5 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut5_8_z_10p r 8 h7 h8 h9)
    (cut5_7_8_up r 5 h10 h11 h12)
    (cut5_10_8_7p r h13 h14)
    (cut7_8_z_10p r 5 h15)
    (cut7_5_z_8p r 5 h16 h17)
    (cut7_10_z_up r 5 7 h18 h19)
    (cut10_8_z_up r 7 10)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)

theorem seed16238 (r : Model) : Yes (asgn r) (seeds 16238) :=
  moveClause r 16238 (sparseMask 0x1a3061506c008ce08d008d4090f09500952097109b809ba09be) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq1128 r) rfl
  let h6 := pos h (eq1129 r) rfl
  let h7 := pos h (eq1131 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  fourTest r.q 8 5 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_5_9_up r 8 h4)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)
    (cut5_8_z_9p r 8 h5 h6 h7)
    (cut5_10_8_up r 5 h8 h9 h10)
    (cut5_9_8_10p r h11 h12)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)

theorem seed16239 (r : Model) : Yes (asgn r) (seeds 16239) :=
  moveClause r 16239 (sparseMask 0x3d01600168016c01a301aa01c006ea06f006f306fc07020790079e08680870087c08de08e208f609000908090c0912095c0960096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq969 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq177 r) rfl
  let h10 := pos h (eq181 r) rfl
  let h11 := pos h (eq183 r) rfl
  let h12 := pos h (eq1199 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1081 r) rfl
  let h16 := pos h (eq1087 r) rfl
  let h17 := pos h (eq886 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq895 r) rfl
  let h20 := pos h (eq898 r) rfl
  let h21 := pos h (eq1153 r) rfl
  let h22 := pos h (eq1157 r) rfl
  let h23 := pos h (eq1159 r) rfl
  let h24 := pos h (eq1162 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq225 r) rfl
  fourTest r.q 8 6 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_9_up r 8 h4)
    (cut8_0_9_up r 6 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut6_8_z_9p r 8 h7 h8)
    (cut6_0_8_up r 6 h9 h10 h11)
    (cut6_9_8_up r 0 h12 h13)
    (cut0_8_6_9p r h14 h15 h16)
    (cut0_6_z_8p r 6 h17 h18 h19 h20)
    (cut0_9_6_up r 0 h21 h22 h23 h24)
    (cut9_8_z_up r 0 9 h25)
    (cut9_6_z_up r 0 8 h26)
    (cut9_0_z_up r 0 6 h27)

theorem seed16240 (r : Model) : Yes (asgn r) (seeds 16240) :=
  moveClause r 16240 (sparseMask 0x3d01600168016c01a601a706ea06f006f306fc0702078e08680870087608de08e00974097c0980098409c209c609d00ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq968 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq177 r) rfl
  let h10 := pos h (eq181 r) rfl
  let h11 := pos h (eq183 r) rfl
  let h12 := pos h (eq1250 r) rfl
  let h13 := pos h (eq1252 r) rfl
  let h14 := pos h (eq1077 r) rfl
  let h15 := pos h (eq1081 r) rfl
  let h16 := pos h (eq1084 r) rfl
  let h17 := pos h (eq886 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq895 r) rfl
  let h20 := pos h (eq898 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1215 r) rfl
  let h23 := pos h (eq1217 r) rfl
  let h24 := pos h (eq1219 r) rfl
  fourTest r.q 8 6 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_10_up r 8 h4)
    (cut8_0_10_up r 6 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut6_0_8_up r 6 h9 h10 h11)
    (cut6_10_8_up r 0 h12 h13)
    (cut0_8_6_10p r h14 h15 h16)
    (cut0_6_z_8p r 6 h17 h18 h19 h20)
    (cut0_10_6_up r 0 h21 h22 h23 h24)
    (cut10_8_z_up r 0 10)
    (cut10_6_z_up r 0 8)
    (cut10_0_z_up r 0 6)

theorem seed16241 (r : Model) : Yes (asgn r) (seeds 16241) :=
  moveClause r 16241 (sparseMask 0x1a301e502920296029802c202d406f307100712071607180790079e0886088a088e08de08e208f60918091c091e0920095c0960096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq969 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq330 r) rfl
  let h10 := pos h (eq332 r) rfl
  let h11 := pos h (eq333 r) rfl
  let h12 := pos h (eq1199 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq905 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq908 r) rfl
  let h20 := pos h (eq909 r) rfl
  let h21 := pos h (eq1165 r) rfl
  let h22 := pos h (eq1167 r) rfl
  let h23 := pos h (eq1168 r) rfl
  let h24 := pos h (eq1169 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq363 r) rfl
  fourTest r.q 8 6 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_9_up r 8 h4)
    (cut8_1_9_up r 6 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut6_8_z_9p r 8 h7 h8)
    (cut6_1_8_up r 6 h9 h10 h11)
    (cut6_9_8_up r 1 h12 h13)
    (cut1_8_6_9p r h14 h15 h16)
    (cut1_6_z_8p r 6 h17 h18 h19 h20)
    (cut1_9_6_up r 1 h21 h22 h23 h24)
    (cut9_8_z_up r 1 9 h25)
    (cut9_6_z_up r 1 8 h26)
    (cut9_1_z_up r 1 6 h27)

theorem seed16242 (r : Model) : Yes (asgn r) (seeds 16242) :=
  moveClause r 16242 (sparseMask 0x1a701e502920296029802c006f30710071207160718078e0886088a088c08de08e00988098c098e099009c209c609d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq968 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq330 r) rfl
  let h10 := pos h (eq332 r) rfl
  let h11 := pos h (eq333 r) rfl
  let h12 := pos h (eq1250 r) rfl
  let h13 := pos h (eq1252 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1095 r) rfl
  let h17 := pos h (eq905 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq908 r) rfl
  let h20 := pos h (eq909 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1223 r) rfl
  let h23 := pos h (eq1224 r) rfl
  let h24 := pos h (eq1225 r) rfl
  fourTest r.q 8 6 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_10_up r 8 h4)
    (cut8_1_10_up r 6 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut6_1_8_up r 6 h9 h10 h11)
    (cut6_10_8_up r 1 h12 h13)
    (cut1_8_6_10p r h14 h15 h16)
    (cut1_6_z_8p r 6 h17 h18 h19 h20)
    (cut1_10_6_up r 1 h21 h22 h23 h24)
    (cut10_8_z_up r 1 10)
    (cut10_6_z_up r 1 8)
    (cut10_1_z_up r 1 6)

theorem seed16243 (r : Model) : Yes (asgn r) (seeds 16243) :=
  moveClause r 16243 (sparseMask 0x1a3040704a804ac04ae04d804ea06f3073c073e074207440790079e08aa08ae08b208de08e208f609340938093a093c095c0960096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq969 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq597 r) rfl
  let h10 := pos h (eq599 r) rfl
  let h11 := pos h (eq600 r) rfl
  let h12 := pos h (eq1199 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq927 r) rfl
  let h18 := pos h (eq928 r) rfl
  let h19 := pos h (eq930 r) rfl
  let h20 := pos h (eq931 r) rfl
  let h21 := pos h (eq1179 r) rfl
  let h22 := pos h (eq1181 r) rfl
  let h23 := pos h (eq1182 r) rfl
  let h24 := pos h (eq1183 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq630 r) rfl
  fourTest r.q 8 6 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_9_up r 8 h4)
    (cut8_3_9_up r 6 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut6_8_z_9p r 8 h7 h8)
    (cut6_3_8_up r 6 h9 h10 h11)
    (cut6_9_8_up r 3 h12 h13)
    (cut3_8_6_9p r h14 h15 h16)
    (cut3_6_z_8p r 6 h17 h18 h19 h20)
    (cut3_9_6_up r 3 h21 h22 h23 h24)
    (cut9_8_z_up r 3 9 h25)
    (cut9_6_z_up r 3 8 h26)
    (cut9_3_z_up r 3 6 h27)

theorem seed16244 (r : Model) : Yes (asgn r) (seeds 16244) :=
  moveClause r 16244 (sparseMask 0x1a7040704a804ac04ae04d606f3073c073e07420744078e08aa08ae08b008de08e009a009a409a609a809c209c609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq968 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq597 r) rfl
  let h10 := pos h (eq599 r) rfl
  let h11 := pos h (eq600 r) rfl
  let h12 := pos h (eq1250 r) rfl
  let h13 := pos h (eq1252 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1113 r) rfl
  let h17 := pos h (eq927 r) rfl
  let h18 := pos h (eq928 r) rfl
  let h19 := pos h (eq930 r) rfl
  let h20 := pos h (eq931 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1235 r) rfl
  let h23 := pos h (eq1236 r) rfl
  let h24 := pos h (eq1237 r) rfl
  fourTest r.q 8 6 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_10_up r 8 h4)
    (cut8_3_10_up r 6 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut6_3_8_up r 6 h9 h10 h11)
    (cut6_10_8_up r 3 h12 h13)
    (cut3_8_6_10p r h14 h15 h16)
    (cut3_6_z_8p r 6 h17 h18 h19 h20)
    (cut3_10_6_up r 3 h21 h22 h23 h24)
    (cut10_8_z_up r 3 10)
    (cut10_6_z_up r 3 8)
    (cut10_3_z_up r 3 6)

theorem seed16245 (r : Model) : Yes (asgn r) (seeds 16245) :=
  moveClause r 16245 (sparseMask 0x1a3050f05aa05ae05b005da05ec06f3075207540758075a0790079e08bc08c008c408de08e208f6094209460948094a095c0960096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq969 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq726 r) rfl
  let h10 := pos h (eq728 r) rfl
  let h11 := pos h (eq729 r) rfl
  let h12 := pos h (eq1199 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq938 r) rfl
  let h18 := pos h (eq939 r) rfl
  let h19 := pos h (eq941 r) rfl
  let h20 := pos h (eq942 r) rfl
  let h21 := pos h (eq1186 r) rfl
  let h22 := pos h (eq1188 r) rfl
  let h23 := pos h (eq1189 r) rfl
  let h24 := pos h (eq1190 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq759 r) rfl
  fourTest r.q 8 6 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_9_up r 8 h4)
    (cut8_4_9_up r 6 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut6_8_z_9p r 8 h7 h8)
    (cut6_4_8_up r 6 h9 h10 h11)
    (cut6_9_8_up r 4 h12 h13)
    (cut4_8_6_9p r h14 h15 h16)
    (cut4_6_z_8p r 6 h17 h18 h19 h20)
    (cut4_9_6_up r 4 h21 h22 h23 h24)
    (cut9_8_z_up r 4 9 h25)
    (cut9_6_z_up r 4 8 h26)
    (cut9_4_z_up r 4 6 h27)

theorem seed16246 (r : Model) : Yes (asgn r) (seeds 16246) :=
  moveClause r 16246 (sparseMask 0x1a706f3077e0780078e07b5083a083c084808de08e008ec097909c609ca09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq968 r) rfl
  let h5 := pos h (eq1061 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq1252 r) rfl
  let h12 := pos h (eq1143 r) rfl
  let h13 := pos h (eq960 r) rfl
  let h14 := pos h (eq961 r) rfl
  let h15 := pos h (eq1254 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fourTest r.q 8 6 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_6_10_up r 8 h4)
    (cut8_7_10_up r 6 h5)
    (cut8_10_z_up r 10 7 h6)
    (cut6_8_z_10p r 8 h7 h8)
    (cut6_7_8_up r 6 h9 h10)
    (cut6_10_8_7p r h11)
    (cut7_8_z_10p r 6 h12)
    (cut7_6_z_8p r 6 h13 h14)
    (cut7_10_z_up r 6 7 h15 h16)
    (cut10_8_z_up r 7 10)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed16247 (r : Model) : Yes (asgn r) (seeds 16247) :=
  moveClause r 16247 (sparseMask 0x47018a018e01a301aa01c007b407b807bb07c407ca084a08560868086c087c08ee08f609000904090c09120968096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq214 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq198 r) rfl
  let h9 := pos h (eq200 r) rfl
  let h10 := pos h (eq1205 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1079 r) rfl
  let h13 := pos h (eq1087 r) rfl
  let h14 := pos h (eq987 r) rfl
  let h15 := pos h (eq989 r) rfl
  let h16 := pos h (eq995 r) rfl
  let h17 := pos h (eq998 r) rfl
  let h18 := pos h (eq1153 r) rfl
  let h19 := pos h (eq1155 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq225 r) rfl
  fourTest r.q 8 7 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_0_9_up r 7 h5)
    (cut8_9_z_up r 9 0 h6)
    (cut7_8_z_9p r 8 h7)
    (cut7_0_8_up r 7 h8 h9)
    (cut7_9_8_up r 0 h10)
    (cut0_8_7_9p r h11 h12 h13)
    (cut0_7_z_8p r 7 h14 h15 h16 h17)
    (cut0_9_7_up r 0 h18 h19 h20 h21)
    (cut9_8_z_up r 0 9 h22)
    (cut9_7_z_up r 0 8 h23)
    (cut9_0_z_up r 0 7 h24)

theorem seed16248 (r : Model) : Yes (asgn r) (seeds 16248) :=
  moveClause r 16248 (sparseMask 0x47018a018e01a601a707b407b807bb07c407ca08480868086c087608ec097409780980098409cc09d00ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1061 r) rfl
  let h5 := pos h (eq212 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq198 r) rfl
  let h9 := pos h (eq200 r) rfl
  let h10 := pos h (eq1255 r) rfl
  let h11 := pos h (eq1077 r) rfl
  let h12 := pos h (eq1079 r) rfl
  let h13 := pos h (eq1084 r) rfl
  let h14 := pos h (eq987 r) rfl
  let h15 := pos h (eq989 r) rfl
  let h16 := pos h (eq995 r) rfl
  let h17 := pos h (eq998 r) rfl
  let h18 := pos h (eq1211 r) rfl
  let h19 := pos h (eq1213 r) rfl
  let h20 := pos h (eq1217 r) rfl
  let h21 := pos h (eq1219 r) rfl
  fourTest r.q 8 7 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_10_up r 8 h4)
    (cut8_0_10_up r 7 h5)
    (cut8_10_z_up r 10 0 h6)
    (cut7_8_z_10p r 8 h7)
    (cut7_0_8_up r 7 h8 h9)
    (cut7_10_8_up r 0 h10)
    (cut0_8_7_10p r h11 h12 h13)
    (cut0_7_z_8p r 7 h14 h15 h16 h17)
    (cut0_10_7_up r 0 h18 h19 h20 h21)
    (cut10_8_z_up r 0 10)
    (cut10_7_z_up r 0 8)
    (cut10_0_z_up r 0 7)

theorem seed16249 (r : Model) : Yes (asgn r) (seeds 16249) :=
  moveClause r 16249 (sparseMask 0x1a301eb02ac02ae02c202d407bb07d607d807dc07de084a085608860888088e08ee08f60918091a091e09200968096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq343 r) rfl
  let h9 := pos h (eq344 r) rfl
  let h10 := pos h (eq1205 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1096 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1007 r) rfl
  let h17 := pos h (eq1008 r) rfl
  let h18 := pos h (eq1165 r) rfl
  let h19 := pos h (eq1166 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq1169 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq363 r) rfl
  fourTest r.q 8 7 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_1_9_up r 7 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut7_8_z_9p r 8 h7)
    (cut7_1_8_up r 7 h8 h9)
    (cut7_9_8_up r 1 h10)
    (cut1_8_7_9p r h11 h12 h13)
    (cut1_7_z_8p r 7 h14 h15 h16 h17)
    (cut1_9_7_up r 1 h18 h19 h20 h21)
    (cut9_8_z_up r 1 9 h22)
    (cut9_7_z_up r 1 8 h23)
    (cut9_1_z_up r 1 7 h24)

theorem seed16250 (r : Model) : Yes (asgn r) (seeds 16250) :=
  moveClause r 16250 (sparseMask 0x1a701eb02ac02ae02c007bb07d607d807dc07de084808860888088c08ec0988098a098e099009cc09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1061 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq343 r) rfl
  let h9 := pos h (eq344 r) rfl
  let h10 := pos h (eq1255 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1007 r) rfl
  let h17 := pos h (eq1008 r) rfl
  let h18 := pos h (eq1221 r) rfl
  let h19 := pos h (eq1222 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  fourTest r.q 8 7 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_10_up r 8 h4)
    (cut8_1_10_up r 7 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut7_8_z_10p r 8 h7)
    (cut7_1_8_up r 7 h8 h9)
    (cut7_10_8_up r 1 h10)
    (cut1_8_7_10p r h11 h12 h13)
    (cut1_7_z_8p r 7 h14 h15 h16 h17)
    (cut1_10_7_up r 1 h18 h19 h20 h21)
    (cut10_8_z_up r 1 10)
    (cut10_7_z_up r 1 8)
    (cut10_1_z_up r 1 7)

theorem seed16251 (r : Model) : Yes (asgn r) (seeds 16251) :=
  moveClause r 16251 (sparseMask 0x1a302ff03ba03bc03d003e207bb07ea07ec07f007f2084a08560898089a08a008ee08f609260928092c092e0968096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq489 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq478 r) rfl
  let h9 := pos h (eq479 r) rfl
  let h10 := pos h (eq1205 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1105 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1017 r) rfl
  let h17 := pos h (eq1018 r) rfl
  let h18 := pos h (eq1172 r) rfl
  let h19 := pos h (eq1173 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq498 r) rfl
  fourTest r.q 8 7 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_2_9_up r 7 h5)
    (cut8_9_z_up r 9 2 h6)
    (cut7_8_z_9p r 8 h7)
    (cut7_2_8_up r 7 h8 h9)
    (cut7_9_8_up r 2 h10)
    (cut2_8_7_9p r h11 h12 h13)
    (cut2_7_z_8p r 7 h14 h15 h16 h17)
    (cut2_9_7_up r 2 h18 h19 h20 h21)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h23)
    (cut9_2_z_up r 2 7 h24)

theorem seed16252 (r : Model) : Yes (asgn r) (seeds 16252) :=
  moveClause r 16252 (sparseMask 0x1a3040d04c204c404d804ea07bb07fe080008040806084a085608aa08ac08b208ee08f609340936093a093c0968096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq621 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq610 r) rfl
  let h9 := pos h (eq611 r) rfl
  let h10 := pos h (eq1205 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1114 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq1028 r) rfl
  let h18 := pos h (eq1179 r) rfl
  let h19 := pos h (eq1180 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq630 r) rfl
  fourTest r.q 8 7 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_3_9_up r 7 h5)
    (cut8_9_z_up r 9 3 h6)
    (cut7_8_z_9p r 8 h7)
    (cut7_3_8_up r 7 h8 h9)
    (cut7_9_8_up r 3 h10)
    (cut3_8_7_9p r h11 h12 h13)
    (cut3_7_z_8p r 7 h14 h15 h16 h17)
    (cut3_9_7_up r 3 h18 h19 h20 h21)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h23)
    (cut9_3_z_up r 3 7 h24)

theorem seed16253 (r : Model) : Yes (asgn r) (seeds 16253) :=
  moveClause r 16253 (sparseMask 0x1a7040d04c204c404d607bb07fe080008040806084808aa08ac08b008ec09a009a209a609a809cc09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1061 r) rfl
  let h5 := pos h (eq620 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq610 r) rfl
  let h9 := pos h (eq611 r) rfl
  let h10 := pos h (eq1255 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1113 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq1028 r) rfl
  let h18 := pos h (eq1233 r) rfl
  let h19 := pos h (eq1234 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  fourTest r.q 8 7 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_10_up r 8 h4)
    (cut8_3_10_up r 7 h5)
    (cut8_10_z_up r 10 3 h6)
    (cut7_8_z_10p r 8 h7)
    (cut7_3_8_up r 7 h8 h9)
    (cut7_10_8_up r 3 h10)
    (cut3_8_7_10p r h11 h12 h13)
    (cut3_7_z_8p r 7 h14 h15 h16 h17)
    (cut3_10_7_up r 3 h18 h19 h20 h21)
    (cut10_8_z_up r 3 10)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)

theorem seed16254 (r : Model) : Yes (asgn r) (seeds 16254) :=
  moveClause r 16254 (sparseMask 0x1a3051505c405c605da05ec07bb081208140818081a084a085608bc08be08c408ee08f6094209440948094a0968096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq750 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq739 r) rfl
  let h9 := pos h (eq740 r) rfl
  let h10 := pos h (eq1205 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1123 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1037 r) rfl
  let h17 := pos h (eq1038 r) rfl
  let h18 := pos h (eq1186 r) rfl
  let h19 := pos h (eq1187 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq1190 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq759 r) rfl
  fourTest r.q 8 7 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_4_9_up r 7 h5)
    (cut8_9_z_up r 9 4 h6)
    (cut7_8_z_9p r 8 h7)
    (cut7_4_8_up r 7 h8 h9)
    (cut7_9_8_up r 4 h10)
    (cut4_8_7_9p r h11 h12 h13)
    (cut4_7_z_8p r 7 h14 h15 h16 h17)
    (cut4_9_7_up r 4 h18 h19 h20 h21)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h23)
    (cut9_4_z_up r 4 7 h24)

theorem seed16255 (r : Model) : Yes (asgn r) (seeds 16255) :=
  moveClause r 16255 (sparseMask 0x1a7060f06ac06ae06be07bb0826082a082c084808ce08d208ec097109b809bc09be09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1061 r) rfl
  let h5 := pos h (eq864 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq855 r) rfl
  let h9 := pos h (eq856 r) rfl
  let h10 := pos h (eq1255 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1044 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq1245 r) rfl
  let h17 := pos h (eq1247 r) rfl
  let h18 := pos h (eq1248 r) rfl
  fourTest r.q 8 7 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_7_10_up r 8 h4)
    (cut8_5_10_up r 7 h5)
    (cut8_10_z_up r 10 5 h6)
    (cut7_8_z_10p r 8 h7)
    (cut7_5_8_up r 7 h8 h9)
    (cut7_10_8_up r 5 h10)
    (cut5_8_7_10p r h11 h12)
    (cut5_7_z_8p r 7 h13 h14 h15)
    (cut5_10_7_up r 5 h16 h17 h18)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed16256 (r : Model) : Yes (asgn r) (seeds 16256) :=
  moveClause r 16256 (sparseMask 0x1a307bb084a08ee090f097909cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq1144 r) rfl
  let h6 := pos h (eq1255 r) rfl
  fourTest r.q 8 7 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut8_7_9_up r 8 h4)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)
    (cut7_8_z_9p r 8 h5)
    (cut7_10_8_up r 7 h6)
    (cut7_9_8_10p r )
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed16257 (r : Model) : Yes (asgn r) (seeds 16257) :=
  moveClause r 16257 (sparseMask 0x5b01a701c00868086c08700900090409080909091209740978097c098009d00ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq225 r) rfl
  let h6 := pos h (eq1077 r) rfl
  let h7 := pos h (eq1079 r) rfl
  let h8 := pos h (eq1081 r) rfl
  let h9 := pos h (eq1153 r) rfl
  let h10 := pos h (eq1155 r) rfl
  let h11 := pos h (eq1157 r) rfl
  let h12 := pos h (eq1162 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  fourTest r.q 8 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_0_10_9p r )
    (cut8_10_z_up r 10 0 h4)
    (cut9_8_z_10p r 8)
    (cut9_0_z_up r 8 9 h5)
    (cut9_10_z_up r 8 0)
    (cut0_8_9_10p r h6 h7 h8)
    (cut0_9_z_8p r 9 h9 h10 h11 h12)
    (cut0_10_9_up r 0 h13 h14 h15 h16)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_0_z_up r 0 9)

theorem seed16258 (r : Model) : Yes (asgn r) (seeds 16258) :=
  moveClause r 16258 (sparseMask 0x1a701f702d408860888088a09090918091a091c09200988098a098c098e09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq363 r) rfl
  let h6 := pos h (eq1092 r) rfl
  let h7 := pos h (eq1093 r) rfl
  let h8 := pos h (eq1094 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  fourTest r.q 8 9 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h4)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h5)
    (cut9_10_z_up r 8 1)
    (cut1_8_9_10p r h6 h7 h8)
    (cut1_9_z_8p r 9 h9 h10 h11 h12)
    (cut1_10_9_up r 1 h13 h14 h15 h16)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut10_1_z_up r 1 9)

theorem seed16259 (r : Model) : Yes (asgn r) (seeds 16259) :=
  moveClause r 16259 (sparseMask 0x1a7030b03e20898089a089c090909260928092a092e099409960998099a09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq498 r) rfl
  let h6 := pos h (eq1101 r) rfl
  let h7 := pos h (eq1102 r) rfl
  let h8 := pos h (eq1103 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  fourTest r.q 8 9 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h4)
    (cut9_8_z_10p r 8)
    (cut9_2_z_up r 8 9 h5)
    (cut9_10_z_up r 8 2)
    (cut2_8_9_10p r h6 h7 h8)
    (cut2_9_z_8p r 9 h9 h10 h11 h12)
    (cut2_10_9_up r 2 h13 h14 h15 h16)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_2_z_up r 2 9)

theorem seed16260 (r : Model) : Yes (asgn r) (seeds 16260) :=
  moveClause r 16260 (sparseMask 0x1a7041904ea08aa08ac08ae0909093409360938093c09a009a209a409a609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq630 r) rfl
  let h6 := pos h (eq1110 r) rfl
  let h7 := pos h (eq1111 r) rfl
  let h8 := pos h (eq1112 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  fourTest r.q 8 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h4)
    (cut9_8_z_10p r 8)
    (cut9_3_z_up r 8 9 h5)
    (cut9_10_z_up r 8 3)
    (cut3_8_9_10p r h6 h7 h8)
    (cut3_9_z_8p r 9 h9 h10 h11 h12)
    (cut3_10_9_up r 3 h13 h14 h15 h16)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut10_3_z_up r 3 9)

theorem seed16261 (r : Model) : Yes (asgn r) (seeds 16261) :=
  moveClause r 16261 (sparseMask 0x1a7052105ec08bc08be08c00909094209440946094a09ac09ae09b009b209d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq759 r) rfl
  let h6 := pos h (eq1119 r) rfl
  let h7 := pos h (eq1120 r) rfl
  let h8 := pos h (eq1121 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  fourTest r.q 8 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h4)
    (cut9_8_z_10p r 8)
    (cut9_4_z_up r 8 9 h5)
    (cut9_10_z_up r 8 4)
    (cut4_8_9_10p r h6 h7 h8)
    (cut4_9_z_8p r 9 h9 h10 h11 h12)
    (cut4_10_9_up r 4 h13 h14 h15 h16)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut10_4_z_up r 4 9)

theorem seed16262 (r : Model) : Yes (asgn r) (seeds 16262) :=
  moveClause r 16262 (sparseMask 0x1a7061b06d008ce08d00909095009520956097109b809ba09bc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq873 r) rfl
  let h6 := pos h (eq1128 r) rfl
  let h7 := pos h (eq1129 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  fourTest r.q 8 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h4)
    (cut9_8_z_10p r 8)
    (cut9_5_z_up r 8 9 h5)
    (cut9_10_z_up r 8 5)
    (cut5_8_9_10p r h6 h7)
    (cut5_9_z_8p r 9 h8 h9 h10)
    (cut5_10_9_up r 5 h11 h12 h13)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut10_5_z_up r 5 9)

theorem seed16263 (r : Model) : Yes (asgn r) (seeds 16263) :=
  moveClause r 16263 (sparseMask 0x1a706f9079e08de0909095c0960097509c209c409d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq976 r) rfl
  let h6 := pos h (eq1136 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  fourTest r.q 8 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h4)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h5)
    (cut9_10_z_up r 8 6)
    (cut6_8_9_10p r h6)
    (cut6_9_z_8p r 9 h7 h8)
    (cut6_10_9_up r 6 h9 h10)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut10_6_z_up r 6 9)

theorem seed16264 (r : Model) : Yes (asgn r) (seeds 16264) :=
  moveClause r 16264 (sparseMask 0x1a707c1085609090968097909ca09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1257 r) rfl
  let h5 := pos h (eq1068 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1254 r) rfl
  fourTest r.q 8 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h4)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h5)
    (cut9_10_z_up r 8 7)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h6)
    (cut7_10_9_up r 7 h7)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed16265 (r : Model) : Yes (asgn r) (seeds 16265) :=
  moveClause r 16265 (sparseMask 0x1a301fd08860888088a08f60918091a091c091e096e097d0988098a098c09900a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1092 r) rfl
  let h6 := pos h (eq1093 r) rfl
  let h7 := pos h (eq1094 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1222 r) rfl
  let h10 := pos h (eq1223 r) rfl
  let h11 := pos h (eq1225 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h4)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_9_z_up r 8 1)
    (cut1_8_10_9p r h5 h6 h7)
    (cut1_10_z_8p r 10 h8 h9 h10 h11)
    (cut1_9_10_up r 1 h12 h13 h14 h15)
    (cut9_8_z_up r 1 9 h16)
    (cut9_10_z_up r 1 8)
    (cut9_1_z_10p r 1)

theorem seed16266 (r : Model) : Yes (asgn r) (seeds 16266) :=
  moveClause r 16266 (sparseMask 0x1a303110898089a089c08f609260928092a092c096e097d099409960998099c0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1101 r) rfl
  let h6 := pos h (eq1102 r) rfl
  let h7 := pos h (eq1103 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1231 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h4)
    (cut10_8_z_up r 8 9)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut2_8_10_9p r h5 h6 h7)
    (cut2_10_z_8p r 10 h8 h9 h10 h11)
    (cut2_9_10_up r 2 h12 h13 h14 h15)
    (cut9_8_z_up r 2 9 h16)
    (cut9_10_z_up r 2 8)
    (cut9_2_z_10p r 2)

theorem seed16267 (r : Model) : Yes (asgn r) (seeds 16267) :=
  moveClause r 16267 (sparseMask 0x1a3041f08aa08ac08ae08f6093409360938093a096e097d09a009a209a409a80b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1110 r) rfl
  let h6 := pos h (eq1111 r) rfl
  let h7 := pos h (eq1112 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1237 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h4)
    (cut10_8_z_up r 8 9)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut3_8_10_9p r h5 h6 h7)
    (cut3_10_z_8p r 10 h8 h9 h10 h11)
    (cut3_9_10_up r 3 h12 h13 h14 h15)
    (cut9_8_z_up r 3 9 h16)
    (cut9_10_z_up r 3 8)
    (cut9_3_z_10p r 3)

theorem seed16268 (r : Model) : Yes (asgn r) (seeds 16268) :=
  moveClause r 16268 (sparseMask 0x1a3052708bc08be08c008f60942094409460948096e097d09ac09ae09b009b40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1119 r) rfl
  let h6 := pos h (eq1120 r) rfl
  let h7 := pos h (eq1121 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1243 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h4)
    (cut10_8_z_up r 8 9)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut4_8_10_9p r h5 h6 h7)
    (cut4_10_z_8p r 10 h8 h9 h10 h11)
    (cut4_9_10_up r 4 h12 h13 h14 h15)
    (cut9_8_z_up r 4 9 h16)
    (cut9_10_z_up r 4 8)
    (cut9_4_z_10p r 4)

theorem seed16269 (r : Model) : Yes (asgn r) (seeds 16269) :=
  moveClause r 16269 (sparseMask 0x1a3062108ce08d008f608fd095009520954096e097d09b809ba09be) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1128 r) rfl
  let h6 := pos h (eq1129 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1248 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h4)
    (cut10_8_z_up r 8 9)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut5_8_10_9p r h5 h6)
    (cut5_10_z_8p r 10 h7 h8 h9)
    (cut5_9_10_up r 5 h10 h11 h12)
    (cut9_8_z_up r 5 9 h13)
    (cut9_10_z_up r 5 8)
    (cut9_5_z_10p r 5)

theorem seed16270 (r : Model) : Yes (asgn r) (seeds 16270) :=
  moveClause r 16270 (sparseMask 0x1a306ff08de08f60901095c095e096e097d09c209c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1136 r) rfl
  let h6 := pos h (eq1250 r) rfl
  let h7 := pos h (eq1252 r) rfl
  let h8 := pos h (eq1199 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h4)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut10_9_z_up r 8 6)
    (cut6_8_10_9p r h5)
    (cut6_10_z_8p r 10 h6 h7)
    (cut6_9_10_up r 6 h8 h9)
    (cut9_8_z_up r 6 9 h10)
    (cut9_10_z_up r 6 8)
    (cut9_6_z_10p r 6)

theorem seed16271 (r : Model) : Yes (asgn r) (seeds 16271) :=
  moveClause r 16271 (sparseMask 0x1a307c708f609050966096e097d09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1208 r) rfl
  let h5 := pos h (eq1255 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1148 r) rfl
  fourTest r.q 8 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h4)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h5)
    (cut7_9_10_up r 7 h6)
    (cut9_8_z_up r 7 9 h7)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed16272 (r : Model) : Yes (asgn r) (seeds 16272) :=
  moveClause r 16272 (sparseMask 0x360040004a0054005b006801bd01e201e801ee01f40200090009040908090c0918091a091c091e09740978097c09800988098a098c098e099009e10a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq242 r) rfl
  let h9 := pos h (eq245 r) rfl
  let h10 := pos h (eq248 r) rfl
  let h11 := pos h (eq251 r) rfl
  let h12 := pos h (eq257 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1165 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1167 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq28 r) rfl
  let h22 := pos h (eq33 r) rfl
  let h23 := pos h (eq38 r) rfl
  let h24 := pos h (eq43 r) rfl
  let h25 := pos h (eq53 r) rfl
  let h26 := pos h (eq1221 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  fourTest r.q 9 0 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_10_z_up r 10 1)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_1_9_up r 0 h8 h9 h10 h11 h12)
    (cut0_10_9_up r 1 h13 h14 h15 h16)
    (cut1_9_z_10p r 0 h17 h18 h19 h20)
    (cut1_0_z_9p r 0 h21 h22 h23 h24 h25)
    (cut1_10_z_up r 0 1 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 1 10)
    (cut10_0_z_up r 1 9)
    (cut10_1_z_up r 1 0)

theorem seed16273 (r : Model) : Yes (asgn r) (seeds 16273) :=
  moveClause r 16273 (sparseMask 0x5b008e00920096009a00a201bd02f602fc030203080314090009040908090c09260928092a092c09740978097c0980099409960998099a099c0a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq380 r) rfl
  let h9 := pos h (eq383 r) rfl
  let h10 := pos h (eq386 r) rfl
  let h11 := pos h (eq389 r) rfl
  let h12 := pos h (eq395 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1172 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq72 r) rfl
  let h22 := pos h (eq74 r) rfl
  let h23 := pos h (eq76 r) rfl
  let h24 := pos h (eq78 r) rfl
  let h25 := pos h (eq82 r) rfl
  let h26 := pos h (eq1227 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  fourTest r.q 9 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_10_z_up r 10 2)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_2_9_up r 0 h8 h9 h10 h11 h12)
    (cut0_10_9_up r 2 h13 h14 h15 h16)
    (cut2_9_z_10p r 0 h17 h18 h19 h20)
    (cut2_0_z_9p r 0 h21 h22 h23 h24 h25)
    (cut2_10_z_up r 0 2 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)

theorem seed16274 (r : Model) : Yes (asgn r) (seeds 16274) :=
  moveClause r 16274 (sparseMask 0x5b00c800cc00d000d400dc01bd0404040a041004160422090009040908090c093409360938093a09740978097c098009a009a209a409a609a80ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq515 r) rfl
  let h9 := pos h (eq518 r) rfl
  let h10 := pos h (eq521 r) rfl
  let h11 := pos h (eq524 r) rfl
  let h12 := pos h (eq530 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq101 r) rfl
  let h22 := pos h (eq103 r) rfl
  let h23 := pos h (eq105 r) rfl
  let h24 := pos h (eq107 r) rfl
  let h25 := pos h (eq111 r) rfl
  let h26 := pos h (eq1233 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  fourTest r.q 9 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_3_9_up r 0 h8 h9 h10 h11 h12)
    (cut0_10_9_up r 3 h13 h14 h15 h16)
    (cut3_9_z_10p r 0 h17 h18 h19 h20)
    (cut3_0_z_9p r 0 h21 h22 h23 h24 h25)
    (cut3_10_z_up r 0 3 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)

theorem seed16275 (r : Model) : Yes (asgn r) (seeds 16275) :=
  moveClause r 16275 (sparseMask 0x5b01020106010a010e011601bd050c05120518051e052a090009040908090c094209440946094809740978097c098009ac09ae09b009b209b40b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq647 r) rfl
  let h9 := pos h (eq650 r) rfl
  let h10 := pos h (eq653 r) rfl
  let h11 := pos h (eq656 r) rfl
  let h12 := pos h (eq662 r) rfl
  let h13 := pos h (eq1211 r) rfl
  let h14 := pos h (eq1213 r) rfl
  let h15 := pos h (eq1215 r) rfl
  let h16 := pos h (eq1217 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1187 r) rfl
  let h19 := pos h (eq1188 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq130 r) rfl
  let h22 := pos h (eq132 r) rfl
  let h23 := pos h (eq134 r) rfl
  let h24 := pos h (eq136 r) rfl
  let h25 := pos h (eq140 r) rfl
  let h26 := pos h (eq1239 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  fourTest r.q 9 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_4_9_up r 0 h8 h9 h10 h11 h12)
    (cut0_10_9_up r 4 h13 h14 h15 h16)
    (cut4_9_z_10p r 0 h17 h18 h19 h20)
    (cut4_0_z_9p r 0 h21 h22 h23 h24 h25)
    (cut4_10_z_up r 0 4 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)

theorem seed16276 (r : Model) : Yes (asgn r) (seeds 16276) :=
  moveClause r 16276 (sparseMask 0x5b01340138013c014401bd060c061206180624090009040908090c09500952095409710978097c098009b809ba09bc09be0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq775 r) rfl
  let h9 := pos h (eq778 r) rfl
  let h10 := pos h (eq781 r) rfl
  let h11 := pos h (eq787 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq1193 r) rfl
  let h16 := pos h (eq1194 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq155 r) rfl
  let h19 := pos h (eq157 r) rfl
  let h20 := pos h (eq159 r) rfl
  let h21 := pos h (eq163 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 9 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_5_9_up r 0 h8 h9 h10 h11)
    (cut0_10_9_5p r h12 h13 h14)
    (cut5_9_z_10p r 0 h15 h16 h17)
    (cut5_0_z_9p r 0 h18 h19 h20 h21)
    (cut5_10_z_up r 0 5 h22 h23 h24 h25)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_5_z_up r 5 0)

theorem seed16277 (r : Model) : Yes (asgn r) (seeds 16277) :=
  moveClause r 16277 (sparseMask 0x5b01600164016c01bd06ea06f006f60702090009040908090c095c095e09740975097c098009c209c409c60bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq886 r) rfl
  let h9 := pos h (eq889 r) rfl
  let h10 := pos h (eq892 r) rfl
  let h11 := pos h (eq898 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1215 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq183 r) rfl
  let h20 := pos h (eq1250 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  fourTest r.q 9 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_6_9_up r 0 h8 h9 h10 h11)
    (cut0_10_9_6p r h12 h13 h14)
    (cut6_9_z_10p r 0 h15 h16)
    (cut6_0_z_9p r 0 h17 h18 h19)
    (cut6_10_z_up r 0 6 h20 h21 h22)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)

theorem seed16278 (r : Model) : Yes (asgn r) (seeds 16278) :=
  moveClause r 16278 (sparseMask 0x5b0186018e01bd07b407b807be07ca090009040908090c0966097409780979098009ca09cc0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq998 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq196 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 9 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_7_9_up r 0 h8 h9 h10 h11)
    (cut0_10_9_7p r h12 h13 h14)
    (cut7_9_z_10p r 0 h15)
    (cut7_0_z_9p r 0 h16 h17)
    (cut7_10_z_up r 0 7 h18 h19)
    (cut10_9_z_up r 7 10)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)

theorem seed16279 (r : Model) : Yes (asgn r) (seeds 16279) :=
  moveClause r 16279 (sparseMask 0x5b01aa01bd0868086c0870087c090009040908090c09740978097c097d09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1153 r) rfl
  let h5 := pos h (eq1155 r) rfl
  let h6 := pos h (eq1157 r) rfl
  let h7 := pos h (eq1159 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1079 r) rfl
  let h10 := pos h (eq1081 r) rfl
  let h11 := pos h (eq1087 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 9 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10p r 9 h4 h5 h6 h7)
    (cut0_8_9_up r 0 h8 h9 h10 h11)
    (cut0_10_9_8p r h12 h13 h14)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h15)
    (cut8_10_z_up r 0 8 h16)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)

theorem seed16280 (r : Model) : Yes (asgn r) (seeds 16280) :=
  moveClause r 16280 (sparseMask 0x360040004a0054006801bd01e201e801ee01f401f70200090009040908090c0918091a091c091e09740978097c098009840988098a098c098e0a4f0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq53 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq242 r) rfl
  let h22 := pos h (eq245 r) rfl
  let h23 := pos h (eq248 r) rfl
  let h24 := pos h (eq251 r) rfl
  let h25 := pos h (eq257 r) rfl
  let h26 := pos h (eq1211 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  fourTest r.q 9 1 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_0_9_up r 1 h8 h9 h10 h11 h12)
    (cut1_10_9_up r 0 h13 h14 h15 h16)
    (cut0_9_z_10p r 1 h17 h18 h19 h20)
    (cut0_1_z_9p r 1 h21 h22 h23 h24 h25)
    (cut0_10_z_up r 1 0 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 0 10)
    (cut10_1_z_up r 0 9)
    (cut10_0_z_up r 0 1)

theorem seed16281 (r : Model) : Yes (asgn r) (seeds 16281) :=
  moveClause r 16281 (sparseMask 0x1bd01f70218021a021c021e022203260328032a032c03300918091a091c091e09260928092a092c0988098a098c098e099409960998099a099c09e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq409 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq1172 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq269 r) rfl
  let h22 := pos h (eq270 r) rfl
  let h23 := pos h (eq271 r) rfl
  let h24 := pos h (eq272 r) rfl
  let h25 := pos h (eq274 r) rfl
  let h26 := pos h (eq1227 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  fourTest r.q 9 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_2_9_up r 1 h8 h9 h10 h11 h12)
    (cut1_10_9_up r 2 h13 h14 h15 h16)
    (cut2_9_z_10p r 1 h17 h18 h19 h20)
    (cut2_1_z_9p r 1 h21 h22 h23 h24 h25)
    (cut2_10_z_up r 1 2 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 2 10)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed16282 (r : Model) : Yes (asgn r) (seeds 16282) :=
  moveClause r 16282 (sparseMask 0x1bd01f7023a023c023e02400244043404360438043a043e0918091a091c091e093409360938093a0988098a098c098e09a009a209a409a609a809f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq544 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq286 r) rfl
  let h22 := pos h (eq287 r) rfl
  let h23 := pos h (eq288 r) rfl
  let h24 := pos h (eq289 r) rfl
  let h25 := pos h (eq291 r) rfl
  let h26 := pos h (eq1233 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  fourTest r.q 9 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_3_9_up r 1 h8 h9 h10 h11 h12)
    (cut1_10_9_up r 3 h13 h14 h15 h16)
    (cut3_9_z_10p r 1 h17 h18 h19 h20)
    (cut3_1_z_9p r 1 h21 h22 h23 h24 h25)
    (cut3_10_z_up r 1 3 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)

theorem seed16283 (r : Model) : Yes (asgn r) (seeds 16283) :=
  moveClause r 16283 (sparseMask 0x1bd01f7025c025e026002620266053c053e0540054205460918091a091c091e09420944094609480988098a098c098e09ac09ae09b009b209b40a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq676 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1187 r) rfl
  let h19 := pos h (eq1188 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq303 r) rfl
  let h22 := pos h (eq304 r) rfl
  let h23 := pos h (eq305 r) rfl
  let h24 := pos h (eq306 r) rfl
  let h25 := pos h (eq308 r) rfl
  let h26 := pos h (eq1239 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  fourTest r.q 9 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_4_9_up r 1 h8 h9 h10 h11 h12)
    (cut1_10_9_up r 4 h13 h14 h15 h16)
    (cut4_9_z_10p r 1 h17 h18 h19 h20)
    (cut4_1_z_9p r 1 h21 h22 h23 h24 h25)
    (cut4_10_z_up r 1 4 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed16284 (r : Model) : Yes (asgn r) (seeds 16284) :=
  moveClause r 16284 (sparseMask 0x1bd01f70278027a027c0280063406360638063c0918091a091c091e0950095209540971098a098c098e09b809ba09bc09be0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq799 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq1193 r) rfl
  let h16 := pos h (eq1194 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq317 r) rfl
  let h19 := pos h (eq318 r) rfl
  let h20 := pos h (eq319 r) rfl
  let h21 := pos h (eq321 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 9 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_5_9_up r 1 h8 h9 h10 h11)
    (cut1_10_9_5p r h12 h13 h14)
    (cut5_9_z_10p r 1 h15 h16 h17)
    (cut5_1_z_9p r 1 h18 h19 h20 h21)
    (cut5_10_z_up r 1 5 h22 h23 h24 h25)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)

theorem seed16285 (r : Model) : Yes (asgn r) (seeds 16285) :=
  moveClause r 16285 (sparseMask 0x1bd01f702920294029807100712071407180918091a091c091e095c095e09750988098c098e09c209c409c60a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq909 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq1250 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  fourTest r.q 9 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_6_9_up r 1 h8 h9 h10 h11)
    (cut1_10_9_6p r h12 h13 h14)
    (cut6_9_z_10p r 1 h15 h16)
    (cut6_1_z_9p r 1 h17 h18 h19)
    (cut6_10_z_up r 1 6 h20 h21 h22)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)

theorem seed16286 (r : Model) : Yes (asgn r) (seeds 16286) :=
  moveClause r 16286 (sparseMask 0x1bd01f702aa02ae07d607d807da07de0918091a091c091e096609790988098a098e09ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1006 r) rfl
  let h11 := pos h (eq1008 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 9 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_7_9_up r 1 h8 h9 h10 h11)
    (cut1_10_9_7p r h12 h13 h14)
    (cut7_9_z_10p r 1 h15)
    (cut7_1_z_9p r 1 h16 h17)
    (cut7_10_z_up r 1 7 h18 h19)
    (cut10_9_z_up r 7 10)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed16287 (r : Model) : Yes (asgn r) (seeds 16287) :=
  moveClause r 16287 (sparseMask 0x1bd01f702c208860888088a088e0918091a091c091e097d0988098a098c09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1096 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 9 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10p r 9 h4 h5 h6 h7)
    (cut1_8_9_up r 1 h8 h9 h10 h11)
    (cut1_10_9_8p r h12 h13 h14)
    (cut8_9_z_10p r 1)
    (cut8_1_z_9p r 1 h15)
    (cut8_10_z_up r 1 8 h16)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)

theorem seed16288 (r : Model) : Yes (asgn r) (seeds 16288) :=
  moveClause r 16288 (sparseMask 0x8e00920096009a00a201bd02f602fc03020308030b0314090009040908090c09260928092a092c09740978097c09800984099409960998099a09d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq82 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq380 r) rfl
  let h22 := pos h (eq383 r) rfl
  let h23 := pos h (eq386 r) rfl
  let h24 := pos h (eq389 r) rfl
  let h25 := pos h (eq395 r) rfl
  let h26 := pos h (eq1211 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  fourTest r.q 9 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_0_9_up r 2 h8 h9 h10 h11 h12)
    (cut2_10_9_up r 0 h13 h14 h15 h16)
    (cut0_9_z_10p r 2 h17 h18 h19 h20)
    (cut0_2_z_9p r 2 h21 h22 h23 h24 h25)
    (cut0_10_z_up r 2 0 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 0 10)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)

theorem seed16289 (r : Model) : Yes (asgn r) (seeds 16289) :=
  moveClause r 16289 (sparseMask 0x1bd0218021a021c021e0222030b03260328032a032c03300918091a091c091e09260928092a092c0988098a098c098e0990099409960998099a0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq274 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1165 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1167 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq404 r) rfl
  let h22 := pos h (eq405 r) rfl
  let h23 := pos h (eq406 r) rfl
  let h24 := pos h (eq407 r) rfl
  let h25 := pos h (eq409 r) rfl
  let h26 := pos h (eq1221 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  fourTest r.q 9 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_1_9_up r 2 h8 h9 h10 h11 h12)
    (cut2_10_9_up r 1 h13 h14 h15 h16)
    (cut1_9_z_10p r 2 h17 h18 h19 h20)
    (cut1_2_z_9p r 2 h21 h22 h23 h24 h25)
    (cut1_10_z_up r 2 1 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_1_z_up r 1 2)

theorem seed16290 (r : Model) : Yes (asgn r) (seeds 16290) :=
  moveClause r 16290 (sparseMask 0x1bd030b0348034a034c034e03520450045204540456045a09260928092a092c093409360938093a099409960998099a09a009a209a409a609a80a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq558 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq421 r) rfl
  let h22 := pos h (eq422 r) rfl
  let h23 := pos h (eq423 r) rfl
  let h24 := pos h (eq424 r) rfl
  let h25 := pos h (eq426 r) rfl
  let h26 := pos h (eq1233 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  fourTest r.q 9 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_3_9_up r 2 h8 h9 h10 h11 h12)
    (cut2_10_9_up r 3 h13 h14 h15 h16)
    (cut3_9_z_10p r 2 h17 h18 h19 h20)
    (cut3_2_z_9p r 2 h21 h22 h23 h24 h25)
    (cut3_10_z_up r 2 3 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 3 10)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)

theorem seed16291 (r : Model) : Yes (asgn r) (seeds 16291) :=
  moveClause r 16291 (sparseMask 0x1bd030b036a036c036e037003740558055a055c055e056209260928092a092c0942094409460948099409960998099a09ac09ae09b009b209b40a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq690 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1187 r) rfl
  let h19 := pos h (eq1188 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq438 r) rfl
  let h22 := pos h (eq439 r) rfl
  let h23 := pos h (eq440 r) rfl
  let h24 := pos h (eq441 r) rfl
  let h25 := pos h (eq443 r) rfl
  let h26 := pos h (eq1239 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  fourTest r.q 9 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_4_9_up r 2 h8 h9 h10 h11 h12)
    (cut2_10_9_up r 4 h13 h14 h15 h16)
    (cut4_9_z_10p r 2 h17 h18 h19 h20)
    (cut4_2_z_9p r 2 h21 h22 h23 h24 h25)
    (cut4_10_z_up r 2 4 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 4 10)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)

theorem seed16292 (r : Model) : Yes (asgn r) (seeds 16292) :=
  moveClause r 16292 (sparseMask 0x1bd030b03860388038a038e064c064e0650065409260928092a092c095009520954097109960998099a09b809ba09bc09be0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq811 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq1193 r) rfl
  let h16 := pos h (eq1194 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq452 r) rfl
  let h19 := pos h (eq453 r) rfl
  let h20 := pos h (eq454 r) rfl
  let h21 := pos h (eq456 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 9 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_5_9_up r 2 h8 h9 h10 h11)
    (cut2_10_9_5p r h12 h13 h14)
    (cut5_9_z_10p r 2 h15 h16 h17)
    (cut5_2_z_9p r 2 h18 h19 h20 h21)
    (cut5_10_z_up r 2 5 h22 h23 h24 h25)
    (cut10_9_z_up r 5 10)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)

theorem seed16293 (r : Model) : Yes (asgn r) (seeds 16293) :=
  moveClause r 16293 (sparseMask 0x1bd030b03a003a203a607260728072a072e09260928092a092c095c095e097509940998099a09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq920 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq1250 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  fourTest r.q 9 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_6_9_up r 2 h8 h9 h10 h11)
    (cut2_10_9_6p r h12 h13 h14)
    (cut6_9_z_10p r 2 h15 h16)
    (cut6_2_z_9p r 2 h17 h18 h19)
    (cut6_10_z_up r 2 6 h20 h21 h22)
    (cut10_9_z_up r 6 10)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed16294 (r : Model) : Yes (asgn r) (seeds 16294) :=
  moveClause r 16294 (sparseMask 0x1bd030b03b803bc07ea07ec07ee07f209260928092a092c0966097909940996099a09ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1018 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 9 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_7_9_up r 2 h8 h9 h10 h11)
    (cut2_10_9_7p r h12 h13 h14)
    (cut7_9_z_10p r 2 h15)
    (cut7_2_z_9p r 2 h16 h17)
    (cut7_10_z_up r 2 7 h18 h19)
    (cut10_9_z_up r 7 10)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)

theorem seed16295 (r : Model) : Yes (asgn r) (seeds 16295) :=
  moveClause r 16295 (sparseMask 0x1bd030b03d00898089a089c08a009260928092a092c097d09940996099809d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1105 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 9 2 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut2_9_z_10p r 9 h4 h5 h6 h7)
    (cut2_8_9_up r 2 h8 h9 h10 h11)
    (cut2_10_9_8p r h12 h13 h14)
    (cut8_9_z_10p r 2)
    (cut8_2_z_9p r 2 h15)
    (cut8_10_z_up r 2 8 h16)
    (cut10_9_z_up r 8 10)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)

theorem seed16296 (r : Model) : Yes (asgn r) (seeds 16296) :=
  moveClause r 16296 (sparseMask 0xc800cc00d000d400dc01bd0404040a0410041604190422090009040908090c093409360938093a09740978097c0980098409a009a209a409a609e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq111 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq515 r) rfl
  let h22 := pos h (eq518 r) rfl
  let h23 := pos h (eq521 r) rfl
  let h24 := pos h (eq524 r) rfl
  let h25 := pos h (eq530 r) rfl
  let h26 := pos h (eq1211 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  fourTest r.q 9 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_0_9_up r 3 h8 h9 h10 h11 h12)
    (cut3_10_9_up r 0 h13 h14 h15 h16)
    (cut0_9_z_10p r 3 h17 h18 h19 h20)
    (cut0_3_z_9p r 3 h21 h22 h23 h24 h25)
    (cut0_10_z_up r 3 0 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 0 10)
    (cut10_3_z_up r 0 9)
    (cut10_0_z_up r 0 3)

theorem seed16297 (r : Model) : Yes (asgn r) (seeds 16297) :=
  moveClause r 16297 (sparseMask 0x1bd023a023c023e024002440419043404360438043a043e0918091a091c091e093409360938093a0988098a098c098e099009a009a209a409a60a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq291 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1165 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1167 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq539 r) rfl
  let h22 := pos h (eq540 r) rfl
  let h23 := pos h (eq541 r) rfl
  let h24 := pos h (eq542 r) rfl
  let h25 := pos h (eq544 r) rfl
  let h26 := pos h (eq1221 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  fourTest r.q 9 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_1_9_up r 3 h8 h9 h10 h11 h12)
    (cut3_10_9_up r 1 h13 h14 h15 h16)
    (cut1_9_z_10p r 3 h17 h18 h19 h20)
    (cut1_3_z_9p r 3 h21 h22 h23 h24 h25)
    (cut1_10_z_up r 3 1 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_1_z_up r 1 3)

theorem seed16298 (r : Model) : Yes (asgn r) (seeds 16298) :=
  moveClause r 16298 (sparseMask 0x1bd0348034a034c034e035204190450045204540456045a09260928092a092c093409360938093a099409960998099a099c09a009a209a409a60ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq426 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1172 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq553 r) rfl
  let h22 := pos h (eq554 r) rfl
  let h23 := pos h (eq555 r) rfl
  let h24 := pos h (eq556 r) rfl
  let h25 := pos h (eq558 r) rfl
  let h26 := pos h (eq1227 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  fourTest r.q 9 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_2_9_up r 3 h8 h9 h10 h11 h12)
    (cut3_10_9_up r 2 h13 h14 h15 h16)
    (cut2_9_z_10p r 3 h17 h18 h19 h20)
    (cut2_3_z_9p r 3 h21 h22 h23 h24 h25)
    (cut2_10_z_up r 3 2 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_2_z_up r 2 3)

theorem seed16299 (r : Model) : Yes (asgn r) (seeds 16299) :=
  moveClause r 16299 (sparseMask 0x1bd04190472047404760478047c057405760578057a057e093409360938093a094209440946094809a009a209a409a609ac09ae09b009b209b40adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq704 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq1186 r) rfl
  let h18 := pos h (eq1187 r) rfl
  let h19 := pos h (eq1188 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq570 r) rfl
  let h22 := pos h (eq571 r) rfl
  let h23 := pos h (eq572 r) rfl
  let h24 := pos h (eq573 r) rfl
  let h25 := pos h (eq575 r) rfl
  let h26 := pos h (eq1239 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  fourTest r.q 9 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_4_9_up r 3 h8 h9 h10 h11 h12)
    (cut3_10_9_up r 4 h13 h14 h15 h16)
    (cut4_9_z_10p r 3 h17 h18 h19 h20)
    (cut4_3_z_9p r 3 h21 h22 h23 h24 h25)
    (cut4_10_z_up r 3 4 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 4 10)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)

theorem seed16300 (r : Model) : Yes (asgn r) (seeds 16300) :=
  moveClause r 16300 (sparseMask 0x1bd0419048e049004920496066406660668066c093409360938093a095009520954097109a209a409a609b809ba09bc09be0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq823 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq1193 r) rfl
  let h16 := pos h (eq1194 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq584 r) rfl
  let h19 := pos h (eq585 r) rfl
  let h20 := pos h (eq586 r) rfl
  let h21 := pos h (eq588 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 9 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_5_9_up r 3 h8 h9 h10 h11)
    (cut3_10_9_5p r h12 h13 h14)
    (cut5_9_z_10p r 3 h15 h16 h17)
    (cut5_3_z_9p r 3 h18 h19 h20 h21)
    (cut5_10_z_up r 3 5 h22 h23 h24 h25)
    (cut10_9_z_up r 5 10)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)

theorem seed16301 (r : Model) : Yes (asgn r) (seeds 16301) :=
  moveClause r 16301 (sparseMask 0x1bd041904a804aa04ae073c073e07400744093409360938093a095c095e097509a009a409a609c209c409c60af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq927 r) rfl
  let h9 := pos h (eq928 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq931 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq1250 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  fourTest r.q 9 3 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_6_9_up r 3 h8 h9 h10 h11)
    (cut3_10_9_6p r h12 h13 h14)
    (cut6_9_z_10p r 3 h15 h16)
    (cut6_3_z_9p r 3 h17 h18 h19)
    (cut6_10_z_up r 3 6 h20 h21 h22)
    (cut10_9_z_up r 6 10)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)

theorem seed16302 (r : Model) : Yes (asgn r) (seeds 16302) :=
  moveClause r 16302 (sparseMask 0x1bd041904c004c407fe080008020806093409360938093a0966097909a009a209a609ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1028 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 9 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_7_9_up r 3 h8 h9 h10 h11)
    (cut3_10_9_7p r h12 h13 h14)
    (cut7_9_z_10p r 3 h15)
    (cut7_3_z_9p r 3 h16 h17)
    (cut7_10_z_up r 3 7 h18 h19)
    (cut10_9_z_up r 7 10)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)

theorem seed16303 (r : Model) : Yes (asgn r) (seeds 16303) :=
  moveClause r 16303 (sparseMask 0x1bd041904d808aa08ac08ae08b2093409360938093a097d09a009a209a409d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1114 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 9 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut3_9_z_10p r 9 h4 h5 h6 h7)
    (cut3_8_9_up r 3 h8 h9 h10 h11)
    (cut3_10_9_8p r h12 h13 h14)
    (cut8_9_z_10p r 3)
    (cut8_3_z_9p r 3 h15)
    (cut8_10_z_up r 3 8 h16)
    (cut10_9_z_up r 8 10)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)

theorem seed16304 (r : Model) : Yes (asgn r) (seeds 16304) :=
  moveClause r 16304 (sparseMask 0x1020106010a010e011601bd050c05120518051e0521052a090009040908090c094209440946094809740978097c0980098409ac09ae09b009b209fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq140 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1153 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq647 r) rfl
  let h22 := pos h (eq650 r) rfl
  let h23 := pos h (eq653 r) rfl
  let h24 := pos h (eq656 r) rfl
  let h25 := pos h (eq662 r) rfl
  let h26 := pos h (eq1211 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  fourTest r.q 9 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_0_10_up r 4)
    (cut9_10_z_up r 10 0)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_0_9_up r 4 h8 h9 h10 h11 h12)
    (cut4_10_9_up r 0 h13 h14 h15 h16)
    (cut0_9_z_10p r 4 h17 h18 h19 h20)
    (cut0_4_z_9p r 4 h21 h22 h23 h24 h25)
    (cut0_10_z_up r 4 0 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 0 10)
    (cut10_4_z_up r 0 9)
    (cut10_0_z_up r 0 4)

theorem seed16305 (r : Model) : Yes (asgn r) (seeds 16305) :=
  moveClause r 16305 (sparseMask 0x1bd025c025e0260026202660521053c053e0540054205460918091a091c091e09420944094609480988098a098c098e099009ac09ae09b009b20a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq304 r) rfl
  let h10 := pos h (eq305 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq308 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1165 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1167 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq671 r) rfl
  let h22 := pos h (eq672 r) rfl
  let h23 := pos h (eq673 r) rfl
  let h24 := pos h (eq674 r) rfl
  let h25 := pos h (eq676 r) rfl
  let h26 := pos h (eq1221 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  fourTest r.q 9 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_1_9_up r 4 h8 h9 h10 h11 h12)
    (cut4_10_9_up r 1 h13 h14 h15 h16)
    (cut1_9_z_10p r 4 h17 h18 h19 h20)
    (cut1_4_z_9p r 4 h21 h22 h23 h24 h25)
    (cut1_10_z_up r 4 1 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut10_1_z_up r 1 4)

theorem seed16306 (r : Model) : Yes (asgn r) (seeds 16306) :=
  moveClause r 16306 (sparseMask 0x1bd036a036c036e0370037405210558055a055c055e056209260928092a092c0942094409460948099409960998099a099c09ac09ae09b009b20ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq440 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq443 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1172 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq685 r) rfl
  let h22 := pos h (eq686 r) rfl
  let h23 := pos h (eq687 r) rfl
  let h24 := pos h (eq688 r) rfl
  let h25 := pos h (eq690 r) rfl
  let h26 := pos h (eq1227 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  fourTest r.q 9 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_2_9_up r 4 h8 h9 h10 h11 h12)
    (cut4_10_9_up r 2 h13 h14 h15 h16)
    (cut2_9_z_10p r 4 h17 h18 h19 h20)
    (cut2_4_z_9p r 4 h21 h22 h23 h24 h25)
    (cut2_10_z_up r 4 2 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_2_z_up r 2 4)

theorem seed16307 (r : Model) : Yes (asgn r) (seeds 16307) :=
  moveClause r 16307 (sparseMask 0x1bd0472047404760478047c0521057405760578057a057e093409360938093a094209440946094809a009a209a409a609a809ac09ae09b009b20b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq573 r) rfl
  let h12 := pos h (eq575 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq1179 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq699 r) rfl
  let h22 := pos h (eq700 r) rfl
  let h23 := pos h (eq701 r) rfl
  let h24 := pos h (eq702 r) rfl
  let h25 := pos h (eq704 r) rfl
  let h26 := pos h (eq1233 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  fourTest r.q 9 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_3_9_up r 4 h8 h9 h10 h11 h12)
    (cut4_10_9_up r 3 h13 h14 h15 h16)
    (cut3_9_z_10p r 4 h17 h18 h19 h20)
    (cut3_4_z_9p r 4 h21 h22 h23 h24 h25)
    (cut3_10_z_up r 4 3 h26 h27 h28 h29 h30)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_3_z_up r 3 4)

theorem seed16308 (r : Model) : Yes (asgn r) (seeds 16308) :=
  moveClause r 16308 (sparseMask 0x1bd05210590059205940598067c067e068006840942094409460948095009520954097109ae09b009b209b809ba09bc09be0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq831 r) rfl
  let h9 := pos h (eq832 r) rfl
  let h10 := pos h (eq833 r) rfl
  let h11 := pos h (eq835 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq1193 r) rfl
  let h16 := pos h (eq1194 r) rfl
  let h17 := pos h (eq1195 r) rfl
  let h18 := pos h (eq713 r) rfl
  let h19 := pos h (eq714 r) rfl
  let h20 := pos h (eq715 r) rfl
  let h21 := pos h (eq717 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  fourTest r.q 9 4 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_5_10_up r 4)
    (cut9_10_z_up r 10 5)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_5_9_up r 4 h8 h9 h10 h11)
    (cut4_10_9_5p r h12 h13 h14)
    (cut5_9_z_10p r 4 h15 h16 h17)
    (cut5_4_z_9p r 4 h18 h19 h20 h21)
    (cut5_10_z_up r 4 5 h22 h23 h24 h25)
    (cut10_9_z_up r 5 10)
    (cut10_4_z_up r 5 9)
    (cut10_5_z_up r 5 4)

theorem seed16309 (r : Model) : Yes (asgn r) (seeds 16309) :=
  moveClause r 16309 (sparseMask 0x1bd052105aa05ac05b0075207540756075a0942094409460948095c095e097509ac09b009b209c209c409c60b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq942 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq1250 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  fourTest r.q 9 4 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_6_9_up r 4 h8 h9 h10 h11)
    (cut4_10_9_6p r h12 h13 h14)
    (cut6_9_z_10p r 4 h15 h16)
    (cut6_4_z_9p r 4 h17 h18 h19)
    (cut6_10_z_up r 4 6 h20 h21 h22)
    (cut10_9_z_up r 6 10)
    (cut10_4_z_up r 6 9)
    (cut10_6_z_up r 6 4)

theorem seed16310 (r : Model) : Yes (asgn r) (seeds 16310) :=
  moveClause r 16310 (sparseMask 0x1bd052105c205c6081208140816081a09420944094609480966097909ac09ae09b209ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1038 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  fourTest r.q 9 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_7_9_up r 4 h8 h9 h10 h11)
    (cut4_10_9_7p r h12 h13 h14)
    (cut7_9_z_10p r 4 h15)
    (cut7_4_z_9p r 4 h16 h17)
    (cut7_10_z_up r 4 7 h18 h19)
    (cut10_9_z_up r 7 10)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed16311 (r : Model) : Yes (asgn r) (seeds 16311) :=
  moveClause r 16311 (sparseMask 0x1bd052105da08bc08be08c008c40942094409460948097d09ac09ae09b009d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1123 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 9 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut4_9_z_10p r 9 h4 h5 h6 h7)
    (cut4_8_9_up r 4 h8 h9 h10 h11)
    (cut4_10_9_8p r h12 h13 h14)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h15)
    (cut8_10_z_up r 4 8 h16)
    (cut10_9_z_up r 8 10)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed16312 (r : Model) : Yes (asgn r) (seeds 16312) :=
  moveClause r 16312 (sparseMask 0x3301340138013c014401bd060c06120618061b062409040908090c0950095209540978097c0980098409b809ba09bc0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq163 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq1155 r) rfl
  let h15 := pos h (eq1157 r) rfl
  let h16 := pos h (eq1159 r) rfl
  let h17 := pos h (eq775 r) rfl
  let h18 := pos h (eq778 r) rfl
  let h19 := pos h (eq781 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq1213 r) rfl
  let h22 := pos h (eq1215 r) rfl
  let h23 := pos h (eq1217 r) rfl
  let h24 := pos h (eq1219 r) rfl
  fourTest r.q 9 5 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_0_10_up r 5)
    (cut9_10_z_up r 10 0)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_0_9_up r 5 h7 h8 h9 h10)
    (cut5_10_9_up r 0 h11 h12 h13)
    (cut0_9_5_10p r h14 h15 h16)
    (cut0_5_z_9p r 5 h17 h18 h19 h20)
    (cut0_10_5_up r 0 h21 h22 h23 h24)
    (cut10_9_z_up r 0 10)
    (cut10_5_z_up r 0 9)
    (cut10_0_z_up r 0 5)

theorem seed16313 (r : Model) : Yes (asgn r) (seeds 16313) :=
  moveClause r 16313 (sparseMask 0x1bd01df0278027a027c0280061b063406360638063c091a091c091e095009520954098a098c098e099009b809ba09bc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq317 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq321 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq795 r) rfl
  let h18 := pos h (eq796 r) rfl
  let h19 := pos h (eq797 r) rfl
  let h20 := pos h (eq799 r) rfl
  let h21 := pos h (eq1222 r) rfl
  let h22 := pos h (eq1223 r) rfl
  let h23 := pos h (eq1224 r) rfl
  let h24 := pos h (eq1225 r) rfl
  fourTest r.q 9 5 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_1_10_up r 5)
    (cut9_10_z_up r 10 1)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_1_9_up r 5 h7 h8 h9 h10)
    (cut5_10_9_up r 1 h11 h12 h13)
    (cut1_9_5_10p r h14 h15 h16)
    (cut1_5_z_9p r 5 h17 h18 h19 h20)
    (cut1_10_5_up r 1 h21 h22 h23 h24)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_1_z_up r 1 5)

theorem seed16314 (r : Model) : Yes (asgn r) (seeds 16314) :=
  moveClause r 16314 (sparseMask 0x1bd02f303860388038a038e061b064c064e065006540928092a092c09500952095409960998099a099c09b809ba09bc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq452 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq456 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1175 r) rfl
  let h17 := pos h (eq807 r) rfl
  let h18 := pos h (eq808 r) rfl
  let h19 := pos h (eq809 r) rfl
  let h20 := pos h (eq811 r) rfl
  let h21 := pos h (eq1228 r) rfl
  let h22 := pos h (eq1229 r) rfl
  let h23 := pos h (eq1230 r) rfl
  let h24 := pos h (eq1231 r) rfl
  fourTest r.q 9 5 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_2_9_up r 5 h7 h8 h9 h10)
    (cut5_10_9_up r 2 h11 h12 h13)
    (cut2_9_5_10p r h14 h15 h16)
    (cut2_5_z_9p r 5 h17 h18 h19 h20)
    (cut2_10_5_up r 2 h21 h22 h23 h24)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_2_z_up r 2 5)

theorem seed16315 (r : Model) : Yes (asgn r) (seeds 16315) :=
  moveClause r 16315 (sparseMask 0x1bd0401048e049004920496061b066406660668066c09360938093a09500952095409a209a409a609a809b809ba09bc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq588 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq819 r) rfl
  let h18 := pos h (eq820 r) rfl
  let h19 := pos h (eq821 r) rfl
  let h20 := pos h (eq823 r) rfl
  let h21 := pos h (eq1234 r) rfl
  let h22 := pos h (eq1235 r) rfl
  let h23 := pos h (eq1236 r) rfl
  let h24 := pos h (eq1237 r) rfl
  fourTest r.q 9 5 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_3_9_up r 5 h7 h8 h9 h10)
    (cut5_10_9_up r 3 h11 h12 h13)
    (cut3_9_5_10p r h14 h15 h16)
    (cut3_5_z_9p r 5 h17 h18 h19 h20)
    (cut3_10_5_up r 3 h21 h22 h23 h24)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut10_3_z_up r 3 5)

theorem seed16316 (r : Model) : Yes (asgn r) (seeds 16316) :=
  moveClause r 16316 (sparseMask 0x1bd05090590059205940598061b067c067e0680068409440946094809500952095409ae09b009b209b409b809ba09bc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq717 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1189 r) rfl
  let h17 := pos h (eq831 r) rfl
  let h18 := pos h (eq832 r) rfl
  let h19 := pos h (eq833 r) rfl
  let h20 := pos h (eq835 r) rfl
  let h21 := pos h (eq1240 r) rfl
  let h22 := pos h (eq1241 r) rfl
  let h23 := pos h (eq1242 r) rfl
  let h24 := pos h (eq1243 r) rfl
  fourTest r.q 9 5 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_4_9_up r 5 h7 h8 h9 h10)
    (cut5_10_9_up r 4 h11 h12 h13)
    (cut4_9_5_10p r h14 h15 h16)
    (cut4_5_z_9p r 5 h17 h18 h19 h20)
    (cut4_10_5_up r 4 h21 h22 h23 h24)
    (cut10_9_z_up r 4 10)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)

theorem seed16317 (r : Model) : Yes (asgn r) (seeds 16317) :=
  moveClause r 16317 (sparseMask 0x1bd061b06aa06ae07b108260828082c0950095209540966097909b809bc09ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq1044 r) rfl
  let h8 := pos h (eq1045 r) rfl
  let h9 := pos h (eq1047 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1247 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq854 r) rfl
  let h14 := pos h (eq856 r) rfl
  let h15 := pos h (eq1254 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fourTest r.q 9 5 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_7_9_up r 5 h7 h8 h9)
    (cut5_10_9_7p r h10 h11)
    (cut7_9_z_10p r 5 h12)
    (cut7_5_z_9p r 5 h13 h14)
    (cut7_10_z_up r 5 7 h15 h16)
    (cut10_9_z_up r 7 10)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed16318 (r : Model) : Yes (asgn r) (seeds 16318) :=
  moveClause r 16318 (sparseMask 0x1bd061b06c0086508ce08d008d4095009520954097d09b809ba09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq1257 r) rfl
  fourTest r.q 9 5 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)
    (cut5_9_z_10p r 9 h4 h5 h6)
    (cut5_8_9_up r 5 h7 h8 h9)
    (cut5_10_9_8p r h10 h11)
    (cut8_9_z_10p r 5)
    (cut8_5_z_9p r 5 h12)
    (cut8_10_z_up r 5 8 h13)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)

theorem seed16319 (r : Model) : Yes (asgn r) (seeds 16319) :=
  moveClause r 16319 (sparseMask 0x3d01600164016c01bd06ea06f006f606f9070209000908090c095c095e0974097c0980098409c209c40ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq177 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq183 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1153 r) rfl
  let h12 := pos h (eq1157 r) rfl
  let h13 := pos h (eq1159 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq889 r) rfl
  let h16 := pos h (eq892 r) rfl
  let h17 := pos h (eq898 r) rfl
  let h18 := pos h (eq1211 r) rfl
  let h19 := pos h (eq1215 r) rfl
  let h20 := pos h (eq1217 r) rfl
  let h21 := pos h (eq1219 r) rfl
  fourTest r.q 9 6 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_0_9_up r 6 h6 h7 h8)
    (cut6_10_9_up r 0 h9 h10)
    (cut0_9_6_10p r h11 h12 h13)
    (cut0_6_z_9p r 6 h14 h15 h16 h17)
    (cut0_10_6_up r 0 h18 h19 h20 h21)
    (cut10_9_z_up r 0 10)
    (cut10_6_z_up r 0 9)
    (cut10_0_z_up r 0 6)

end ElevenFiveSAT
