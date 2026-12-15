import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16320 (r : Model) : Yes (asgn r) (seeds 16320) :=
  moveClause r 16320 (sparseMask 0x1bd01e502920294029806f907100712071407180918091c091e095c095e0988098c098e099009c209c40a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq330 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq333 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq909 r) rfl
  let h18 := pos h (eq1221 r) rfl
  let h19 := pos h (eq1223 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  fourTest r.q 9 6 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_1_9_up r 6 h6 h7 h8)
    (cut6_10_9_up r 1 h9 h10)
    (cut1_9_6_10p r h11 h12 h13)
    (cut1_6_z_9p r 6 h14 h15 h16 h17)
    (cut1_10_6_up r 1 h18 h19 h20 h21)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_1_z_up r 1 6)

theorem seed16321 (r : Model) : Yes (asgn r) (seeds 16321) :=
  moveClause r 16321 (sparseMask 0x1bd02f903a003a203a606f907260728072a072e0926092a092c095c095e09940998099a099c09c209c40ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq465 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq468 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq920 r) rfl
  let h18 := pos h (eq1227 r) rfl
  let h19 := pos h (eq1229 r) rfl
  let h20 := pos h (eq1230 r) rfl
  let h21 := pos h (eq1231 r) rfl
  fourTest r.q 9 6 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_2_9_up r 6 h6 h7 h8)
    (cut6_10_9_up r 2 h9 h10)
    (cut2_9_6_10p r h11 h12 h13)
    (cut2_6_z_9p r 6 h14 h15 h16 h17)
    (cut2_10_6_up r 2 h18 h19 h20 h21)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_2_z_up r 2 6)

theorem seed16322 (r : Model) : Yes (asgn r) (seeds 16322) :=
  moveClause r 16322 (sparseMask 0x1bd040704a804aa04ae06f9073c073e0740074409340938093a095c095e09a009a409a609a809c209c40b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq597 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq600 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1181 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq931 r) rfl
  let h18 := pos h (eq1233 r) rfl
  let h19 := pos h (eq1235 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  fourTest r.q 9 6 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_3_9_up r 6 h6 h7 h8)
    (cut6_10_9_up r 3 h9 h10)
    (cut3_9_6_10p r h11 h12 h13)
    (cut3_6_z_9p r 6 h14 h15 h16 h17)
    (cut3_10_6_up r 3 h18 h19 h20 h21)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)

theorem seed16323 (r : Model) : Yes (asgn r) (seeds 16323) :=
  moveClause r 16323 (sparseMask 0x1bd060906940696069a06f90768076a076e09520954095c095e097109ba09bc09be09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq843 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq846 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq949 r) rfl
  let h14 := pos h (eq950 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq1246 r) rfl
  let h17 := pos h (eq1247 r) rfl
  let h18 := pos h (eq1248 r) rfl
  fourTest r.q 9 6 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_5_9_up r 6 h6 h7 h8)
    (cut6_10_9_up r 5 h9 h10)
    (cut5_9_6_10p r h11 h12)
    (cut5_6_z_9p r 6 h13 h14 h15)
    (cut5_10_6_up r 5 h16 h17 h18)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_5_z_up r 5 6)

theorem seed16324 (r : Model) : Yes (asgn r) (seeds 16324) :=
  moveClause r 16324 (sparseMask 0x1bd06f9077c078007b50838083c095c095e0966097909c409ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq1053 r) rfl
  let h7 := pos h (eq1055 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1204 r) rfl
  let h10 := pos h (eq959 r) rfl
  let h11 := pos h (eq961 r) rfl
  let h12 := pos h (eq1254 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fourTest r.q 9 6 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut9_10_z_up r 10 7)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_7_9_up r 6 h6 h7)
    (cut6_10_9_7p r h8)
    (cut7_9_z_10p r 6 h9)
    (cut7_6_z_9p r 6 h10 h11)
    (cut7_10_z_up r 6 7 h12 h13)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed16325 (r : Model) : Yes (asgn r) (seeds 16325) :=
  moveClause r 16325 (sparseMask 0x1bd06f90790086908de08e2095c095e097d09c209d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1199 r) rfl
  let h5 := pos h (eq1200 r) rfl
  let h6 := pos h (eq1136 r) rfl
  let h7 := pos h (eq1138 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq969 r) rfl
  let h10 := pos h (eq1257 r) rfl
  fourTest r.q 9 6 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)
    (cut6_9_z_10p r 9 h4 h5)
    (cut6_8_9_up r 6 h6 h7)
    (cut6_10_9_8p r h8)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h9)
    (cut8_10_z_up r 6 8 h10)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)

theorem seed16326 (r : Model) : Yes (asgn r) (seeds 16326) :=
  moveClause r 16326 (sparseMask 0x470186018e01bd07b407b807be07c107ca09000904090c0966097409780980098409ca0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq196 r) rfl
  let h6 := pos h (eq200 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1153 r) rfl
  let h9 := pos h (eq1155 r) rfl
  let h10 := pos h (eq1159 r) rfl
  let h11 := pos h (eq987 r) rfl
  let h12 := pos h (eq989 r) rfl
  let h13 := pos h (eq992 r) rfl
  let h14 := pos h (eq998 r) rfl
  let h15 := pos h (eq1211 r) rfl
  let h16 := pos h (eq1213 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  fourTest r.q 9 7 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_0_10_up r 7)
    (cut9_10_z_up r 10 0)
    (cut7_9_z_10p r 9 h4)
    (cut7_0_9_up r 7 h5 h6)
    (cut7_10_9_up r 0 h7)
    (cut0_9_7_10p r h8 h9 h10)
    (cut0_7_z_9p r 7 h11 h12 h13 h14)
    (cut0_10_7_up r 0 h15 h16 h17 h18)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut10_0_z_up r 0 7)

theorem seed16327 (r : Model) : Yes (asgn r) (seeds 16327) :=
  moveClause r 16327 (sparseMask 0x1bd01eb02aa02ae07c107d607d807da07de0918091a091e09660988098a098e099009ca0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq342 r) rfl
  let h6 := pos h (eq344 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1166 r) rfl
  let h10 := pos h (eq1168 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1006 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq1221 r) rfl
  let h16 := pos h (eq1222 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  fourTest r.q 9 7 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut7_9_z_10p r 9 h4)
    (cut7_1_9_up r 7 h5 h6)
    (cut7_10_9_up r 1 h7)
    (cut1_9_7_10p r h8 h9 h10)
    (cut1_7_z_9p r 7 h11 h12 h13 h14)
    (cut1_10_7_up r 1 h15 h16 h17 h18)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_1_z_up r 1 7)

theorem seed16328 (r : Model) : Yes (asgn r) (seeds 16328) :=
  moveClause r 16328 (sparseMask 0x1bd02ff03b803bc07c107ea07ec07ee07f209260928092c096609940996099a099c09ca0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq477 r) rfl
  let h6 := pos h (eq479 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq1227 r) rfl
  let h16 := pos h (eq1228 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  fourTest r.q 9 7 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut7_9_z_10p r 9 h4)
    (cut7_2_9_up r 7 h5 h6)
    (cut7_10_9_up r 2 h7)
    (cut2_9_7_10p r h8 h9 h10)
    (cut2_7_z_9p r 7 h11 h12 h13 h14)
    (cut2_10_7_up r 2 h15 h16 h17 h18)
    (cut10_9_z_up r 2 10)
    (cut10_7_z_up r 2 9)
    (cut10_2_z_up r 2 7)

theorem seed16329 (r : Model) : Yes (asgn r) (seeds 16329) :=
  moveClause r 16329 (sparseMask 0x1bd040d04c004c407c107fe08000802080609340936093a096609a009a209a609a809ca0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq609 r) rfl
  let h6 := pos h (eq611 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq1233 r) rfl
  let h16 := pos h (eq1234 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  fourTest r.q 9 7 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut7_9_z_10p r 9 h4)
    (cut7_3_9_up r 7 h5 h6)
    (cut7_10_9_up r 3 h7)
    (cut3_9_7_10p r h8 h9 h10)
    (cut3_7_z_9p r 7 h11 h12 h13 h14)
    (cut3_10_7_up r 3 h15 h16 h17 h18)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)

theorem seed16330 (r : Model) : Yes (asgn r) (seeds 16330) :=
  moveClause r 16330 (sparseMask 0x1bd051505c205c607c1081208140816081a094209440948096609ac09ae09b209b409ca0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq738 r) rfl
  let h6 := pos h (eq740 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1189 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq1239 r) rfl
  let h16 := pos h (eq1240 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  fourTest r.q 9 7 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)
    (cut7_9_z_10p r 9 h4)
    (cut7_4_9_up r 7 h5 h6)
    (cut7_10_9_up r 4 h7)
    (cut4_9_7_10p r h8 h9 h10)
    (cut4_7_z_9p r 7 h11 h12 h13 h14)
    (cut4_10_7_up r 4 h15 h16 h17 h18)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed16331 (r : Model) : Yes (asgn r) (seeds 16331) :=
  moveClause r 16331 (sparseMask 0x1bd060f06aa06ae07c108260828082c095009540966097109b809bc09be09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq854 r) rfl
  let h6 := pos h (eq856 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq1245 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  fourTest r.q 9 7 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)
    (cut7_9_z_10p r 9 h4)
    (cut7_5_9_up r 7 h5 h6)
    (cut7_10_9_up r 5 h7)
    (cut5_9_7_10p r h8 h9)
    (cut5_7_z_9p r 7 h10 h11 h12)
    (cut5_10_7_up r 5 h13 h14 h15)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_5_z_up r 5 7)

theorem seed16332 (r : Model) : Yes (asgn r) (seeds 16332) :=
  moveClause r 16332 (sparseMask 0x1bd06ed077c078007c10838083c095e0966097509c409c609ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq959 r) rfl
  let h6 := pos h (eq961 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  fourTest r.q 9 7 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)
    (cut7_9_z_10p r 9 h4)
    (cut7_6_9_up r 7 h5 h6)
    (cut7_10_9_up r 6 h7)
    (cut6_9_7_10p r h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut6_10_7_up r 6 h11 h12)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)

theorem seed16333 (r : Model) : Yes (asgn r) (seeds 16333) :=
  moveClause r 16333 (sparseMask 0x1bd07c1084a086d08ee0966097d09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq1144 r) rfl
  let h6 := pos h (eq1062 r) rfl
  let h7 := pos h (eq1257 r) rfl
  fourTest r.q 9 7 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)
    (cut7_9_z_10p r 9 h4)
    (cut7_8_9_up r 7 h5)
    (cut7_10_9_8p r )
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h6)
    (cut8_10_z_up r 7 8 h7)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed16334 (r : Model) : Yes (asgn r) (seeds 16334) :=
  moveClause r 16334 (sparseMask 0x5101aa01bd0868086c08700873087c09000904090809740978097c09840ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq1153 r) rfl
  let h6 := pos h (eq1155 r) rfl
  let h7 := pos h (eq1157 r) rfl
  let h8 := pos h (eq1077 r) rfl
  let h9 := pos h (eq1079 r) rfl
  let h10 := pos h (eq1081 r) rfl
  let h11 := pos h (eq1087 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1215 r) rfl
  let h15 := pos h (eq1219 r) rfl
  fourTest r.q 9 8 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_0_10_up r 8)
    (cut9_10_z_up r 10 0)
    (cut8_9_z_10p r 9)
    (cut8_0_9_up r 8 h4)
    (cut8_10_9_up r 0)
    (cut0_9_8_10p r h5 h6 h7)
    (cut0_8_z_9p r 8 h8 h9 h10 h11)
    (cut0_10_8_up r 0 h12 h13 h14 h15)
    (cut10_9_z_up r 0 10)
    (cut10_8_z_up r 0 9)
    (cut10_0_z_up r 0 8)

theorem seed16335 (r : Model) : Yes (asgn r) (seeds 16335) :=
  moveClause r 16335 (sparseMask 0x1bd01f102c2087308860888088a088e0918091a091c0988098a098c09900a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq354 r) rfl
  let h5 := pos h (eq1165 r) rfl
  let h6 := pos h (eq1166 r) rfl
  let h7 := pos h (eq1167 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1096 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1225 r) rfl
  fourTest r.q 9 8 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h4)
    (cut8_10_9_up r 1)
    (cut1_9_8_10p r h5 h6 h7)
    (cut1_8_z_9p r 8 h8 h9 h10 h11)
    (cut1_10_8_up r 1 h12 h13 h14 h15)
    (cut10_9_z_up r 1 10)
    (cut10_8_z_up r 1 9)
    (cut10_1_z_up r 1 8)

theorem seed16336 (r : Model) : Yes (asgn r) (seeds 16336) :=
  moveClause r 16336 (sparseMask 0x1bd030503d008730898089a089c08a009260928092a099409960998099c0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq489 r) rfl
  let h5 := pos h (eq1172 r) rfl
  let h6 := pos h (eq1173 r) rfl
  let h7 := pos h (eq1174 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1105 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1231 r) rfl
  fourTest r.q 9 8 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h4)
    (cut8_10_9_up r 2)
    (cut2_9_8_10p r h5 h6 h7)
    (cut2_8_z_9p r 8 h8 h9 h10 h11)
    (cut2_10_8_up r 2 h12 h13 h14 h15)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_2_z_up r 2 8)

theorem seed16337 (r : Model) : Yes (asgn r) (seeds 16337) :=
  moveClause r 16337 (sparseMask 0x1bd041304d8087308aa08ac08ae08b209340936093809a009a209a409a80b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq621 r) rfl
  let h5 := pos h (eq1179 r) rfl
  let h6 := pos h (eq1180 r) rfl
  let h7 := pos h (eq1181 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1114 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1237 r) rfl
  fourTest r.q 9 8 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h4)
    (cut8_10_9_up r 3)
    (cut3_9_8_10p r h5 h6 h7)
    (cut3_8_z_9p r 8 h8 h9 h10 h11)
    (cut3_10_8_up r 3 h12 h13 h14 h15)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_3_z_up r 3 8)

theorem seed16338 (r : Model) : Yes (asgn r) (seeds 16338) :=
  moveClause r 16338 (sparseMask 0x1bd061506c0087308ce08d008d409500952097109b809ba09be) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq865 r) rfl
  let h5 := pos h (eq1193 r) rfl
  let h6 := pos h (eq1194 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1131 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1248 r) rfl
  fourTest r.q 9 8 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h4)
    (cut8_10_9_up r 5)
    (cut5_9_8_10p r h5 h6)
    (cut5_8_z_9p r 8 h7 h8 h9)
    (cut5_10_8_up r 5 h10 h11 h12)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed16339 (r : Model) : Yes (asgn r) (seeds 16339) :=
  moveClause r 16339 (sparseMask 0x1bd06f30790087308de08e2095c097509c209c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq969 r) rfl
  let h5 := pos h (eq1199 r) rfl
  let h6 := pos h (eq1136 r) rfl
  let h7 := pos h (eq1138 r) rfl
  let h8 := pos h (eq1250 r) rfl
  let h9 := pos h (eq1252 r) rfl
  fourTest r.q 9 8 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)
    (cut8_9_z_10p r 9)
    (cut8_6_9_up r 8 h4)
    (cut8_10_9_up r 6)
    (cut6_9_8_10p r h5)
    (cut6_8_z_9p r 8 h6 h7)
    (cut6_10_8_up r 6 h8 h9)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed16340 (r : Model) : Yes (asgn r) (seeds 16340) :=
  moveClause r 16340 (sparseMask 0x1bd07bb084a087308ee097909cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1062 r) rfl
  let h5 := pos h (eq1144 r) rfl
  let h6 := pos h (eq1255 r) rfl
  fourTest r.q 9 8 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h4)
    (cut8_10_9_up r 7)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h5)
    (cut7_10_8_up r 7 h6)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

end ElevenFiveSAT
