import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29280 (r : Model) : Yes (asgn r) (seeds 29280) :=
  moveClause r 29280 (sparseMask 0x97018703bc03d103e206c106d0084a0856086d08ee08f608fd09570969096e0a8b317731a131a53357337d337f356f383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7139 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 8 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_9_up r 7 h22)
    (cut7_2_9_8p r h17)
    (cut7_5_9_us r 2 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut8_7_z_9p r 7 h20)
    (cut8_2_z_us r 7 8 h16)
    (cut8_5_z_us r 7 2 h15)
    (cut8_9_z_up r 7 5 h24)
    (cut2_7_8_9s r h5)
    (cut2_8_z_7s r 8 h12)
    (cut2_5_8_us r 2 h11)
    (cut2_9_8_5s r h6)
    (cut5_7_z_9s r 2 h8)
    (cut5_8_z_7s r 2 h9)
    (cut5_2_z_8s r 2 h10)
    (cut5_9_z_us r 2 5 h14)
    (cut9_7_z_up r 5 9 h21)
    (cut9_8_z_up r 5 7 h23)
    (cut9_2_z_up r 5 8 h18)
    (cut9_5_z_up r 5 2 h19)

theorem seed29281 (r : Model) : Yes (asgn r) (seeds 29281) :=
  moveClause r 29281 (sparseMask 0x97018b03ba03d106c10848086d08ec097109bf09cd09d00a8b317731a131a533573391339335713853) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7140 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h19)
    (cut7_2_10_8p r h17)
    (cut7_5_10_us r 2 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut8_7_z_10p r 7 h18)
    (cut8_2_z_us r 7 8 h16)
    (cut8_5_z_us r 7 2 h15)
    (cut8_10_z_up r 7 5 h20)
    (cut2_7_8_10s r h5)
    (cut2_8_z_7s r 8 h12)
    (cut2_5_8_us r 2 h11)
    (cut2_10_8_5s r h6)
    (cut5_7_z_10s r 2 h8)
    (cut5_8_z_7s r 2 h9)
    (cut5_2_z_8s r 2 h10)
    (cut5_10_z_us r 2 5 h14)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed29282 (r : Model) : Yes (asgn r) (seeds 29282) :=
  moveClause r 29282 (sparseMask 0x97018b03ba03d107910848086d08ec097509c709cd09d00a97317731a931ad33df3407340936713853) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h19)
    (cut7_2_10_8p r h17)
    (cut7_6_10_us r 2 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut8_7_z_10p r 7 h18)
    (cut8_2_z_us r 7 8 h16)
    (cut8_6_z_us r 7 2 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut2_7_8_10s r h5)
    (cut2_8_z_7s r 8 h12)
    (cut2_6_8_us r 2 h11)
    (cut2_10_8_6s r h6)
    (cut6_7_z_10s r 2 h8)
    (cut6_8_z_7s r 2 h9)
    (cut6_2_z_8s r 2 h10)
    (cut6_10_z_us r 2 6 h14)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed29283 (r : Model) : Yes (asgn r) (seeds 29283) :=
  moveClause r 29283 (sparseMask 0x97018b03ba03d103e20848086d08ec08f60966096e098109ca0aaf317731bd38413853) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6631 r) rfl
  let h9 := neg h (eq490 r) rfl
  let h10 := pos h (eq478 r) rfl
  let h11 := pos h (eq498 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 8 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h13)
    (cut7_2_10_8p r h10)
    (cut7_9_10_up r 2 h15)
    (cut7_10_z_9p r 10 h17)
    (cut8_7_z_10p r 7 h12)
    (cut8_2_z_us r 7 8 h9)
    (cut8_9_z_up r 7 2 h16)
    (cut8_10_z_9p r 7)
    (cut2_7_8_10s r h5)
    (cut2_8_z_7s r 8 h8)
    (cut2_9_8_us r 2 h7)
    (cut2_10_8_9s r h6)
    (cut9_7_z_10p r 2)
    (cut9_8_z_up r 2 7 h14)
    (cut9_2_z_up r 2 8 h11)
    (cut9_10_z_up r 2 9)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)

theorem seed29284 (r : Model) : Yes (asgn r) (seeds 29284) :=
  moveClause r 29284 (sparseMask 0x97018703bc03d1084a086d08ee090f096609ca09d00ab3317731c5383f3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6631 r) rfl
  let h9 := neg h (eq490 r) rfl
  let h10 := pos h (eq479 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_8_9_up r 7 h12)
    (cut7_2_9_8p r h10)
    (cut7_10_9_up r 2 h14)
    (cut7_9_z_10p r 9 h13)
    (cut8_7_z_9p r 7 h11)
    (cut8_2_z_us r 7 8 h9)
    (cut8_10_z_up r 7 2 h15)
    (cut8_9_z_10p r 7)
    (cut2_7_8_9s r h6)
    (cut2_8_z_7s r 8 h8)
    (cut2_10_8_us r 2 h7)
    (cut2_9_8_10s r h5)
    (cut10_7_z_up r 2 9)
    (cut10_8_z_up r 2 7)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed29285 (r : Model) : Yes (asgn r) (seeds 29285) :=
  moveClause r 29285 (sparseMask 0x3d0161018701ab01c007800791079e083c084a0856086d08ee08f60969096e0c8d3133313b313f318333df33e133e933f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6948 r) rfl
  let h6 := neg h (eq6944 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 8 6 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_9_up r 7 h22)
    (cut7_6_9_8p r h17)
    (cut7_0_9_us r 6 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut8_7_z_9p r 7 h20)
    (cut8_6_z_us r 7 8 h14)
    (cut8_0_z_us r 7 6 h15)
    (cut8_9_z_up r 7 0 h24)
    (cut6_7_8_9p r h19)
    (cut6_8_z_7s r 8 h8)
    (cut6_0_8_us r 6 h11)
    (cut6_9_8_us r 0 h5)
    (cut0_7_6_9s r h7)
    (cut0_8_6_7s r h6)
    (cut0_6_z_8s r 6 h12)
    (cut0_9_6_us r 0 h10)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_6_z_up r 0 8 h18)
    (cut9_0_z_up r 0 6 h16)

theorem seed29286 (r : Model) : Yes (asgn r) (seeds 29286) :=
  moveClause r 29286 (sparseMask 0x1f0183018e01aa01c002c302d4084b0856088f08ef08f609050968096e09e10a41309f30a5317d317f31af31b331b73483) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6663 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_0_8_9p r h17)
    (cut7_1_8_us r 0 h7)
    (cut7_8_z_us r 8 1 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_0_z_up r 7 9 h19)
    (cut9_1_z_up r 7 0 h20)
    (cut9_8_z_up r 7 1 h22)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut0_1_9_us r 0 h12)
    (cut0_8_9_us r 1 h6)
    (cut1_7_z_8s r 0 h8)
    (cut1_9_z_7s r 0 h9)
    (cut1_0_z_9s r 0 h11)
    (cut1_8_z_us r 0 1 h14)
    (cut8_7_z_us r 1 8 h15)
    (cut8_9_z_up r 1 7 h24)
    (cut8_0_z_9p r 1 h18)
    (cut8_1_z_us r 1 0 h16)

theorem seed29287 (r : Model) : Yes (asgn r) (seeds 29287) :=
  moveClause r 29287 (sparseMask 0x1f0183018e01aa01c004d904ea084b085608b308ef08f609050968096e0ac10b0b30a330a9317d31b73263327732793483) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_0_8_9p r h17)
    (cut7_3_8_us r 0 h6)
    (cut7_8_z_us r 8 3 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_0_z_up r 7 9 h19)
    (cut9_3_z_up r 7 0 h20)
    (cut9_8_z_up r 7 3 h22)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut0_3_9_us r 0 h12)
    (cut0_8_9_us r 3 h9)
    (cut3_7_z_8s r 0 h7)
    (cut3_9_z_7s r 0 h8)
    (cut3_0_z_9s r 0 h11)
    (cut3_8_z_us r 0 3 h14)
    (cut8_7_z_us r 3 8 h15)
    (cut8_9_z_up r 3 7 h24)
    (cut8_0_z_9p r 3 h18)
    (cut8_3_z_us r 3 0 h16)

theorem seed29288 (r : Model) : Yes (asgn r) (seeds 29288) :=
  moveClause r 29288 (sparseMask 0x1f0183018e01aa01c005db05ec084b085608c508ef08f609050968096e0b230b6b30c730c9317d31b732cf32db32dd3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_0_8_9p r h17)
    (cut7_4_8_us r 0 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_0_z_up r 7 9 h19)
    (cut9_4_z_up r 7 0 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut0_4_9_us r 0 h12)
    (cut0_8_9_us r 4 h9)
    (cut4_7_z_8s r 0 h7)
    (cut4_9_z_7s r 0 h8)
    (cut4_0_z_9s r 0 h11)
    (cut4_8_z_us r 0 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut8_0_z_9p r 4 h18)
    (cut8_4_z_us r 4 0 h16)

theorem seed29289 (r : Model) : Yes (asgn r) (seeds 29289) :=
  moveClause r 29289 (sparseMask 0x55018301ab01c002ae02c202d4084b0856087d08ef08f609050968096e0a4f0c4d309f30a531713179317d317f31ef3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6635 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_1_8_9p r h18)
    (cut7_0_8_us r 1 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_1_z_up r 7 9 h20)
    (cut9_0_z_up r 7 1 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h7)
    (cut1_0_9_us r 1 h11)
    (cut1_8_9_us r 0 h6)
    (cut0_7_z_8s r 1 h10)
    (cut0_9_z_7s r 1 h8)
    (cut0_1_z_9s r 1 h12)
    (cut0_8_z_us r 1 0 h14)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_1_z_9p r 0 h19)
    (cut8_0_z_us r 0 1 h16)

theorem seed29290 (r : Model) : Yes (asgn r) (seeds 29290) :=
  moveClause r 29290 (sparseMask 0x55018302ae02c202d404d904ea084b085608b308ef08f609050968096e09f90b0b317f31c731cb31ef3263327732793813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 1 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_1_8_9p r h17)
    (cut7_3_8_us r 1 h6)
    (cut7_8_z_us r 8 3 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_1_z_up r 7 9 h19)
    (cut9_3_z_up r 7 1 h20)
    (cut9_8_z_up r 7 3 h22)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_3_9_us r 1 h11)
    (cut1_8_9_us r 3 h9)
    (cut3_7_z_8s r 1 h7)
    (cut3_9_z_7s r 1 h8)
    (cut3_1_z_9s r 1 h10)
    (cut3_8_z_us r 1 3 h14)
    (cut8_7_z_us r 3 8 h15)
    (cut8_9_z_up r 3 7 h24)
    (cut8_1_z_9p r 3 h18)
    (cut8_3_z_us r 3 1 h16)

theorem seed29291 (r : Model) : Yes (asgn r) (seeds 29291) :=
  moveClause r 29291 (sparseMask 0x55018b02aa02d404ea0905096609a909cd09f90b15317f31c731cb31f7326332a732a938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 7 9 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h18)
    (cut7_1_10_9p r h15)
    (cut7_3_10_us r 1 h6)
    (cut7_10_z_us r 10 3 h13)
    (cut9_7_z_10p r 7)
    (cut9_1_z_up r 7 9 h16)
    (cut9_3_z_up r 7 1 h17)
    (cut9_10_z_up r 7 3)
    (cut1_7_9_10s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_3_9_us r 1 h11)
    (cut1_10_9_us r 3 h9)
    (cut3_7_z_10s r 1 h7)
    (cut3_9_z_7s r 1 h8)
    (cut3_1_z_9s r 1 h10)
    (cut3_10_z_us r 1 3 h14)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)

theorem seed29292 (r : Model) : Yes (asgn r) (seeds 29292) :=
  moveClause r 29292 (sparseMask 0x55018302ae02c202d405db05ec084b085608c508ef08f609050968096e0a0d0b6b317f31cf31d331ef32cf32db32dd3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_1_8_9p r h17)
    (cut7_4_8_us r 1 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_1_z_up r 7 9 h19)
    (cut9_4_z_up r 7 1 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_4_9_us r 1 h11)
    (cut1_8_9_us r 4 h9)
    (cut4_7_z_8s r 1 h7)
    (cut4_9_z_7s r 1 h8)
    (cut4_1_z_9s r 1 h10)
    (cut4_8_z_us r 1 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut8_1_z_9p r 4 h18)
    (cut8_4_z_us r 4 1 h16)

theorem seed29293 (r : Model) : Yes (asgn r) (seeds 29293) :=
  moveClause r 29293 (sparseMask 0x55018b02aa02d405ec0905096609b509cd0a0d0b75317f31cf31d331f732cf32fb32fd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 7 9 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h18)
    (cut7_1_10_9p r h15)
    (cut7_4_10_us r 1 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut9_7_z_10p r 7)
    (cut9_1_z_up r 7 9 h16)
    (cut9_4_z_up r 7 1 h17)
    (cut9_10_z_up r 7 4)
    (cut1_7_9_10s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_4_9_us r 1 h11)
    (cut1_10_9_us r 4 h9)
    (cut4_7_z_10s r 1 h7)
    (cut4_9_z_7s r 1 h8)
    (cut4_1_z_9s r 1 h10)
    (cut4_10_z_us r 1 4 h14)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed29294 (r : Model) : Yes (asgn r) (seeds 29294) :=
  moveClause r 29294 (sparseMask 0x55018302ae02c202d406c106d0084b0856086508d508ef08f609050968096e0a1d317f31d731db335b3369336b352b3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7105 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 1 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_1_8_9p r h17)
    (cut7_5_8_us r 1 h7)
    (cut7_8_z_us r 8 5 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_1_z_up r 7 9 h19)
    (cut9_5_z_up r 7 1 h20)
    (cut9_8_z_up r 7 5 h22)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_5_9_us r 1 h11)
    (cut1_8_9_5s r h6)
    (cut5_7_z_8s r 1 h8)
    (cut5_9_z_7s r 1 h9)
    (cut5_1_z_9s r 1 h10)
    (cut5_8_z_us r 1 5 h14)
    (cut8_7_z_us r 5 8 h15)
    (cut8_9_z_up r 5 7 h24)
    (cut8_1_z_9p r 5 h18)
    (cut8_5_z_us r 5 1 h16)

theorem seed29295 (r : Model) : Yes (asgn r) (seeds 29295) :=
  moveClause r 29295 (sparseMask 0x55018b02aa02d406d009050966097109bf09cd0a1d317f31d731db335b33913393352d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7106 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 7 9 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h18)
    (cut7_1_10_9p r h15)
    (cut7_5_10_us r 1 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut9_7_z_10p r 7)
    (cut9_1_z_up r 7 9 h16)
    (cut9_5_z_up r 7 1 h17)
    (cut9_10_z_up r 7 5)
    (cut1_7_9_10s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_5_9_us r 1 h11)
    (cut1_10_9_5s r h6)
    (cut5_7_z_10s r 1 h8)
    (cut5_9_z_7s r 1 h9)
    (cut5_1_z_9s r 1 h10)
    (cut5_10_z_us r 1 5 h14)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)

theorem seed29296 (r : Model) : Yes (asgn r) (seeds 29296) :=
  moveClause r 29296 (sparseMask 0x55018302ae02c202d40791079e084b0856086908e308ef08f609050968096e0a2b317f31df31e333e333eb33ed36353813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7238 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 1 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_1_8_9p r h17)
    (cut7_6_8_us r 1 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_1_z_up r 7 9 h19)
    (cut9_6_z_up r 7 1 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut1_6_9_us r 1 h11)
    (cut1_8_9_6s r h6)
    (cut6_7_z_8s r 1 h8)
    (cut6_9_z_7s r 1 h9)
    (cut6_1_z_9s r 1 h10)
    (cut6_8_z_us r 1 6 h14)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut8_1_z_9p r 6 h18)
    (cut8_6_z_us r 6 1 h16)

theorem seed29297 (r : Model) : Yes (asgn r) (seeds 29297) :=
  moveClause r 29297 (sparseMask 0x55018b02aa02c202d4084808ec08f609050966096e097d09cc09d00a41317f31ef381538b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := pos h (eq342 r) rfl
  let h10 := pos h (eq354 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 9 1 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h15)
    (cut7_1_10_9p r h9)
    (cut7_8_10_up r 1 h13)
    (cut7_10_z_8p r 10 h17)
    (cut9_7_z_10p r 7)
    (cut9_1_z_up r 7 9 h11)
    (cut9_8_z_up r 7 1 h14)
    (cut9_10_z_up r 7 8)
    (cut1_7_9_10s r h5)
    (cut1_9_z_7s r 9 h8)
    (cut1_8_9_us r 1 h7)
    (cut1_10_9_8s r h6)
    (cut8_7_z_10p r 1 h12)
    (cut8_9_z_up r 1 7 h16)
    (cut8_1_z_9p r 1 h10)
    (cut8_10_z_up r 1 8 h18)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)

theorem seed29298 (r : Model) : Yes (asgn r) (seeds 29298) :=
  moveClause r 29298 (sparseMask 0x55018302ae02d408480856087908ec0905096809cc09d00a4d317f31f7381338b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := pos h (eq344 r) rfl
  let h10 := pos h (eq363 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 9 1 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_9_8_up r 7 h14)
    (cut7_1_8_9p r h9)
    (cut7_10_8_up r 1 h15)
    (cut7_8_z_10p r 8 h13)
    (cut9_7_z_up r 7 8 h12)
    (cut9_1_z_up r 7 9 h10)
    (cut9_10_z_up r 7 1)
    (cut9_8_z_10p r 7)
    (cut1_7_9_8s r h6)
    (cut1_9_z_7s r 9 h8)
    (cut1_10_9_us r 1 h7)
    (cut1_8_9_10s r h5)
    (cut10_7_z_up r 1 8)
    (cut10_9_z_up r 1 7)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)

theorem seed29299 (r : Model) : Yes (asgn r) (seeds 29299) :=
  moveClause r 29299 (sparseMask 0x9b018301ab01c003bc03d003e2084b0856087d08ef08f609050968096e09d10c4d30a130a731713179317d318131f1383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6636 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_2_8_9p r h18)
    (cut7_0_8_us r 2 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_2_z_up r 7 9 h20)
    (cut9_0_z_up r 7 2 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut2_7_9_8s r h5)
    (cut2_9_z_7s r 9 h7)
    (cut2_0_9_us r 2 h11)
    (cut2_8_9_us r 0 h6)
    (cut0_7_z_8s r 2 h10)
    (cut0_9_z_7s r 2 h8)
    (cut0_2_z_9s r 2 h12)
    (cut0_8_z_us r 2 0 h14)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_2_z_9p r 0 h19)
    (cut8_0_z_us r 0 2 h16)

theorem seed29300 (r : Model) : Yes (asgn r) (seeds 29300) :=
  moveClause r 29300 (sparseMask 0x9b018303bc03d003e205db05ec084b085608c508ef08f609050968096e0a7d0b6b318131d131d531f132cf32db32dd383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_2_8_9p r h17)
    (cut7_4_8_us r 2 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut9_7_z_up r 7 8 h21)
    (cut9_2_z_up r 7 9 h19)
    (cut9_4_z_up r 7 2 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut2_7_9_8s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut2_4_9_us r 2 h11)
    (cut2_8_9_us r 4 h9)
    (cut4_7_z_8s r 2 h7)
    (cut4_9_z_7s r 2 h8)
    (cut4_2_z_9s r 2 h10)
    (cut4_8_z_us r 2 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut8_2_z_9p r 4 h18)
    (cut8_4_z_us r 4 2 h16)

theorem seed29301 (r : Model) : Yes (asgn r) (seeds 29301) :=
  moveClause r 29301 (sparseMask 0x9b018b03b803e206d009050966097109bf09cd0a8b318131d931dd335b33913393358138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7148 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 7 9 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h18)
    (cut7_2_10_9p r h15)
    (cut7_5_10_us r 2 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut9_7_z_10p r 7)
    (cut9_2_z_up r 7 9 h16)
    (cut9_5_z_up r 7 2 h17)
    (cut9_10_z_up r 7 5)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut2_5_9_us r 2 h11)
    (cut2_10_9_5s r h6)
    (cut5_7_z_10s r 2 h8)
    (cut5_9_z_7s r 2 h9)
    (cut5_2_z_9s r 2 h10)
    (cut5_10_z_us r 2 5 h14)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)

theorem seed29302 (r : Model) : Yes (asgn r) (seeds 29302) :=
  moveClause r 29302 (sparseMask 0x9b018b03b803e2079e09050966097509c709cd0a97318131e131e533e334073409368338c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7277 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 7 9 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_10_up r 7 h18)
    (cut7_2_10_9p r h15)
    (cut7_6_10_us r 2 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut9_7_z_10p r 7)
    (cut9_2_z_up r 7 9 h16)
    (cut9_6_z_up r 7 2 h17)
    (cut9_10_z_up r 7 6)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut2_6_9_us r 2 h11)
    (cut2_10_9_6s r h6)
    (cut6_7_z_10s r 2 h8)
    (cut6_9_z_7s r 2 h9)
    (cut6_2_z_9s r 2 h10)
    (cut6_10_z_us r 2 6 h14)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed29303 (r : Model) : Yes (asgn r) (seeds 29303) :=
  moveClause r 29303 (sparseMask 0x9b018303bc03e208480856087908ec0905096809cc09d00ab3318131f9383f38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := pos h (eq479 r) rfl
  let h10 := pos h (eq498 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 9 2 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_9_8_up r 7 h14)
    (cut7_2_8_9p r h9)
    (cut7_10_8_up r 2 h15)
    (cut7_8_z_10p r 8 h13)
    (cut9_7_z_up r 7 8 h12)
    (cut9_2_z_up r 7 9 h10)
    (cut9_10_z_up r 7 2)
    (cut9_8_z_10p r 7)
    (cut2_7_9_8s r h6)
    (cut2_9_z_7s r 9 h8)
    (cut2_10_9_us r 2 h7)
    (cut2_8_9_10s r h5)
    (cut10_7_z_up r 2 8)
    (cut10_9_z_up r 2 7)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)

theorem seed29304 (r : Model) : Yes (asgn r) (seeds 29304) :=
  moveClause r 29304 (sparseMask 0x13d0183040104d904ea06ae06c006d0084b085608ef08f609050968096e0b0b3237327932873289335b338335a735b13893) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7172 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 9 5 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_9_8_up r 7 h23)
    (cut7_5_8_9p r h18)
    (cut7_3_8_us r 5 h12)
    (cut7_8_z_us r 8 3 h14)
    (cut9_7_z_up r 7 8 h21)
    (cut9_5_z_up r 7 9 h20)
    (cut9_3_z_up r 7 5 h17)
    (cut9_8_z_up r 7 3 h22)
    (cut5_7_9_8s r h5)
    (cut5_9_z_7s r 9 h9)
    (cut5_3_9_us r 5 h10)
    (cut5_8_9_us r 3 h8)
    (cut3_7_5_8s r h6)
    (cut3_9_5_7s r h7)
    (cut3_5_z_9s r 5 h11)
    (cut3_8_5_us r 3 h13)
    (cut8_7_z_us r 3 8 h15)
    (cut8_9_z_up r 3 7 h24)
    (cut8_5_z_9p r 3 h19)
    (cut8_3_z_us r 3 5 h16)

theorem seed29305 (r : Model) : Yes (asgn r) (seeds 29305) :=
  moveClause r 29305 (sparseMask 0x250183018a01a602c3084b088f08ef097909cc09d009e10a4130ab30b13187318931af31b331bf3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6667 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_1_8_us r 0 h7)
    (cut7_8_z_us r 8 1 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_8_z_up r 7 1)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_1_10_us r 0 h12)
    (cut0_8_10_us r 1 h6)
    (cut1_7_z_8s r 0 h8)
    (cut1_10_z_7s r 0 h9)
    (cut1_0_z_10s r 0 h11)
    (cut1_8_z_us r 0 1 h14)
    (cut8_7_z_us r 1 8 h15)
    (cut8_10_z_up r 1 7 h20)
    (cut8_0_z_10p r 1 h18)
    (cut8_1_z_us r 1 0 h16)

theorem seed29306 (r : Model) : Yes (asgn r) (seeds 29306) :=
  moveClause r 29306 (sparseMask 0x250183018a01a603d1084b08a108ef097909cc09d00a5d0aa930ad30b33187318b31b131b531bf3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6667 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_2_8_us r 0 h7)
    (cut7_8_z_us r 8 2 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_8_z_up r 7 2)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_2_10_us r 0 h12)
    (cut0_8_10_us r 2 h6)
    (cut2_7_z_8s r 0 h8)
    (cut2_10_z_7s r 0 h9)
    (cut2_0_z_10s r 0 h11)
    (cut2_8_z_us r 0 2 h14)
    (cut8_7_z_us r 2 8 h15)
    (cut8_10_z_up r 2 7 h20)
    (cut8_0_z_10p r 2 h18)
    (cut8_2_z_us r 2 0 h16)

theorem seed29307 (r : Model) : Yes (asgn r) (seeds 29307) :=
  moveClause r 29307 (sparseMask 0x250186018703e20856092f0969097909ca0a5d0aaf30ad30b33187318b31e931ed31f3349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_0_9_10p r h15)
    (cut7_2_9_us r 0 h7)
    (cut7_9_z_us r 9 2 h13)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_9_z_up r 7 2)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h6)
    (cut2_7_z_9s r 0 h8)
    (cut2_10_z_7s r 0 h9)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h14)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h16)

theorem seed29308 (r : Model) : Yes (asgn r) (seeds 29308) :=
  moveClause r 29308 (sparseMask 0x250183018a01a604d9084b08b308ef097909cc09d00ac10b0b30af30b5318731bf3265327732793485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_3_8_us r 0 h6)
    (cut7_8_z_us r 8 3 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_8_z_up r 7 3)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_3_10_us r 0 h12)
    (cut0_8_10_us r 3 h9)
    (cut3_7_z_8s r 0 h7)
    (cut3_10_z_7s r 0 h8)
    (cut3_0_z_10s r 0 h11)
    (cut3_8_z_us r 0 3 h14)
    (cut8_7_z_us r 3 8 h15)
    (cut8_10_z_up r 3 7 h20)
    (cut8_0_z_10p r 3 h18)
    (cut8_3_z_us r 3 0 h16)

theorem seed29309 (r : Model) : Yes (asgn r) (seeds 29309) :=
  moveClause r 29309 (sparseMask 0x250183018a01a605db084b08c508ef097909cc09d00b230b6b30cb30cd318731bf32d132db32dd3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_4_8_us r 0 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_8_z_up r 7 4)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_4_10_us r 0 h12)
    (cut0_8_10_us r 4 h9)
    (cut4_7_z_8s r 0 h7)
    (cut4_10_z_7s r 0 h8)
    (cut4_0_z_10s r 0 h11)
    (cut4_8_z_us r 0 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut8_0_z_10p r 4 h18)
    (cut8_4_z_us r 4 0 h16)

theorem seed29310 (r : Model) : Yes (asgn r) (seeds 29310) :=
  moveClause r 29310 (sparseMask 0x250186018705ec0856094b0969097909ca0b230b7130cb30cd318731f332d132eb32ed349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_0_9_10p r h15)
    (cut7_4_9_us r 0 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_9_z_up r 7 4)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_4_10_us r 0 h12)
    (cut0_9_10_us r 4 h9)
    (cut4_7_z_9s r 0 h7)
    (cut4_10_z_7s r 0 h8)
    (cut4_0_z_10s r 0 h11)
    (cut4_9_z_us r 0 4 h14)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h16)

theorem seed29311 (r : Model) : Yes (asgn r) (seeds 29311) :=
  moveClause r 29311 (sparseMask 0x250183018a01a606c1084b086508d508ef097909cc09d00b813107310f3187335f3369336b33713485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6884 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_5_8_us r 0 h7)
    (cut7_8_z_us r 8 5 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_8_z_up r 7 5)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_5_10_us r 0 h12)
    (cut0_8_10_5s r h6)
    (cut5_7_z_8s r 0 h8)
    (cut5_10_z_7s r 0 h9)
    (cut5_0_z_10s r 0 h11)
    (cut5_8_z_us r 0 5 h14)
    (cut8_7_z_us r 5 8 h15)
    (cut8_10_z_up r 5 7 h20)
    (cut8_0_z_10p r 5 h18)
    (cut8_5_z_us r 5 0 h16)

theorem seed29312 (r : Model) : Yes (asgn r) (seeds 29312) :=
  moveClause r 29312 (sparseMask 0x250186018706d0085608fd09570969097909ca0b813107310f3187335f337d337f3385349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6894 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_0_9_10p r h15)
    (cut7_5_9_us r 0 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_9_z_up r 7 5)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_5_10_us r 0 h12)
    (cut0_9_10_5s r h6)
    (cut5_7_z_9s r 0 h8)
    (cut5_10_z_7s r 0 h9)
    (cut5_0_z_10s r 0 h11)
    (cut5_9_z_us r 0 5 h14)
    (cut9_7_z_up r 5 9 h17)
    (cut9_10_z_up r 5 7)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h16)

theorem seed29313 (r : Model) : Yes (asgn r) (seeds 29313) :=
  moveClause r 29313 (sparseMask 0x250183018a01a60791084b086908e308ef097909cc09d00bc73147314f318733e733eb33ed33f33485) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_0_8_10p r h17)
    (cut7_6_8_us r 0 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_8_z_up r 7 6)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_6_10_us r 0 h12)
    (cut0_8_10_6s r h6)
    (cut6_7_z_8s r 0 h8)
    (cut6_10_z_7s r 0 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_8_z_us r 0 6 h14)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut8_0_z_10p r 6 h18)
    (cut8_6_z_us r 6 0 h16)

theorem seed29314 (r : Model) : Yes (asgn r) (seeds 29314) :=
  moveClause r 29314 (sparseMask 0x2501860187079e0856090109610969097909ca0bc73147314f318733e733f933fb3401349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6956 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 0 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_0_9_10p r h15)
    (cut7_6_9_us r 0 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_9_z_up r 7 6)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut0_6_10_us r 0 h12)
    (cut0_9_10_6s r h6)
    (cut6_7_z_9s r 0 h8)
    (cut6_10_z_7s r 0 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_9_z_us r 0 6 h14)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h16)

theorem seed29315 (r : Model) : Yes (asgn r) (seeds 29315) :=
  moveClause r 29315 (sparseMask 0x250186018701a6084a085608ee08f609090968096e097909ca09d00c4d318731bf3487349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq7023 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := pos h (eq196 r) rfl
  let h10 := pos h (eq212 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 0 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h17)
    (cut7_0_9_10p r h9)
    (cut7_8_9_up r 0 h13)
    (cut7_9_z_8p r 9 h15)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_9_z_up r 7 8)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h8)
    (cut0_8_10_us r 0 h7)
    (cut0_9_10_8s r h6)
    (cut8_7_z_9p r 0 h11)
    (cut8_10_z_up r 0 7 h18)
    (cut8_0_z_10p r 0 h10)
    (cut8_9_z_up r 0 8 h16)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h14)

theorem seed29316 (r : Model) : Yes (asgn r) (seeds 29316) :=
  moveClause r 29316 (sparseMask 0x250183018a084a0856087308ee08f60968096e097909cc0c8d318731f3348534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := pos h (eq198 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 7 10 0 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_10_8_up r 7 h16)
    (cut7_0_8_10p r h9)
    (cut7_9_8_up r 0 h14)
    (cut7_8_z_9p r 8 h12)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_8_z_up r 7 9)
    (cut0_7_10_8s r h6)
    (cut0_10_z_7s r 10 h8)
    (cut0_9_10_us r 0 h7)
    (cut0_8_10_9s r h5)
    (cut9_7_z_up r 0 8 h11)
    (cut9_10_z_up r 0 7)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h13)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h15)

theorem seed29317 (r : Model) : Yes (asgn r) (seeds 29317) :=
  moveClause r 29317 (sparseMask 0x5f018301ab02ac02c0084b087d08ef097909cc09d00a4f0c4d30ab30b131713179318731893223382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_1_8_10p r h17)
    (cut7_0_8_us r 1 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut10_7_z_up r 7 8)
    (cut10_1_z_up r 7 10)
    (cut10_0_z_up r 7 1)
    (cut10_8_z_up r 7 0)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h7)
    (cut1_0_10_us r 1 h11)
    (cut1_8_10_us r 0 h6)
    (cut0_7_z_8s r 1 h10)
    (cut0_10_z_7s r 1 h8)
    (cut0_1_z_10s r 1 h12)
    (cut0_8_z_us r 1 0 h14)
    (cut8_7_z_us r 0 8 h15)
    (cut8_10_z_up r 0 7 h20)
    (cut8_1_z_10p r 0 h18)
    (cut8_0_z_us r 0 1 h16)

theorem seed29318 (r : Model) : Yes (asgn r) (seeds 29318) :=
  moveClause r 29318 (sparseMask 0x5f018701c002aa085609130969097909ca0a4f0c8d30ab30b1317b318331873189322738b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_1_9_10p r h16)
    (cut7_0_9_us r 1 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut10_7_z_up r 7 9)
    (cut10_1_z_up r 7 10)
    (cut10_0_z_up r 7 1)
    (cut10_9_z_up r 7 0)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h7)
    (cut1_0_10_us r 1 h11)
    (cut1_9_10_us r 0 h6)
    (cut0_7_z_9s r 1 h10)
    (cut0_10_z_7s r 1 h8)
    (cut0_1_z_10s r 1 h12)
    (cut0_9_z_us r 1 0 h14)
    (cut9_7_z_up r 0 9 h17)
    (cut9_10_z_up r 0 7)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h15)

theorem seed29319 (r : Model) : Yes (asgn r) (seeds 29319) :=
  moveClause r 29319 (sparseMask 0x5f018302ac02c005db084b08c508ef097909cc09d00a0d0b6b318932033207322332d132db32dd382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_1_8_10p r h17)
    (cut7_4_8_us r 1 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut10_7_z_up r 7 8)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_8_z_up r 7 4)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut1_4_10_us r 1 h11)
    (cut1_8_10_us r 4 h9)
    (cut4_7_z_8s r 1 h7)
    (cut4_10_z_7s r 1 h8)
    (cut4_1_z_10s r 1 h10)
    (cut4_8_z_us r 1 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut8_1_z_10p r 4 h18)
    (cut8_4_z_us r 4 1 h16)

theorem seed29320 (r : Model) : Yes (asgn r) (seeds 29320) :=
  moveClause r 29320 (sparseMask 0x5f018702aa05ec0856094b0969097909ca0a0d0b71318932033207322732d132eb32ed38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_1_9_10p r h15)
    (cut7_4_9_us r 1 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut10_7_z_up r 7 9)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_9_z_up r 7 4)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut1_4_10_us r 1 h11)
    (cut1_9_10_us r 4 h9)
    (cut4_7_z_9s r 1 h7)
    (cut4_10_z_7s r 1 h8)
    (cut4_1_z_10s r 1 h10)
    (cut4_9_z_us r 1 4 h14)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h16)

theorem seed29321 (r : Model) : Yes (asgn r) (seeds 29321) :=
  moveClause r 29321 (sparseMask 0x5f018302ac02c006c1084b086508d508ef097909cc09d00a1d3189320b320f335f3369336b353f382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7115 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 1 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_1_8_10p r h17)
    (cut7_5_8_us r 1 h7)
    (cut7_8_z_us r 8 5 h13)
    (cut10_7_z_up r 7 8)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_8_z_up r 7 5)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut1_5_10_us r 1 h11)
    (cut1_8_10_5s r h6)
    (cut5_7_z_8s r 1 h8)
    (cut5_10_z_7s r 1 h9)
    (cut5_1_z_10s r 1 h10)
    (cut5_8_z_us r 1 5 h14)
    (cut8_7_z_us r 5 8 h15)
    (cut8_10_z_up r 5 7 h20)
    (cut8_1_z_10p r 5 h18)
    (cut8_5_z_us r 5 1 h16)

theorem seed29322 (r : Model) : Yes (asgn r) (seeds 29322) :=
  moveClause r 29322 (sparseMask 0x5f018302ac084a0856087308ee08f60968096e097909cc0a4931893227382b38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7489 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := pos h (eq343 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 7 10 1 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_10_8_up r 7 h16)
    (cut7_1_8_10p r h9)
    (cut7_9_8_up r 1 h14)
    (cut7_8_z_9p r 8 h12)
    (cut10_7_z_up r 7 8)
    (cut10_1_z_up r 7 10)
    (cut10_9_z_up r 7 1)
    (cut10_8_z_up r 7 9)
    (cut1_7_10_8s r h6)
    (cut1_10_z_7s r 10 h8)
    (cut1_9_10_us r 1 h7)
    (cut1_8_10_9s r h5)
    (cut9_7_z_up r 1 8 h11)
    (cut9_10_z_up r 1 7)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h13)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h15)

theorem seed29323 (r : Model) : Yes (asgn r) (seeds 29323) :=
  moveClause r 29323 (sparseMask 0x9f018302c303ba03ce084b088f08ef097909cc09d00a410a5f3189318b31af31b33225329732993853) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 2 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_2_8_10p r h17)
    (cut7_1_8_us r 2 h9)
    (cut7_8_z_us r 8 1 h13)
    (cut10_7_z_up r 7 8)
    (cut10_2_z_up r 7 10)
    (cut10_1_z_up r 7 2)
    (cut10_8_z_up r 7 1)
    (cut2_7_10_8s r h5)
    (cut2_10_z_7s r 10 h11)
    (cut2_1_10_us r 2 h6)
    (cut2_8_10_us r 1 h8)
    (cut1_7_z_8s r 2 h10)
    (cut1_10_z_7s r 2 h12)
    (cut1_2_z_10s r 2 h7)
    (cut1_8_z_us r 2 1 h14)
    (cut8_7_z_us r 1 8 h15)
    (cut8_10_z_up r 1 7 h20)
    (cut8_2_z_10p r 1 h18)
    (cut8_1_z_us r 1 2 h16)

theorem seed29324 (r : Model) : Yes (asgn r) (seeds 29324) :=
  moveClause r 29324 (sparseMask 0xd9018302c304c204d6084b088f08ef097909cc09d00a410ac3318931af31b331fb31ff326532ab3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 3 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_3_8_10p r h17)
    (cut7_1_8_us r 3 h10)
    (cut7_8_z_us r 8 1 h13)
    (cut10_7_z_up r 7 8)
    (cut10_3_z_up r 7 10)
    (cut10_1_z_up r 7 3)
    (cut10_8_z_up r 7 1)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h7)
    (cut3_1_10_us r 3 h8)
    (cut3_8_10_us r 1 h6)
    (cut1_7_z_8s r 3 h11)
    (cut1_10_z_7s r 3 h12)
    (cut1_3_z_10s r 3 h9)
    (cut1_8_z_us r 3 1 h14)
    (cut8_7_z_us r 1 8 h15)
    (cut8_10_z_up r 1 7 h20)
    (cut8_3_z_10p r 1 h18)
    (cut8_1_z_us r 1 3 h16)

theorem seed29325 (r : Model) : Yes (asgn r) (seeds 29325) :=
  moveClause r 29325 (sparseMask 0xd9018303d104c204d6084b08a108ef097909cc09d00aa90ad1318b31b131b531fd3201326532ab3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 3 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_3_8_10p r h17)
    (cut7_2_8_us r 3 h10)
    (cut7_8_z_us r 8 2 h13)
    (cut10_7_z_up r 7 8)
    (cut10_3_z_up r 7 10)
    (cut10_2_z_up r 7 3)
    (cut10_8_z_up r 7 2)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h7)
    (cut3_2_10_us r 3 h8)
    (cut3_8_10_us r 2 h6)
    (cut2_7_z_8s r 3 h11)
    (cut2_10_z_7s r 3 h12)
    (cut2_3_z_10s r 3 h9)
    (cut2_8_z_us r 3 2 h14)
    (cut8_7_z_us r 2 8 h15)
    (cut8_10_z_up r 2 7 h20)
    (cut8_3_z_10p r 2 h18)
    (cut8_2_z_us r 2 3 h16)

theorem seed29326 (r : Model) : Yes (asgn r) (seeds 29326) :=
  moveClause r 29326 (sparseMask 0xd9018304c204d605db084b08c508ef097909cc09d00adf0b6b3265329b329d32ab32d132db32dd3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_3_8_10p r h17)
    (cut7_4_8_us r 3 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut10_7_z_up r 7 8)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut10_8_z_up r 7 4)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut3_4_10_us r 3 h11)
    (cut3_8_10_us r 4 h9)
    (cut4_7_z_8s r 3 h7)
    (cut4_10_z_7s r 3 h8)
    (cut4_3_z_10s r 3 h10)
    (cut4_8_z_us r 3 4 h14)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut8_3_z_10p r 4 h18)
    (cut8_4_z_us r 4 3 h16)

theorem seed29327 (r : Model) : Yes (asgn r) (seeds 29327) :=
  moveClause r 29327 (sparseMask 0xd9018704c005ec0856094b0969097909ca0adf0b713265329b329d32ad32d132eb32ed38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_3_9_10p r h15)
    (cut7_4_9_us r 3 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut10_7_z_up r 7 9)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut10_9_z_up r 7 4)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut3_4_10_us r 3 h11)
    (cut3_9_10_us r 4 h9)
    (cut4_7_z_9s r 3 h7)
    (cut4_10_z_7s r 3 h8)
    (cut4_3_z_10s r 3 h10)
    (cut4_9_z_us r 3 4 h14)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h16)

theorem seed29328 (r : Model) : Yes (asgn r) (seeds 29328) :=
  moveClause r 29328 (sparseMask 0x1410183040104d906ac06be084b08ef097909cc09d00b0b32373279329f32a1335f339735a935b1389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7172 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 5 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_5_8_10p r h17)
    (cut7_3_8_us r 5 h12)
    (cut7_8_z_us r 8 3 h14)
    (cut10_7_z_up r 7 8)
    (cut10_5_z_up r 7 10)
    (cut10_3_z_up r 7 5)
    (cut10_8_z_up r 7 3)
    (cut5_7_10_8s r h5)
    (cut5_10_z_7s r 10 h9)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h8)
    (cut3_7_5_8s r h6)
    (cut3_10_5_7s r h7)
    (cut3_5_z_10s r 5 h11)
    (cut3_8_5_us r 3 h13)
    (cut8_7_z_us r 3 8 h15)
    (cut8_10_z_up r 3 7 h20)
    (cut8_5_z_10p r 3 h18)
    (cut8_3_z_us r 3 5 h16)

theorem seed29329 (r : Model) : Yes (asgn r) (seeds 29329) :=
  moveClause r 29329 (sparseMask 0x141018706aa06e7079e0856090109610969097909ca335f338b338d33e733f933fb370d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7346 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq854 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 5 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_5_9_10p r h15)
    (cut7_6_9_us r 5 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut10_7_z_up r 7 9)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut10_9_z_up r 7 6)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut5_9_10_6s r h6)
    (cut6_7_z_9s r 5 h8)
    (cut6_10_z_7s r 5 h9)
    (cut6_5_z_10s r 5 h10)
    (cut6_9_z_us r 5 6 h14)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h16)

theorem seed29330 (r : Model) : Yes (asgn r) (seeds 29330) :=
  moveClause r 29330 (sparseMask 0x1690183050f05db077e078e083a084b08ef097909cc09d00b6b32bf32dd32f732f933e7340d36d736dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 6 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut7_4_8_us r 6 h11)
    (cut7_8_z_us r 8 4 h13)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut10_4_z_up r 7 6)
    (cut10_8_z_up r 7 4)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)
    (cut6_4_10_us r 6 h9)
    (cut6_8_10_us r 4 h7)
    (cut4_7_6_8s r h5)
    (cut4_10_6_7s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut4_8_6_us r 4 h12)
    (cut8_7_z_us r 4 8 h14)
    (cut8_10_z_up r 4 7 h20)
    (cut8_6_z_10p r 4 h17)
    (cut8_4_z_us r 4 6 h15)

theorem seed29331 (r : Model) : Yes (asgn r) (seeds 29331) :=
  moveClause r 29331 (sparseMask 0x1690187050f05ec077c083808560969097909ca0b7132c132ed32f732f933e7341136d736e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 10 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut7_4_9_us r 6 h11)
    (cut7_9_z_us r 9 4 h13)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut10_4_z_up r 7 6)
    (cut10_9_z_up r 7 4)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)
    (cut6_4_10_us r 6 h9)
    (cut6_9_10_us r 4 h7)
    (cut4_7_6_9s r h5)
    (cut4_10_6_7s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut4_9_6_us r 4 h12)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h14)

theorem seed29332 (r : Model) : Yes (asgn r) (seeds 29332) :=
  moveClause r 29332 (sparseMask 0x18301bd052105c605da084b08ef097909cc09d00b6b32ef330137d9387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq740 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 9 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut7_4_8_9p r h11)
    (cut7_8_z_us r 8 4 h9)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut10_4_z_up r 7 9)
    (cut10_8_z_up r 7 4)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut4_7_9_8s r h5)
    (cut4_10_9_7s r h6)
    (cut4_9_z_10s r 9 h7)
    (cut4_8_9_us r 4 h8)
    (cut8_7_z_us r 4 8 h10)
    (cut8_10_z_up r 4 7 h14)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h12)

theorem seed29333 (r : Model) : Yes (asgn r) (seeds 29333) :=
  moveClause r 29333 (sparseMask 0x18301bd06f907800790083c084b086908ef097909c409cc09d033ff3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq1145 r) rfl
  let h8 := neg h (eq1063 r) rfl
  let h9 := pos h (eq961 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq1251 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 10 9 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut7_6_8_9p r h9)
    (cut7_8_z_us r 8 6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut10_8_z_up r 7 6)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_7_9_8p r h11)
    (cut6_10_9_7p r h12)
    (cut6_9_z_10s r 9 h5)
    (cut6_8_9_us r 6 h6)
    (cut8_7_z_us r 6 8 h8)
    (cut8_10_z_up r 6 7 h14)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h10)

theorem seed29334 (r : Model) : Yes (asgn r) (seeds 29334) :=
  moveClause r 29334 (sparseMask 0x1901a301aa01c0024502c202d4043f04d804ea08f60921093d096e09e109f90b11309330973099309d31b731b931ef3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 1 3 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_3_9_up r 1 h21)
    (cut8_9_z_up r 9 3 h24)
    (cut0_8_z_9s r 8 h8)
    (cut0_1_8_us r 0 h12)
    (cut0_3_8_us r 1 h11)
    (cut0_9_8_us r 3 h7)
    (cut1_8_z_9s r 0 h6)
    (cut1_0_z_8s r 0 h10)
    (cut1_3_z_us r 0 1 h15)
    (cut1_9_z_us r 0 3 h14)
    (cut3_8_z_9s r 1 h5)
    (cut3_0_z_8s r 1 h9)
    (cut3_1_z_us r 1 0 h16)
    (cut3_9_z_us r 1 3 h13)
    (cut9_8_z_up r 3 9 h23)
    (cut9_0_z_up r 3 8 h18)
    (cut9_1_z_up r 3 0 h20)
    (cut9_3_z_up r 3 1 h22)

theorem seed29335 (r : Model) : Yes (asgn r) (seeds 29335) :=
  moveClause r 29335 (sparseMask 0x1901a601a7024502c0043f04d6099109a909d009e109f90b15309330973099309d31bf31c1322332ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 0 1 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_10_up r 8 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_3_10_up r 1 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut0_8_z_10s r 8 h8)
    (cut0_1_8_us r 0 h12)
    (cut0_3_8_us r 1 h11)
    (cut0_10_8_us r 3 h7)
    (cut1_8_z_10s r 0 h6)
    (cut1_0_z_8s r 0 h10)
    (cut1_3_z_us r 0 1 h15)
    (cut1_10_z_us r 0 3 h14)
    (cut3_8_z_10s r 1 h5)
    (cut3_0_z_8s r 1 h9)
    (cut3_1_z_us r 1 0 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut10_8_z_up r 3 10)
    (cut10_0_z_up r 3 8)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)

theorem seed29336 (r : Model) : Yes (asgn r) (seeds 29336) :=
  moveClause r 29336 (sparseMask 0x1901a301aa01c0037503d003e2056305da05ec08f6092f094b096e0a5d0a7d0b713095309b30c330c531b731b931f132ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 2 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_2_9_up r 0 h19)
    (cut8_4_9_up r 2 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut0_8_z_9s r 8 h8)
    (cut0_2_8_us r 0 h12)
    (cut0_4_8_us r 2 h10)
    (cut0_9_8_us r 4 h7)
    (cut2_8_z_9s r 0 h6)
    (cut2_0_z_8s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_9_z_us r 0 4 h14)
    (cut4_8_z_9s r 2 h5)
    (cut4_0_z_8s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut9_8_z_up r 4 9 h23)
    (cut9_0_z_up r 4 8 h18)
    (cut9_2_z_up r 4 0 h20)
    (cut9_4_z_up r 4 2 h22)

theorem seed29337 (r : Model) : Yes (asgn r) (seeds 29337) :=
  moveClause r 29337 (sparseMask 0x1901a301aa01c0038f03d003e2065506c006d008f608fd0957096e0a5d0a8b3095309b30f330fb310331b731f133813383) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6893 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6573 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 2 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_2_9_up r 0 h19)
    (cut8_5_9_up r 2 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut0_8_z_9s r 8 h8)
    (cut0_2_8_us r 0 h13)
    (cut0_5_8_us r 2 h11)
    (cut0_9_8_5s r h6)
    (cut2_8_z_9s r 0 h7)
    (cut2_0_z_8s r 0 h12)
    (cut2_5_z_us r 0 2 h15)
    (cut2_9_z_5s r 0 h9)
    (cut5_8_z_9s r 2 h5)
    (cut5_0_z_8s r 2 h10)
    (cut5_2_z_us r 2 0 h16)
    (cut5_9_z_us r 2 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_0_z_up r 5 8 h18)
    (cut9_2_z_up r 5 0 h20)
    (cut9_5_z_up r 5 2 h22)

theorem seed29338 (r : Model) : Yes (asgn r) (seeds 29338) :=
  moveClause r 29338 (sparseMask 0x1901a601a7038f03ce065506be097109bf09d00a5d0a8b3095309b30f330fb310d31bf322533953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6903 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 0 2 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_10_up r 8 h17)
    (cut8_2_10_up r 0 h18)
    (cut8_5_10_up r 2 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut0_8_z_10s r 8 h8)
    (cut0_2_8_us r 0 h13)
    (cut0_5_8_us r 2 h11)
    (cut0_10_8_5s r h6)
    (cut2_8_z_10s r 0 h7)
    (cut2_0_z_8s r 0 h12)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h9)
    (cut5_8_z_10s r 2 h5)
    (cut5_0_z_8s r 2 h10)
    (cut5_2_z_us r 2 0 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_0_z_up r 5 8)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)

theorem seed29339 (r : Model) : Yes (asgn r) (seeds 29339) :=
  moveClause r 29339 (sparseMask 0x1901a601a7049704d6066d06be097109bf09d00ac10aed3097309d30f330fb31bf323b32ab33953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6903 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 0 3 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_10_up r 8 h17)
    (cut8_3_10_up r 0 h18)
    (cut8_5_10_up r 3 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut0_8_z_10s r 8 h9)
    (cut0_3_8_us r 0 h13)
    (cut0_5_8_us r 3 h11)
    (cut0_10_8_5s r h6)
    (cut3_8_z_10s r 0 h7)
    (cut3_0_z_8s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h8)
    (cut5_8_z_10s r 3 h5)
    (cut5_0_z_8s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_0_z_up r 5 8)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)

theorem seed29340 (r : Model) : Yes (asgn r) (seeds 29340) :=
  moveClause r 29340 (sparseMask 0x1901a301aa01c004af04d804ea07450790079e08f609010961096e0ac10af93097309d3133313b31b7324d329333fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6738 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 3 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_6_9_up r 3 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut0_8_z_9s r 8 h9)
    (cut0_3_8_us r 0 h13)
    (cut0_6_8_us r 3 h11)
    (cut0_9_8_6s r h6)
    (cut3_8_z_9s r 0 h7)
    (cut3_0_z_8s r 0 h12)
    (cut3_6_z_us r 0 3 h15)
    (cut3_9_z_6s r 0 h8)
    (cut6_8_z_9s r 3 h5)
    (cut6_0_z_8s r 3 h10)
    (cut6_3_z_us r 3 0 h16)
    (cut6_9_z_us r 3 6 h14)
    (cut9_8_z_up r 6 9 h23)
    (cut9_0_z_up r 6 8 h18)
    (cut9_3_z_up r 6 0 h20)
    (cut9_6_z_up r 6 3 h22)

theorem seed29341 (r : Model) : Yes (asgn r) (seeds 29341) :=
  moveClause r 29341 (sparseMask 0x1901a301aa01c005b105da05ec075b0790079e08f609010961096e0b230b5930c330c53133313b31b732c132ef33fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6796 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 4 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_4_9_up r 0 h19)
    (cut8_6_9_up r 4 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut0_8_z_9s r 8 h9)
    (cut0_4_8_us r 0 h13)
    (cut0_6_8_us r 4 h11)
    (cut0_9_8_6s r h6)
    (cut4_8_z_9s r 0 h7)
    (cut4_0_z_8s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_9_z_6s r 0 h8)
    (cut6_8_z_9s r 4 h5)
    (cut6_0_z_8s r 4 h10)
    (cut6_4_z_us r 4 0 h16)
    (cut6_9_z_us r 4 6 h14)
    (cut9_8_z_up r 6 9 h23)
    (cut9_0_z_up r 6 8 h18)
    (cut9_4_z_up r 6 0 h20)
    (cut9_6_z_up r 6 4 h22)

theorem seed29342 (r : Model) : Yes (asgn r) (seeds 29342) :=
  moveClause r 29342 (sparseMask 0x1901a601a705b105d8075b078e097509c709d00b230b5930c330c53133313b31bf32c332ff340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 0 4 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_10_up r 8 h17)
    (cut8_4_10_up r 0 h18)
    (cut8_6_10_up r 4 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut0_8_z_10s r 8 h9)
    (cut0_4_8_us r 0 h13)
    (cut0_6_8_us r 4 h11)
    (cut0_10_8_6s r h6)
    (cut4_8_z_10s r 0 h7)
    (cut4_0_z_8s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_10_z_6s r 0 h8)
    (cut6_8_z_10s r 4 h5)
    (cut6_0_z_8s r 4 h10)
    (cut6_4_z_us r 4 0 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut10_8_z_up r 6 10)
    (cut10_0_z_up r 6 8)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)

theorem seed29343 (r : Model) : Yes (asgn r) (seeds 29343) :=
  moveClause r 29343 (sparseMask 0x1901a301aa01c001df028102c202d4063d06c006d008f60957096e0a490b8130f330fb310131b731b9338334ab34ad352b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7105 r) rfl
  let h6 := neg h (eq7042 r) rfl
  let h7 := neg h (eq7041 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 0 5 1 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_0_9_up r 8 h17)
    (cut8_5_9_up r 0 h21)
    (cut8_1_9_up r 5 h19)
    (cut8_9_z_up r 9 1 h24)
    (cut0_8_z_9s r 8 h10)
    (cut0_5_8_us r 0 h13)
    (cut0_1_8_5s r h7)
    (cut0_9_8_us r 1 h9)
    (cut5_8_z_9s r 0 h8)
    (cut5_0_z_8s r 0 h12)
    (cut5_1_z_us r 0 5 h16)
    (cut5_9_z_us r 0 1 h14)
    (cut1_8_5_9s r h5)
    (cut1_0_5_8s r h6)
    (cut1_5_z_us r 5 0 h15)
    (cut1_9_5_us r 1 h11)
    (cut9_8_z_up r 1 9 h23)
    (cut9_0_z_up r 1 8 h18)
    (cut9_5_z_up r 1 0 h22)
    (cut9_1_z_up r 1 5 h20)

theorem seed29344 (r : Model) : Yes (asgn r) (seeds 29344) :=
  moveClause r 29344 (sparseMask 0x4b00dd01a301aa01c002c202d4042304d804ea08f60913093d096e0a4f0ac10b1130933099318f319331b731bb31ef3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 0 3 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_0_9_up r 1 h17)
    (cut8_3_9_up r 0 h21)
    (cut8_9_z_up r 9 3 h24)
    (cut1_8_z_9s r 8 h6)
    (cut1_0_8_us r 1 h11)
    (cut1_3_8_us r 0 h10)
    (cut1_9_8_us r 3 h7)
    (cut0_8_z_9s r 1 h8)
    (cut0_1_z_8s r 1 h12)
    (cut0_3_z_us r 1 0 h15)
    (cut0_9_z_us r 1 3 h14)
    (cut3_8_z_9s r 0 h5)
    (cut3_1_z_8s r 0 h9)
    (cut3_0_z_us r 0 1 h16)
    (cut3_9_z_us r 0 3 h13)
    (cut9_8_z_up r 3 9 h23)
    (cut9_1_z_up r 3 8 h20)
    (cut9_0_z_up r 3 1 h18)
    (cut9_3_z_up r 3 0 h22)

theorem seed29345 (r : Model) : Yes (asgn r) (seeds 29345) :=
  moveClause r 29345 (sparseMask 0x4b011701a301aa01c002c202d4052b05da05ec08f60913094b096e0a4f0b230b71309330993197319b31b731bb31ef32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 0 4 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_0_9_up r 1 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut1_8_z_9s r 8 h6)
    (cut1_0_8_us r 1 h11)
    (cut1_4_8_us r 0 h10)
    (cut1_9_8_us r 4 h7)
    (cut0_8_z_9s r 1 h8)
    (cut0_1_z_8s r 1 h12)
    (cut0_4_z_us r 1 0 h15)
    (cut0_9_z_us r 1 4 h14)
    (cut4_8_z_9s r 0 h5)
    (cut4_1_z_8s r 0 h9)
    (cut4_0_z_us r 0 1 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut9_8_z_up r 4 9 h23)
    (cut9_1_z_up r 4 8 h20)
    (cut9_0_z_up r 4 1 h18)
    (cut9_4_z_up r 4 0 h22)

theorem seed29346 (r : Model) : Yes (asgn r) (seeds 29346) :=
  moveClause r 29346 (sparseMask 0x4b014501a301aa01c002c202d4062506c006d008f608fd0957096e0a4f0b813093309930ff319f31a331b731ef33833517) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7095 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 0 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_0_9_up r 1 h17)
    (cut8_5_9_up r 0 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut1_8_z_9s r 8 h7)
    (cut1_0_8_us r 1 h12)
    (cut1_5_8_us r 0 h10)
    (cut1_9_8_5s r h5)
    (cut0_8_z_9s r 1 h8)
    (cut0_1_z_8s r 1 h13)
    (cut0_5_z_us r 1 0 h15)
    (cut0_9_z_5s r 1 h11)
    (cut5_8_z_9s r 0 h6)
    (cut5_1_z_8s r 0 h9)
    (cut5_0_z_us r 0 1 h16)
    (cut5_9_z_us r 0 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_1_z_up r 5 8 h20)
    (cut9_0_z_up r 5 1 h18)
    (cut9_5_z_up r 5 0 h22)

theorem seed29347 (r : Model) : Yes (asgn r) (seeds 29347) :=
  moveClause r 29347 (sparseMask 0x4b016d01a301aa01c002c202d407030790079e08f609010961096e0a4f0bc730933099313f31a731ab31b731ef33ff361f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7227 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 0 6 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_0_9_up r 1 h17)
    (cut8_6_9_up r 0 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut1_8_z_9s r 8 h7)
    (cut1_0_8_us r 1 h12)
    (cut1_6_8_us r 0 h10)
    (cut1_9_8_6s r h5)
    (cut0_8_z_9s r 1 h8)
    (cut0_1_z_8s r 1 h13)
    (cut0_6_z_us r 1 0 h15)
    (cut0_9_z_6s r 1 h11)
    (cut6_8_z_9s r 0 h6)
    (cut6_1_z_8s r 0 h9)
    (cut6_0_z_us r 0 1 h16)
    (cut6_9_z_us r 0 6 h14)
    (cut9_8_z_up r 6 9 h23)
    (cut9_1_z_up r 6 8 h20)
    (cut9_0_z_up r 6 1 h18)
    (cut9_6_z_up r 6 0 h22)

theorem seed29348 (r : Model) : Yes (asgn r) (seeds 29348) :=
  moveClause r 29348 (sparseMask 0x4b016d01a601a702c00703078e097509c709d00a4f0bc730933099314931a731ab31bf3223340d3621) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 0 6 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h18)
    (cut8_0_10_up r 1 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut1_8_z_10s r 8 h7)
    (cut1_0_8_us r 1 h12)
    (cut1_6_8_us r 0 h10)
    (cut1_10_8_6s r h5)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h13)
    (cut0_6_z_us r 1 0 h15)
    (cut0_10_z_6s r 1 h11)
    (cut6_8_z_10s r 0 h6)
    (cut6_1_z_8s r 0 h9)
    (cut6_0_z_us r 0 1 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut10_8_z_up r 6 10)
    (cut10_1_z_up r 6 8)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)

theorem seed29349 (r : Model) : Yes (asgn r) (seeds 29349) :=
  moveClause r 29349 (sparseMask 0x4b018f01a301aa01c002c202d407cb084a085608ee08f609050969096e0a4f0c0b30933099317d31af31b331b731ef3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 0 7 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h18)
    (cut8_0_9_up r 1 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut1_8_z_9s r 8 h6)
    (cut1_0_8_us r 1 h11)
    (cut1_7_8_us r 0 h9)
    (cut1_9_8_7s r h5)
    (cut0_8_z_9s r 1 h7)
    (cut0_1_z_8s r 1 h12)
    (cut0_7_z_us r 1 0 h14)
    (cut0_9_z_7s r 1 h10)
    (cut7_8_z_9p r 0 h22)
    (cut7_1_z_8s r 0 h8)
    (cut7_0_z_us r 0 1 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_1_z_up r 7 8 h19)
    (cut9_0_z_up r 7 1 h17)
    (cut9_7_z_up r 7 0 h21)

theorem seed29350 (r : Model) : Yes (asgn r) (seeds 29350) :=
  moveClause r 29350 (sparseMask 0x4b00a301a301aa01c002c202d4031503d003e208f60913092f096e09d109e30c8d3093309931b731bb31ef31f132673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 2 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_2_9_up r 1 h21)
    (cut8_0_9_up r 2 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut1_8_z_9s r 8 h8)
    (cut1_2_8_us r 1 h6)
    (cut1_0_8_us r 2 h11)
    (cut1_9_8_us r 0 h9)
    (cut2_8_z_9s r 1 h7)
    (cut2_1_z_8s r 1 h5)
    (cut2_0_z_us r 1 2 h16)
    (cut2_9_z_us r 1 0 h13)
    (cut0_8_z_9s r 2 h10)
    (cut0_1_z_8s r 2 h12)
    (cut0_2_z_us r 2 1 h15)
    (cut0_9_z_us r 2 0 h14)
    (cut9_8_z_up r 0 9 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut9_2_z_up r 0 1 h22)
    (cut9_0_z_up r 0 2 h18)

theorem seed29351 (r : Model) : Yes (asgn r) (seeds 29351) :=
  moveClause r 29351 (sparseMask 0x4b01a302c202d4035303d003e2045b04d804ea08f6092f093d096e09e30a6d0b11318f319331bb31ef31f1326732693293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 2 3 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_2_9_up r 1 h19)
    (cut8_3_9_up r 2 h21)
    (cut8_9_z_up r 9 3 h24)
    (cut1_8_z_9s r 8 h9)
    (cut1_2_8_us r 1 h7)
    (cut1_3_8_us r 2 h12)
    (cut1_9_8_us r 3 h10)
    (cut2_8_z_9s r 1 h8)
    (cut2_1_z_8s r 1 h6)
    (cut2_3_z_us r 1 2 h15)
    (cut2_9_z_us r 1 3 h14)
    (cut3_8_z_9s r 2 h5)
    (cut3_1_z_8s r 2 h11)
    (cut3_2_z_us r 2 1 h16)
    (cut3_9_z_us r 2 3 h13)
    (cut9_8_z_up r 3 9 h23)
    (cut9_1_z_up r 3 8 h18)
    (cut9_2_z_up r 3 1 h20)
    (cut9_3_z_up r 3 2 h22)

theorem seed29352 (r : Model) : Yes (asgn r) (seeds 29352) :=
  moveClause r 29352 (sparseMask 0x4b01a302c202d4037503d003e2056305da05ec08f6092f094b096e09e30a7d0b713197319b31bb31ef31f13267326932ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 2 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_2_9_up r 1 h19)
    (cut8_4_9_up r 2 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut1_8_z_9s r 8 h9)
    (cut1_2_8_us r 1 h7)
    (cut1_4_8_us r 2 h12)
    (cut1_9_8_us r 4 h10)
    (cut2_8_z_9s r 1 h8)
    (cut2_1_z_8s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_9_z_us r 1 4 h14)
    (cut4_8_z_9s r 2 h5)
    (cut4_1_z_8s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut9_8_z_up r 4 9 h23)
    (cut9_1_z_up r 4 8 h18)
    (cut9_2_z_up r 4 1 h20)
    (cut9_4_z_up r 4 2 h22)

theorem seed29353 (r : Model) : Yes (asgn r) (seeds 29353) :=
  moveClause r 29353 (sparseMask 0x4b01a702c0037503ce056305d8099d09b509d009e30a7d0b753197319b31c3322332253267326932ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 2 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h17)
    (cut8_2_10_up r 1 h18)
    (cut8_4_10_up r 2 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut1_8_z_10s r 8 h9)
    (cut1_2_8_us r 1 h7)
    (cut1_4_8_us r 2 h12)
    (cut1_10_8_us r 4 h10)
    (cut2_8_z_10s r 1 h8)
    (cut2_1_z_8s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_10_z_us r 1 4 h14)
    (cut4_8_z_10s r 2 h5)
    (cut4_1_z_8s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut10_8_z_up r 4 10)
    (cut10_1_z_up r 4 8)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)

theorem seed29354 (r : Model) : Yes (asgn r) (seeds 29354) :=
  moveClause r 29354 (sparseMask 0x4b01a302c202d4038f03d003e2065506c006d008f608fd0957096e09e30a8b3103319f31a331ef31f13267326933833517) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7095 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 2 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_2_9_up r 1 h19)
    (cut8_5_9_up r 2 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut1_8_z_9s r 8 h10)
    (cut1_2_8_us r 1 h8)
    (cut1_5_8_us r 2 h12)
    (cut1_9_8_5s r h5)
    (cut2_8_z_9s r 1 h9)
    (cut2_1_z_8s r 1 h7)
    (cut2_5_z_us r 1 2 h15)
    (cut2_9_z_5s r 1 h13)
    (cut5_8_z_9s r 2 h6)
    (cut5_1_z_8s r 2 h11)
    (cut5_2_z_us r 2 1 h16)
    (cut5_9_z_us r 2 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_1_z_up r 5 8 h18)
    (cut9_2_z_up r 5 1 h20)
    (cut9_5_z_up r 5 2 h22)

theorem seed29355 (r : Model) : Yes (asgn r) (seeds 29355) :=
  moveClause r 29355 (sparseMask 0x4b01a302c203d0090f099d09e30ab331c331ef31f1322932673269382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq489 r) rfl
  fiveTestAdj r.q 8 1 2 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_2_9_up r 1 h14)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h10)
    (cut1_2_8_us r 1 h7)
    (cut1_10_8_us r 2 h11)
    (cut1_9_8_10s r h5)
    (cut2_8_z_9s r 1 h9)
    (cut2_1_z_8s r 1 h6)
    (cut2_10_z_us r 1 2 h12)
    (cut2_9_z_10s r 1 h8)
    (cut10_8_z_up r 2 9)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_9_z_up r 2 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)

theorem seed29356 (r : Model) : Yes (asgn r) (seeds 29356) :=
  moveClause r 29356 (sparseMask 0x4b01a302c202d4049704d804ea066d06c006d008f608fd0957096e09f90aed318f3193319f31a331ef3239329333833517) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7095 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6728 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 3 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_3_9_up r 1 h19)
    (cut8_5_9_up r 3 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut1_8_z_9s r 8 h9)
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut1_9_8_5s r h5)
    (cut3_8_z_9s r 1 h7)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h15)
    (cut3_9_z_5s r 1 h8)
    (cut5_8_z_9s r 3 h6)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h16)
    (cut5_9_z_us r 3 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_1_z_up r 5 8 h18)
    (cut9_3_z_up r 5 1 h20)
    (cut9_5_z_up r 5 3 h22)

theorem seed29357 (r : Model) : Yes (asgn r) (seeds 29357) :=
  moveClause r 29357 (sparseMask 0x4b01a702c0049704d6066d06be097109bf09d009f90aed318f3193319f31a33223323b32ab33973519) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7096 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 3 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h17)
    (cut8_3_10_up r 1 h18)
    (cut8_5_10_up r 3 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut1_8_z_10s r 8 h9)
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut1_10_8_5s r h5)
    (cut3_8_z_10s r 1 h7)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h8)
    (cut5_8_z_10s r 3 h6)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_1_z_up r 5 8)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)

theorem seed29358 (r : Model) : Yes (asgn r) (seeds 29358) :=
  moveClause r 29358 (sparseMask 0x4b01a302c202d404c504d804ea0807084a085608ee08f609050969096e09f90b03318f319331af31b331ef326332933723) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 3 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h16)
    (cut8_3_9_up r 1 h18)
    (cut8_7_9_up r 3 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut1_8_z_9s r 8 h8)
    (cut1_3_8_us r 1 h12)
    (cut1_7_8_us r 3 h10)
    (cut1_9_8_7s r h5)
    (cut3_8_z_9s r 1 h6)
    (cut3_1_z_8s r 1 h11)
    (cut3_7_z_us r 1 3 h14)
    (cut3_9_z_7s r 1 h7)
    (cut7_8_z_9p r 3 h22)
    (cut7_1_z_8s r 3 h9)
    (cut7_3_z_us r 3 1 h15)
    (cut7_9_z_us r 3 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_1_z_up r 7 8 h17)
    (cut9_3_z_up r 7 1 h19)
    (cut9_7_z_up r 7 3 h21)

theorem seed29359 (r : Model) : Yes (asgn r) (seeds 29359) :=
  moveClause r 29359 (sparseMask 0x4b01a302c204d8090f09a909f90b15318f319331c331ef329332ad382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 8 1 3 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_3_9_up r 1 h14)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h8)
    (cut1_3_8_us r 1 h11)
    (cut1_10_8_us r 3 h9)
    (cut1_9_8_10s r h5)
    (cut3_8_z_9s r 1 h7)
    (cut3_1_z_8s r 1 h10)
    (cut3_10_z_us r 1 3 h12)
    (cut3_9_z_10s r 1 h6)
    (cut10_8_z_up r 3 9)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_9_z_up r 3 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)

theorem seed29360 (r : Model) : Yes (asgn r) (seeds 29360) :=
  moveClause r 29360 (sparseMask 0x4b011701a301aa01c002c202d4052b05da05ec08f60913094b096e09fd0a0d0c8d309330993197319b31b731bb31ef32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 4 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h19)
    (cut8_4_9_up r 1 h21)
    (cut8_0_9_up r 4 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut1_8_z_9s r 8 h6)
    (cut1_4_8_us r 1 h10)
    (cut1_0_8_us r 4 h11)
    (cut1_9_8_us r 0 h7)
    (cut4_8_z_9s r 1 h5)
    (cut4_1_z_8s r 1 h9)
    (cut4_0_z_us r 1 4 h16)
    (cut4_9_z_us r 1 0 h13)
    (cut0_8_z_9s r 4 h8)
    (cut0_1_z_8s r 4 h12)
    (cut0_4_z_us r 4 1 h15)
    (cut0_9_z_us r 4 0 h14)
    (cut9_8_z_up r 0 9 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut9_4_z_up r 0 1 h22)
    (cut9_0_z_up r 0 4 h18)

theorem seed29361 (r : Model) : Yes (asgn r) (seeds 29361) :=
  moveClause r 29361 (sparseMask 0x4b01a302c202d405b105da05ec075b0790079e08f609010961096e0a0d0b593197319b31a731ab31ef32c132ef33ff361f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7227 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6796 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6649 r) rfl
  let h13 := neg h (eq6647 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 4 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_4_9_up r 1 h19)
    (cut8_6_9_up r 4 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut1_8_z_9s r 8 h9)
    (cut1_4_8_us r 1 h13)
    (cut1_6_8_us r 4 h11)
    (cut1_9_8_6s r h5)
    (cut4_8_z_9s r 1 h7)
    (cut4_1_z_8s r 1 h12)
    (cut4_6_z_us r 1 4 h15)
    (cut4_9_z_6s r 1 h8)
    (cut6_8_z_9s r 4 h6)
    (cut6_1_z_8s r 4 h10)
    (cut6_4_z_us r 4 1 h16)
    (cut6_9_z_us r 4 6 h14)
    (cut9_8_z_up r 6 9 h23)
    (cut9_1_z_up r 6 8 h18)
    (cut9_4_z_up r 6 1 h20)
    (cut9_6_z_up r 6 4 h22)

theorem seed29362 (r : Model) : Yes (asgn r) (seeds 29362) :=
  moveClause r 29362 (sparseMask 0x4b01a302c202d405c705da05ec081b084a085608ee08f609050969096e0a0d0b633197319b31af31b331ef32cf32ef3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 4 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h16)
    (cut8_4_9_up r 1 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut1_8_z_9s r 8 h8)
    (cut1_4_8_us r 1 h12)
    (cut1_7_8_us r 4 h10)
    (cut1_9_8_7s r h5)
    (cut4_8_z_9s r 1 h6)
    (cut4_1_z_8s r 1 h11)
    (cut4_7_z_us r 1 4 h14)
    (cut4_9_z_7s r 1 h7)
    (cut7_8_z_9p r 4 h22)
    (cut7_1_z_8s r 4 h9)
    (cut7_4_z_us r 4 1 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_1_z_up r 7 8 h17)
    (cut9_4_z_up r 7 1 h19)
    (cut9_7_z_up r 7 4 h21)

theorem seed29363 (r : Model) : Yes (asgn r) (seeds 29363) :=
  moveClause r 29363 (sparseMask 0x4b01a302c205da090f09b50a0d0b753197319b31c331ef32ef3301382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 8 1 4 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_4_9_up r 1 h14)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h8)
    (cut1_4_8_us r 1 h11)
    (cut1_10_8_us r 4 h9)
    (cut1_9_8_10s r h5)
    (cut4_8_z_9s r 1 h7)
    (cut4_1_z_8s r 1 h10)
    (cut4_10_z_us r 1 4 h12)
    (cut4_9_z_10s r 1 h6)
    (cut10_8_z_up r 4 9)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)

theorem seed29364 (r : Model) : Yes (asgn r) (seeds 29364) :=
  moveClause r 29364 (sparseMask 0x4b01a702c0069b06be06e7076f078e097509c709d00a1d319f31a331ab3223334d3397340d35133621) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq7093 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 5 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h18)
    (cut8_6_10_up r 5 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut1_8_z_10s r 8 h10)
    (cut1_5_8_us r 1 h13)
    (cut1_6_8_5s r h6)
    (cut1_10_8_6s r h5)
    (cut5_8_z_10s r 1 h8)
    (cut5_1_z_8s r 1 h12)
    (cut5_6_z_us r 1 5 h15)
    (cut5_10_z_6s r 1 h9)
    (cut6_8_z_10s r 5 h7)
    (cut6_1_z_8s r 5 h11)
    (cut6_5_z_us r 5 1 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut10_8_z_up r 6 10)
    (cut10_1_z_up r 6 8)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)

theorem seed29365 (r : Model) : Yes (asgn r) (seeds 29365) :=
  moveClause r 29365 (sparseMask 0x4b01a302c206c0090f097109bf0a1d319f31a331ef3383339b3519382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7096 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAdj r.q 8 1 5 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_5_9_up r 1 h14)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h9)
    (cut1_5_8_us r 1 h11)
    (cut1_10_8_5s r h6)
    (cut1_9_8_10s r h5)
    (cut5_8_z_9s r 1 h8)
    (cut5_1_z_8s r 1 h10)
    (cut5_10_z_us r 1 5 h12)
    (cut5_9_z_10s r 1 h7)
    (cut10_8_z_up r 5 9)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)
    (cut10_9_z_up r 5 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)

theorem seed29366 (r : Model) : Yes (asgn r) (seeds 29366) :=
  moveClause r 29366 (sparseMask 0x4b01a302c202d4050f05b105da05ec075b0790079e08f60961096e0a2b0b7131a731ab31bb31ef32c133ff3615361736e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7223 r) rfl
  let h7 := neg h (eq7222 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 6 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h17)
    (cut8_6_9_up r 1 h21)
    (cut8_4_9_up r 6 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut1_8_z_9s r 8 h10)
    (cut1_6_8_us r 1 h13)
    (cut1_4_8_6s r h7)
    (cut1_9_8_us r 4 h11)
    (cut6_8_z_9s r 1 h8)
    (cut6_1_z_8s r 1 h12)
    (cut6_4_z_us r 1 6 h16)
    (cut6_9_z_us r 1 4 h14)
    (cut4_8_6_9s r h5)
    (cut4_1_6_8s r h6)
    (cut4_6_z_us r 6 1 h15)
    (cut4_9_6_us r 4 h9)
    (cut9_8_z_up r 4 9 h23)
    (cut9_1_z_up r 4 8 h18)
    (cut9_6_z_up r 4 1 h22)
    (cut9_4_z_up r 4 6 h20)

theorem seed29367 (r : Model) : Yes (asgn r) (seeds 29367) :=
  moveClause r 29367 (sparseMask 0x4b01a702c00609069b06be076f078e097109c709d00a2b31a731ab3223334d340d35193619361b370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq7096 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 6 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h17)
    (cut8_6_10_up r 1 h19)
    (cut8_5_10_up r 6 h18)
    (cut8_10_z_up r 10 5 h20)
    (cut1_8_z_10s r 8 h11)
    (cut1_6_8_us r 1 h13)
    (cut1_5_8_6s r h7)
    (cut1_10_8_5s r h8)
    (cut6_8_z_10s r 1 h9)
    (cut6_1_z_8s r 1 h12)
    (cut6_5_z_us r 1 6 h16)
    (cut6_10_z_us r 1 5 h14)
    (cut5_8_6_10s r h5)
    (cut5_1_6_8s r h6)
    (cut5_6_z_us r 6 1 h15)
    (cut5_10_6_us r 5 h10)
    (cut10_8_z_up r 5 10)
    (cut10_1_z_up r 5 8)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)

theorem seed29368 (r : Model) : Yes (asgn r) (seeds 29368) :=
  moveClause r 29368 (sparseMask 0x4b01a302c20790090f097509c70a2b31a731ab31ef33ff34113621382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7228 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTestAdj r.q 8 1 6 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_6_9_up r 1 h14)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h9)
    (cut1_6_8_us r 1 h11)
    (cut1_10_8_6s r h6)
    (cut1_9_8_10s r h5)
    (cut6_8_z_9s r 1 h8)
    (cut6_1_z_8s r 1 h10)
    (cut6_10_z_us r 1 6 h12)
    (cut6_9_z_10s r 1 h7)
    (cut10_8_z_up r 6 9)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_9_z_up r 6 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)

theorem seed29369 (r : Model) : Yes (asgn r) (seeds 29369) :=
  moveClause r 29369 (sparseMask 0x4b01a302c202d406ed07810790079e083d084a085608e208ee08f609010969096e0a3731af31b331ef33e3361f371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7227 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 7 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h15)
    (cut8_7_9_up r 1 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut1_8_z_9s r 8 h9)
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_9_8_6s r h7)
    (cut7_8_z_9p r 1 h22)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_9_z_us r 1 6 h12)
    (cut6_8_7_9p r h21)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_9_7_us r 6 h8)
    (cut9_8_z_up r 6 9 h23)
    (cut9_1_z_up r 6 8 h16)
    (cut9_7_z_up r 6 1 h20)
    (cut9_6_z_up r 6 7 h18)

theorem seed29370 (r : Model) : Yes (asgn r) (seeds 29370) :=
  moveClause r 29370 (sparseMask 0x4b01a702c006ed0781078e083d084808e008ec097509cd09d00a3731af31b3322333e73621371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 7 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h15)
    (cut8_7_10_up r 1 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut1_8_z_10s r 8 h9)
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_10_8_6s r h7)
    (cut7_8_z_10p r 1 h19)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_10_z_us r 1 6 h12)
    (cut6_8_7_10p r h18)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_10_7_us r 6 h8)
    (cut10_8_z_up r 6 10)
    (cut10_1_z_up r 6 8)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)

theorem seed29371 (r : Model) : Yes (asgn r) (seeds 29371) :=
  moveClause r 29371 (sparseMask 0x4b01a302c2084a08ee090f0966097909cd0a3731af31b331ef3725382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7358 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq354 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 8 1 7 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_1_9_up r 8 h11)
    (cut8_7_9_up r 1 h12)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)
    (cut1_8_z_9s r 8 h7)
    (cut1_7_8_us r 1 h9)
    (cut1_10_8_7s r h6)
    (cut1_9_8_10s r h5)
    (cut7_8_z_9p r 1 h13)
    (cut7_1_z_8s r 1 h8)
    (cut7_10_z_us r 1 7 h10)
    (cut7_9_z_10p r 1 h14)
    (cut10_8_z_up r 7 9)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)
    (cut10_9_z_up r 7 10)
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)

theorem seed29372 (r : Model) : Yes (asgn r) (seeds 29372) :=
  moveClause r 29372 (sparseMask 0x4b01a702c002d4052105ec094b09d00a490b7531bb31c3322332f13807380938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 9 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h13)
    (cut8_9_10_up r 1)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)
    (cut1_8_z_10s r 8 h9)
    (cut1_9_8_us r 1 h11)
    (cut1_4_8_9s r h7)
    (cut1_10_8_us r 4 h10)
    (cut9_8_z_10p r 1)
    (cut9_1_z_up r 1 8 h14)
    (cut9_4_z_up r 1 9 h15)
    (cut9_10_z_up r 1 4)
    (cut4_8_9_10s r h5)
    (cut4_1_9_8s r h6)
    (cut4_9_z_us r 9 1 h12)
    (cut4_10_9_us r 4 h8)
    (cut10_8_z_up r 4 10)
    (cut10_1_z_up r 4 8)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)

theorem seed29373 (r : Model) : Yes (asgn r) (seeds 29373) :=
  moveClause r 29373 (sparseMask 0x4b01a702c002d406f9079e08de0961097509d00a4931bb322334033621380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq353 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 1 9 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_10_up r 8 h12)
    (cut8_9_10_up r 1)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)
    (cut1_8_z_10s r 8 h9)
    (cut1_9_8_us r 1 h10)
    (cut1_6_8_9s r h6)
    (cut1_10_8_6s r h7)
    (cut9_8_z_10p r 1)
    (cut9_1_z_up r 1 8 h13)
    (cut9_6_z_up r 1 9 h14)
    (cut9_10_z_up r 1 6)
    (cut6_8_9_10p r h15)
    (cut6_1_9_8s r h5)
    (cut6_9_z_us r 9 1 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_8_z_up r 6 10)
    (cut10_1_z_up r 6 8)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)

theorem seed29374 (r : Model) : Yes (asgn r) (seeds 29374) :=
  moveClause r 29374 (sparseMask 0x4b01a302c202d4052708f6096e09b50a4d0b7131bb31c331ef3301381f382138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 1 10 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_1_9_up r 8 h13)
    (cut8_10_9_up r 1)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)
    (cut1_8_z_9s r 8 h9)
    (cut1_10_8_us r 1 h10)
    (cut1_4_8_10s r h7)
    (cut1_9_8_us r 4 h11)
    (cut10_8_z_up r 1 9)
    (cut10_1_z_up r 1 8)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut4_8_10_9s r h5)
    (cut4_1_10_8s r h6)
    (cut4_10_z_us r 10 1 h12)
    (cut4_9_10_us r 4 h8)
    (cut9_8_z_up r 4 9 h15)
    (cut9_1_z_up r 4 8 h14)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)

theorem seed29375 (r : Model) : Yes (asgn r) (seeds 29375) :=
  moveClause r 29375 (sparseMask 0x9700dd01a301aa01c003d003e2042304d804ea08f60913093d096e09d10ac10b113095309b3191319531b731bd31f13293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 0 3 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_0_9_up r 2 h17)
    (cut8_3_9_up r 0 h21)
    (cut8_9_z_up r 9 3 h24)
    (cut2_8_z_9s r 8 h6)
    (cut2_0_8_us r 2 h11)
    (cut2_3_8_us r 0 h10)
    (cut2_9_8_us r 3 h7)
    (cut0_8_z_9s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut0_3_z_us r 2 0 h15)
    (cut0_9_z_us r 2 3 h14)
    (cut3_8_z_9s r 0 h5)
    (cut3_2_z_8s r 0 h9)
    (cut3_0_z_us r 0 2 h16)
    (cut3_9_z_us r 0 3 h13)
    (cut9_8_z_up r 3 9 h23)
    (cut9_2_z_up r 3 8 h20)
    (cut9_0_z_up r 3 2 h18)
    (cut9_3_z_up r 3 0 h22)

theorem seed29376 (r : Model) : Yes (asgn r) (seeds 29376) :=
  moveClause r 29376 (sparseMask 0x9700dd01a601a703ce042304d6098509a909d009d10ac10b153095309b3191319531bf31c5322532ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 0 3 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h18)
    (cut8_0_10_up r 2 h17)
    (cut8_3_10_up r 0 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut2_8_z_10s r 8 h6)
    (cut2_0_8_us r 2 h11)
    (cut2_3_8_us r 0 h10)
    (cut2_10_8_us r 3 h7)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut0_3_z_us r 2 0 h15)
    (cut0_10_z_us r 2 3 h14)
    (cut3_8_z_10s r 0 h5)
    (cut3_2_z_8s r 0 h9)
    (cut3_0_z_us r 0 2 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)

theorem seed29377 (r : Model) : Yes (asgn r) (seeds 29377) :=
  moveClause r 29377 (sparseMask 0x97014501a301aa01c003d003e2062506c006d008f608fd0957096e09d10b813095309b30ff31a131a531b731f13383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 0 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_0_9_up r 2 h17)
    (cut8_5_9_up r 0 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut2_8_z_9s r 8 h7)
    (cut2_0_8_us r 2 h12)
    (cut2_5_8_us r 0 h10)
    (cut2_9_8_5s r h5)
    (cut0_8_z_9s r 2 h8)
    (cut0_2_z_8s r 2 h13)
    (cut0_5_z_us r 2 0 h15)
    (cut0_9_z_5s r 2 h11)
    (cut5_8_z_9s r 0 h6)
    (cut5_2_z_8s r 0 h9)
    (cut5_0_z_us r 0 2 h16)
    (cut5_9_z_us r 0 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_2_z_up r 5 8 h20)
    (cut9_0_z_up r 5 2 h18)
    (cut9_5_z_up r 5 0 h22)

theorem seed29378 (r : Model) : Yes (asgn r) (seeds 29378) :=
  moveClause r 29378 (sparseMask 0x97014501a601a703ce062506be097109bf09d009d10b813095309b310931a131a531bf322533973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7140 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 0 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h18)
    (cut8_0_10_up r 2 h17)
    (cut8_5_10_up r 0 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut2_8_z_10s r 8 h7)
    (cut2_0_8_us r 2 h12)
    (cut2_5_8_us r 0 h10)
    (cut2_10_8_5s r h5)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h13)
    (cut0_5_z_us r 2 0 h15)
    (cut0_10_z_5s r 2 h11)
    (cut5_8_z_10s r 0 h6)
    (cut5_2_z_8s r 0 h9)
    (cut5_0_z_us r 0 2 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_2_z_up r 5 8)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)

theorem seed29379 (r : Model) : Yes (asgn r) (seeds 29379) :=
  moveClause r 29379 (sparseMask 0x97018f01a301aa01c003d003e207cb084a085608ee08f609050969096e09d10c0b3095309b317d31b131b531b731f13767) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 0 7 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h18)
    (cut8_0_9_up r 2 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut2_8_z_9s r 8 h6)
    (cut2_0_8_us r 2 h11)
    (cut2_7_8_us r 0 h9)
    (cut2_9_8_7s r h5)
    (cut0_8_z_9s r 2 h7)
    (cut0_2_z_8s r 2 h12)
    (cut0_7_z_us r 2 0 h14)
    (cut0_9_z_7s r 2 h10)
    (cut7_8_z_9p r 0 h22)
    (cut7_2_z_8s r 0 h8)
    (cut7_0_z_us r 0 2 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_2_z_up r 7 8 h19)
    (cut9_0_z_up r 7 2 h17)
    (cut9_7_z_up r 7 0 h21)

theorem seed29380 (r : Model) : Yes (asgn r) (seeds 29380) :=
  moveClause r 29380 (sparseMask 0x9701a601a701c003ce03e20913098109d10c8d3095309b31bd31bf31f532253841) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq498 r) rfl
  fiveTestAdj r.q 8 2 0 9 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h15)
    (cut8_0_10_up r 2 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut2_8_z_10s r 8 h6)
    (cut2_0_8_us r 2 h10)
    (cut2_9_8_us r 0 h9)
    (cut2_10_8_9s r h5)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h11)
    (cut0_9_z_us r 2 0 h12)
    (cut0_10_z_9s r 2 h7)
    (cut9_8_z_10p r 0)
    (cut9_2_z_up r 0 8 h16)
    (cut9_0_z_up r 0 2 h14)
    (cut9_10_z_up r 0 9)
    (cut10_8_z_up r 9 10)
    (cut10_2_z_up r 9 8)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)

theorem seed29381 (r : Model) : Yes (asgn r) (seeds 29381) :=
  moveClause r 29381 (sparseMask 0x9701a301aa03d0090f098509d10ccb3095309b31b731c531f131f33855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq489 r) rfl
  fiveTestAdj r.q 8 2 0 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h14)
    (cut8_0_9_up r 2 h13)
    (cut8_10_9_up r 0)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h7)
    (cut2_0_8_us r 2 h10)
    (cut2_10_8_us r 0 h8)
    (cut2_9_8_10s r h5)
    (cut0_8_z_9s r 2 h9)
    (cut0_2_z_8s r 2 h11)
    (cut0_10_z_us r 2 0 h12)
    (cut0_9_z_10s r 2 h6)
    (cut10_8_z_up r 0 9)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)
    (cut10_9_z_up r 0 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)

theorem seed29382 (r : Model) : Yes (asgn r) (seeds 29382) :=
  moveClause r 29382 (sparseMask 0x9701a7024502c003ce043f04d6099109a909d009f90a5f0b153191319531c5322332253267326932ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 1 3 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h18)
    (cut8_1_10_up r 2 h17)
    (cut8_3_10_up r 1 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut2_8_z_10s r 8 h8)
    (cut2_1_8_us r 2 h6)
    (cut2_3_8_us r 1 h12)
    (cut2_10_8_us r 3 h10)
    (cut1_8_z_10s r 2 h9)
    (cut1_2_z_8s r 2 h7)
    (cut1_3_z_us r 2 1 h15)
    (cut1_10_z_us r 2 3 h14)
    (cut3_8_z_10s r 1 h5)
    (cut3_2_z_8s r 1 h11)
    (cut3_1_z_us r 1 2 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)

theorem seed29383 (r : Model) : Yes (asgn r) (seeds 29383) :=
  moveClause r 29383 (sparseMask 0x9701a3028102c202d403d003e2063d06c006d008f608fd0957096e0a1d0a5f310131a131a531ef31f1326732693383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 1 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_1_9_up r 2 h17)
    (cut8_5_9_up r 1 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut2_8_z_9s r 8 h9)
    (cut2_1_8_us r 2 h7)
    (cut2_5_8_us r 1 h12)
    (cut2_9_8_5s r h5)
    (cut1_8_z_9s r 2 h10)
    (cut1_2_z_8s r 2 h8)
    (cut1_5_z_us r 2 1 h15)
    (cut1_9_z_5s r 2 h13)
    (cut5_8_z_9s r 1 h6)
    (cut5_2_z_8s r 1 h11)
    (cut5_1_z_us r 1 2 h16)
    (cut5_9_z_us r 1 5 h14)
    (cut9_8_z_up r 5 9 h23)
    (cut9_2_z_up r 5 8 h20)
    (cut9_1_z_up r 5 2 h18)
    (cut9_5_z_up r 5 1 h22)

theorem seed29384 (r : Model) : Yes (asgn r) (seeds 29384) :=
  moveClause r 29384 (sparseMask 0x9701a7029902c003ce0719078e097509c709d00a2b0a5f314b31a931ad3223322532673269340d3671) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 1 6 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h18)
    (cut8_1_10_up r 2 h17)
    (cut8_6_10_up r 1 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut2_8_z_10s r 8 h9)
    (cut2_1_8_us r 2 h7)
    (cut2_6_8_us r 1 h12)
    (cut2_10_8_6s r h5)
    (cut1_8_z_10s r 2 h10)
    (cut1_2_z_8s r 2 h8)
    (cut1_6_z_us r 2 1 h15)
    (cut1_10_z_6s r 2 h13)
    (cut6_8_z_10s r 1 h6)
    (cut6_2_z_8s r 1 h11)
    (cut6_1_z_us r 1 2 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut10_8_z_up r 6 10)
    (cut10_2_z_up r 6 8)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)

theorem seed29385 (r : Model) : Yes (asgn r) (seeds 29385) :=
  moveClause r 29385 (sparseMask 0x9701a302af02c202d403d003e207df084a085608ee08f609050969096e0a370a5f317f31b131b531ef31f1326732693767) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 1 7 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h18)
    (cut8_1_9_up r 2 h16)
    (cut8_7_9_up r 1 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut2_8_z_9s r 8 h8)
    (cut2_1_8_us r 2 h6)
    (cut2_7_8_us r 1 h11)
    (cut2_9_8_7s r h5)
    (cut1_8_z_9s r 2 h9)
    (cut1_2_z_8s r 2 h7)
    (cut1_7_z_us r 2 1 h14)
    (cut1_9_z_7s r 2 h12)
    (cut7_8_z_9p r 1 h22)
    (cut7_2_z_8s r 1 h10)
    (cut7_1_z_us r 1 2 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_2_z_up r 7 8 h19)
    (cut9_1_z_up r 7 2 h17)
    (cut9_7_z_up r 7 1 h21)

theorem seed29386 (r : Model) : Yes (asgn r) (seeds 29386) :=
  moveClause r 29386 (sparseMask 0x9700dd01a301aa01c003d003e2042304d804ea08f60913093d096e09e90a6d0c8d3095309b3191319531b731bd31f13293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 3 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_3_9_up r 2 h21)
    (cut8_0_9_up r 3 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut2_8_z_9s r 8 h6)
    (cut2_3_8_us r 2 h10)
    (cut2_0_8_us r 3 h11)
    (cut2_9_8_us r 0 h7)
    (cut3_8_z_9s r 2 h5)
    (cut3_2_z_8s r 2 h9)
    (cut3_0_z_us r 2 3 h16)
    (cut3_9_z_us r 2 0 h13)
    (cut0_8_z_9s r 3 h8)
    (cut0_2_z_8s r 3 h12)
    (cut0_3_z_us r 3 2 h15)
    (cut0_9_z_us r 3 0 h14)
    (cut9_8_z_up r 0 9 h23)
    (cut9_2_z_up r 0 8 h20)
    (cut9_3_z_up r 0 2 h22)
    (cut9_0_z_up r 0 3 h18)

theorem seed29387 (r : Model) : Yes (asgn r) (seeds 29387) :=
  moveClause r 29387 (sparseMask 0x9701a3024502c202d403d003e2043f04d804ea08f60921093d096e0a490a6d0ac33191319531bd31ef31f1326732693293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 3 1 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_3_9_up r 2 h21)
    (cut8_1_9_up r 3 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut2_8_z_9s r 8 h8)
    (cut2_3_8_us r 2 h12)
    (cut2_1_8_us r 3 h6)
    (cut2_9_8_us r 1 h10)
    (cut3_8_z_9s r 2 h5)
    (cut3_2_z_8s r 2 h11)
    (cut3_1_z_us r 2 3 h16)
    (cut3_9_z_us r 2 1 h13)
    (cut1_8_z_9s r 3 h9)
    (cut1_2_z_8s r 3 h7)
    (cut1_3_z_us r 3 2 h15)
    (cut1_9_z_us r 3 1 h14)
    (cut9_8_z_up r 1 9 h23)
    (cut9_2_z_up r 1 8 h20)
    (cut9_3_z_up r 1 2 h22)
    (cut9_1_z_up r 1 3 h18)

theorem seed29388 (r : Model) : Yes (asgn r) (seeds 29388) :=
  moveClause r 29388 (sparseMask 0x9701a303d004d8090f09a90a6d0b153191319531c531f1329332ad3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 8 2 3 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h13)
    (cut8_3_9_up r 2 h14)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h8)
    (cut2_3_8_us r 2 h11)
    (cut2_10_8_us r 3 h9)
    (cut2_9_8_10s r h5)
    (cut3_8_z_9s r 2 h7)
    (cut3_2_z_8s r 2 h10)
    (cut3_10_z_us r 2 3 h12)
    (cut3_9_z_10s r 2 h6)
    (cut10_8_z_up r 3 9)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_9_z_up r 3 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)

theorem seed29389 (r : Model) : Yes (asgn r) (seeds 29389) :=
  moveClause r 29389 (sparseMask 0x97011701a301aa01c003d003e2052b05da05ec08f60913094b096e09fd0a7d0c8d3095309b3199319d31b731bd31f132ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 4 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h19)
    (cut8_4_9_up r 2 h21)
    (cut8_0_9_up r 4 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut2_8_z_9s r 8 h6)
    (cut2_4_8_us r 2 h10)
    (cut2_0_8_us r 4 h11)
    (cut2_9_8_us r 0 h7)
    (cut4_8_z_9s r 2 h5)
    (cut4_2_z_8s r 2 h9)
    (cut4_0_z_us r 2 4 h16)
    (cut4_9_z_us r 2 0 h13)
    (cut0_8_z_9s r 4 h8)
    (cut0_2_z_8s r 4 h12)
    (cut0_4_z_us r 4 2 h15)
    (cut0_9_z_us r 4 0 h14)
    (cut9_8_z_up r 0 9 h23)
    (cut9_2_z_up r 0 8 h20)
    (cut9_4_z_up r 0 2 h22)
    (cut9_0_z_up r 0 4 h18)

theorem seed29390 (r : Model) : Yes (asgn r) (seeds 29390) :=
  moveClause r 29390 (sparseMask 0x9701a303d003e2047d04d804ea057f05da05ec08f6093d094b096e0a7d0b110b41319131953199319d31bd31f1329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 4 3 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h17)
    (cut8_4_9_up r 2 h21)
    (cut8_3_9_up r 4 h19)
    (cut8_9_z_up r 9 3 h24)
    (cut2_8_z_9s r 8 h7)
    (cut2_4_8_us r 2 h10)
    (cut2_3_8_us r 4 h12)
    (cut2_9_8_us r 3 h8)
    (cut4_8_z_9s r 2 h5)
    (cut4_2_z_8s r 2 h9)
    (cut4_3_z_us r 2 4 h16)
    (cut4_9_z_us r 2 3 h13)
    (cut3_8_z_9s r 4 h6)
    (cut3_2_z_8s r 4 h11)
    (cut3_4_z_us r 4 2 h15)
    (cut3_9_z_us r 4 3 h14)
    (cut9_8_z_up r 3 9 h23)
    (cut9_2_z_up r 3 8 h18)
    (cut9_4_z_up r 3 2 h22)
    (cut9_3_z_up r 3 4 h20)

theorem seed29391 (r : Model) : Yes (asgn r) (seeds 29391) :=
  moveClause r 29391 (sparseMask 0x9701a703ce03e205d805ec094b09810a7d0b713199319d31bd322532f132ff3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTestAdj r.q 8 2 4 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h13)
    (cut8_4_10_up r 2 h15)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)
    (cut2_8_z_10s r 8 h8)
    (cut2_4_8_us r 2 h11)
    (cut2_9_8_us r 4 h9)
    (cut2_10_8_9s r h5)
    (cut4_8_z_10s r 2 h6)
    (cut4_2_z_8s r 2 h10)
    (cut4_9_z_us r 2 4 h12)
    (cut4_10_z_9s r 2 h7)
    (cut9_8_z_10p r 4)
    (cut9_2_z_up r 4 8 h14)
    (cut9_4_z_up r 4 2 h16)
    (cut9_10_z_up r 4 9)
    (cut10_8_z_up r 9 10)
    (cut10_2_z_up r 9 8)
    (cut10_4_z_up r 9 2)
    (cut10_9_z_up r 9 4)

theorem seed29392 (r : Model) : Yes (asgn r) (seeds 29392) :=
  moveClause r 29392 (sparseMask 0x9701a303d005da090f09b50a7d0b753199319d31c531f132ef33013855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 8 2 4 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h13)
    (cut8_4_9_up r 2 h14)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h8)
    (cut2_4_8_us r 2 h11)
    (cut2_10_8_us r 4 h9)
    (cut2_9_8_10s r h5)
    (cut4_8_z_9s r 2 h7)
    (cut4_2_z_8s r 2 h10)
    (cut4_10_z_us r 2 4 h12)
    (cut4_9_z_10s r 2 h6)
    (cut10_8_z_up r 4 9)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)

theorem seed29393 (r : Model) : Yes (asgn r) (seeds 29393) :=
  moveClause r 29393 (sparseMask 0x9701a303d006c0090f097109bf0a8b31a131a531f13383339b35713855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7140 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAdj r.q 8 2 5 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h13)
    (cut8_5_9_up r 2 h14)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h9)
    (cut2_5_8_us r 2 h11)
    (cut2_10_8_5s r h6)
    (cut2_9_8_10s r h5)
    (cut5_8_z_9s r 2 h8)
    (cut5_2_z_8s r 2 h10)
    (cut5_10_z_us r 2 5 h12)
    (cut5_9_z_10s r 2 h7)
    (cut10_8_z_up r 5 9)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)

theorem seed29394 (r : Model) : Yes (asgn r) (seeds 29394) :=
  moveClause r 29394 (sparseMask 0x9701a303d003e207810790079e07b5083d084a085608ee08f609050969096e0a9731a931ad31b531f133e333ff366d3767) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq7266 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 6 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h16)
    (cut8_6_9_up r 2 h18)
    (cut8_7_9_up r 6 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut2_8_z_9s r 8 h9)
    (cut2_6_8_us r 2 h12)
    (cut2_7_8_6s r h6)
    (cut2_9_8_7s r h5)
    (cut6_8_z_9s r 2 h7)
    (cut6_2_z_8s r 2 h11)
    (cut6_7_z_us r 2 6 h14)
    (cut6_9_z_7s r 2 h8)
    (cut7_8_z_9p r 6 h22)
    (cut7_2_z_8s r 6 h10)
    (cut7_6_z_us r 6 2 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut9_8_z_up r 7 9 h23)
    (cut9_2_z_up r 7 8 h17)
    (cut9_6_z_up r 7 2 h19)
    (cut9_7_z_up r 7 6 h21)

theorem seed29395 (r : Model) : Yes (asgn r) (seeds 29395) :=
  moveClause r 29395 (sparseMask 0x9701a703ce0781078e07b5083d084808ec097909cd09d00a9731a931ad31b5322533e7340d366d3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq7266 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 6 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h16)
    (cut8_6_10_up r 2 h17)
    (cut8_7_10_up r 6 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut2_8_z_10s r 8 h9)
    (cut2_6_8_us r 2 h12)
    (cut2_7_8_6s r h6)
    (cut2_10_8_7s r h5)
    (cut6_8_z_10s r 2 h7)
    (cut6_2_z_8s r 2 h11)
    (cut6_7_z_us r 2 6 h14)
    (cut6_10_z_7s r 2 h8)
    (cut7_8_z_10p r 6 h19)
    (cut7_2_z_8s r 6 h10)
    (cut7_6_z_us r 6 2 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut10_8_z_up r 7 10)
    (cut10_2_z_up r 7 8)
    (cut10_6_z_up r 7 2)
    (cut10_7_z_up r 7 6)

theorem seed29396 (r : Model) : Yes (asgn r) (seeds 29396) :=
  moveClause r 29396 (sparseMask 0x9701a303d00790090f097509c70a9731a931ad31f133ff341136713855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTestAdj r.q 8 2 6 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h13)
    (cut8_6_9_up r 2 h14)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h9)
    (cut2_6_8_us r 2 h11)
    (cut2_10_8_6s r h6)
    (cut2_9_8_10s r h5)
    (cut6_8_z_9s r 2 h8)
    (cut6_2_z_8s r 2 h10)
    (cut6_10_z_us r 2 6 h12)
    (cut6_9_z_10s r 2 h7)
    (cut10_8_z_up r 6 9)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)
    (cut10_9_z_up r 6 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)

theorem seed29397 (r : Model) : Yes (asgn r) (seeds 29397) :=
  moveClause r 29397 (sparseMask 0x9701a703ce03e20848085608ec09050969098109ca0aa131b131b5322537673841) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq488 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1068 r) rfl
  let h15 := pos h (eq1143 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 8 2 7 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h11)
    (cut8_7_10_up r 2 h13)
    (cut8_9_10_up r 7)
    (cut8_10_z_9p r 10)
    (cut2_8_z_10s r 8 h7)
    (cut2_7_8_us r 2 h9)
    (cut2_9_8_7s r h6)
    (cut2_10_8_9s r h5)
    (cut7_8_z_10p r 2 h15)
    (cut7_2_z_8s r 2 h8)
    (cut7_9_z_us r 2 7 h10)
    (cut7_10_z_9p r 2 h16)
    (cut9_8_z_10p r 7)
    (cut9_2_z_up r 7 8 h12)
    (cut9_7_z_up r 7 2 h14)
    (cut9_10_z_up r 7 9)
    (cut10_8_z_up r 9 10)
    (cut10_2_z_up r 9 8)
    (cut10_7_z_up r 9 2)
    (cut10_9_z_up r 9 7)

theorem seed29398 (r : Model) : Yes (asgn r) (seeds 29398) :=
  moveClause r 29398 (sparseMask 0x9701a303d0084a08ee090f0966097909cd0aa131b131b531f137693855) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 8 2 7 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_2_9_up r 8 h11)
    (cut8_7_9_up r 2 h12)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)
    (cut2_8_z_9s r 8 h7)
    (cut2_7_8_us r 2 h9)
    (cut2_10_8_7s r h6)
    (cut2_9_8_10s r h5)
    (cut7_8_z_9p r 2 h13)
    (cut7_2_z_8s r 2 h8)
    (cut7_10_z_us r 2 7 h10)
    (cut7_9_z_10p r 2 h14)
    (cut10_8_z_up r 7 9)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)

theorem seed29399 (r : Model) : Yes (asgn r) (seeds 29399) :=
  moveClause r 29399 (sparseMask 0x9701a703bc03ce03e207c108560969097909ca09d00aaf31bd32253769383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq479 r) rfl
  let h11 := pos h (eq488 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 2 9 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_10_up r 8 h11)
    (cut8_9_10_up r 2)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)
    (cut2_8_z_10s r 8 h7)
    (cut2_9_8_us r 2 h8)
    (cut2_7_8_9s r h5)
    (cut2_10_8_7s r h6)
    (cut9_8_z_10p r 2)
    (cut9_2_z_up r 2 8 h12)
    (cut9_7_z_up r 2 9 h13)
    (cut9_10_z_up r 2 7)
    (cut7_8_9_10p r )
    (cut7_2_9_8p r h10)
    (cut7_9_z_us r 9 2 h9)
    (cut7_10_9_up r 7 h14)
    (cut10_8_z_up r 7 10)
    (cut10_2_z_up r 7 8)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed29400 (r : Model) : Yes (asgn r) (seeds 29400) :=
  moveClause r 29400 (sparseMask 0x9701a303d003e2062108f608fd096e09bf0ab331c531f1339b356f384b384d38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq7139 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 10 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)
    (cut2_8_z_9s r 8 h10)
    (cut2_10_8_us r 2 h11)
    (cut2_5_8_10s r h7)
    (cut2_9_8_5s r h8)
    (cut10_8_z_up r 2 9)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_8_10_9s r h5)
    (cut5_2_10_8s r h6)
    (cut5_10_z_us r 10 2 h12)
    (cut5_9_10_us r 5 h9)
    (cut9_8_z_up r 5 9 h15)
    (cut9_2_z_up r 5 8 h14)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed29401 (r : Model) : Yes (asgn r) (seeds 29401) :=
  moveClause r 29401 (sparseMask 0x9701a303ba03d003e207c708f609050966096e09cd0ab331c531f137673853) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq478 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 2 10 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_2_9_up r 8 h11)
    (cut8_10_9_up r 2)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)
    (cut2_8_z_9s r 8 h7)
    (cut2_10_8_us r 2 h8)
    (cut2_7_8_10s r h5)
    (cut2_9_8_7s r h6)
    (cut10_8_z_up r 2 9)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut7_8_10_9p r )
    (cut7_2_10_8p r h10)
    (cut7_10_z_us r 10 2 h9)
    (cut7_9_10_up r 7 h14)
    (cut9_8_z_up r 7 9 h13)
    (cut9_2_z_up r 7 8 h12)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)

theorem seed29402 (r : Model) : Yes (asgn r) (seeds 29402) :=
  moveClause r 29402 (sparseMask 0xd101a301aa04d8090f098509e90ccb3097309d31b731f3327d32933875) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 8 3 0 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_3_9_up r 8 h14)
    (cut8_0_9_up r 3 h13)
    (cut8_10_9_up r 0)
    (cut8_9_z_10p r 9)
    (cut3_8_z_9s r 8 h6)
    (cut3_0_8_us r 3 h10)
    (cut3_10_8_us r 0 h7)
    (cut3_9_8_10s r h5)
    (cut0_8_z_9s r 3 h9)
    (cut0_3_z_8s r 3 h11)
    (cut0_10_z_us r 3 0 h12)
    (cut0_9_z_10s r 3 h8)
    (cut10_8_z_up r 0 9)
    (cut10_3_z_up r 0 8)
    (cut10_0_z_up r 0 3)
    (cut10_9_z_up r 0 10)
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)

theorem seed29403 (r : Model) : Yes (asgn r) (seeds 29403) :=
  moveClause r 29403 (sparseMask 0x6900d101a301aa01c0020102c202d404d804ea08f609130921096e0a4f0ac30c8d3097309d318f319331b731ef327b3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 3 1 0 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_3_9_up r 8 h21)
    (cut8_1_9_up r 3 h19)
    (cut8_0_9_up r 1 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut3_8_z_9s r 8 h5)
    (cut3_1_8_us r 3 h9)
    (cut3_0_8_us r 1 h11)
    (cut3_9_8_us r 0 h6)
    (cut1_8_z_9s r 3 h7)
    (cut1_3_z_8s r 3 h10)
    (cut1_0_z_us r 3 1 h16)
    (cut1_9_z_us r 3 0 h13)
    (cut0_8_z_9s r 1 h8)
    (cut0_3_z_8s r 1 h12)
    (cut0_1_z_us r 1 3 h15)
    (cut0_9_z_us r 1 0 h14)
    (cut9_8_z_up r 0 9 h23)
    (cut9_3_z_up r 0 8 h22)
    (cut9_1_z_up r 0 3 h20)
    (cut9_0_z_up r 0 1 h18)

theorem seed29404 (r : Model) : Yes (asgn r) (seeds 29404) :=
  moveClause r 29404 (sparseMask 0xd101a302c204d8090f09910a4d0ac3318f319331ef3227327d32933875) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 8 3 1 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_3_9_up r 8 h14)
    (cut8_1_9_up r 3 h13)
    (cut8_10_9_up r 1)
    (cut8_9_z_10p r 9)
    (cut3_8_z_9s r 8 h6)
    (cut3_1_8_us r 3 h10)
    (cut3_10_8_us r 1 h7)
    (cut3_9_8_10s r h5)
    (cut1_8_z_9s r 3 h9)
    (cut1_3_z_8s r 3 h11)
    (cut1_10_z_us r 3 1 h12)
    (cut1_9_z_10s r 3 h8)
    (cut10_8_z_up r 1 9)
    (cut10_3_z_up r 1 8)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)

theorem seed29405 (r : Model) : Yes (asgn r) (seeds 29405) :=
  moveClause r 29405 (sparseMask 0xd101a303d004d8090f099d0ab30ad13191319531f13229327d32933875) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 8 3 2 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_3_9_up r 8 h14)
    (cut8_2_9_up r 3 h13)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut3_8_z_9s r 8 h6)
    (cut3_2_8_us r 3 h10)
    (cut3_10_8_us r 2 h7)
    (cut3_9_8_10s r h5)
    (cut2_8_z_9s r 3 h9)
    (cut2_3_z_8s r 3 h11)
    (cut2_10_z_us r 3 2 h12)
    (cut2_9_z_10s r 3 h8)
    (cut10_8_z_up r 2 9)
    (cut10_3_z_up r 2 8)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)

theorem seed29406 (r : Model) : Yes (asgn r) (seeds 29406) :=
  moveClause r 29406 (sparseMask 0x10b01a302c205da090f09910a4d0b253197319b31ef322732e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 8 4 1 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_4_9_up r 8 h14)
    (cut8_1_9_up r 4 h13)
    (cut8_10_9_up r 1)
    (cut8_9_z_10p r 9)
    (cut4_8_z_9s r 8 h6)
    (cut4_1_8_us r 4 h10)
    (cut4_10_8_us r 1 h7)
    (cut4_9_8_10s r h5)
    (cut1_8_z_9s r 4 h9)
    (cut1_4_z_8s r 4 h11)
    (cut1_10_z_us r 4 1 h12)
    (cut1_9_z_10s r 4 h8)
    (cut10_8_z_up r 1 9)
    (cut10_4_z_up r 1 8)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)

theorem seed29407 (r : Model) : Yes (asgn r) (seeds 29407) :=
  moveClause r 29407 (sparseMask 0x10b01a303d005da090f099d0ab30b333199319d31f1322932e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 8 4 2 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_4_9_up r 8 h14)
    (cut8_2_9_up r 4 h13)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut4_8_z_9s r 8 h6)
    (cut4_2_8_us r 4 h10)
    (cut4_10_8_us r 2 h7)
    (cut4_9_8_10s r h5)
    (cut2_8_z_9s r 4 h9)
    (cut2_4_z_8s r 4 h11)
    (cut2_10_z_us r 4 2 h12)
    (cut2_9_z_10s r 4 h8)
    (cut10_8_z_up r 2 9)
    (cut10_4_z_up r 2 8)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)

theorem seed29408 (r : Model) : Yes (asgn r) (seeds 29408) :=
  moveClause r 29408 (sparseMask 0x8b01a302c202d403d003e2061506c006d008f60921096e0a490a5f3103319f31a131a331a531ef322b322d336f3383357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6722 r) rfl
  let h9 := neg h (eq6721 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_2_9_up r 5 h19)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_2_8_us r 5 h11)
    (cut5_1_8_us r 2 h12)
    (cut5_9_8_us r 1 h7)
    (cut2_8_5_9s r h5)
    (cut2_5_z_8s r 5 h13)
    (cut2_1_5_us r 2 h8)
    (cut2_9_5_us r 1 h15)
    (cut1_8_z_9s r 2 h10)
    (cut1_5_z_8s r 2 h14)
    (cut1_2_z_5s r 2 h9)
    (cut1_9_z_us r 2 1 h16)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut9_2_z_up r 1 5 h20)
    (cut9_1_z_up r 1 2 h18)

theorem seed29409 (r : Model) : Yes (asgn r) (seeds 29409) :=
  moveClause r 29409 (sparseMask 0xc501a302c202d404d804ea061506c006d008f60921096e0a490ac330cf30d3319f31a331ef3239326f3271336f338335bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_3_9_up r 5 h19)
    (cut8_1_9_up r 3 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut5_1_8_us r 3 h12)
    (cut5_9_8_us r 1 h7)
    (cut3_8_5_9s r h5)
    (cut3_5_z_8s r 5 h9)
    (cut3_1_5_us r 3 h14)
    (cut3_9_5_us r 1 h10)
    (cut1_8_z_9s r 3 h11)
    (cut1_5_z_8s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut1_9_z_us r 3 1 h16)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut9_3_z_up r 1 5 h20)
    (cut9_1_z_up r 1 3 h18)

theorem seed29410 (r : Model) : Yes (asgn r) (seeds 29410) :=
  moveClause r 29410 (sparseMask 0xc501a702c004d6061506be099109d00a4d0ac330cf30d3319f31a33223323b326f32713373339735cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 5 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_10_up r 8 h19)
    (cut8_3_10_up r 5 h18)
    (cut8_1_10_up r 3 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut5_8_z_10s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut5_1_8_us r 3 h12)
    (cut5_10_8_us r 1 h7)
    (cut3_8_5_10s r h5)
    (cut3_5_z_8s r 5 h9)
    (cut3_1_5_us r 3 h14)
    (cut3_10_5_us r 1 h10)
    (cut1_8_z_10s r 3 h11)
    (cut1_5_z_8s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut1_10_z_us r 3 1 h16)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed29411 (r : Model) : Yes (asgn r) (seeds 29411) :=
  moveClause r 29411 (sparseMask 0xc501a303d003e204d804ea061506c006d008f6092f096e0aaf0ad130d130d531a131a531f13239326f3271336f338335bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 3 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_3_9_up r 5 h19)
    (cut8_2_9_up r 3 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut5_2_8_us r 3 h12)
    (cut5_9_8_us r 2 h7)
    (cut3_8_5_9s r h5)
    (cut3_5_z_8s r 5 h9)
    (cut3_2_5_us r 3 h14)
    (cut3_9_5_us r 2 h10)
    (cut2_8_z_9s r 3 h11)
    (cut2_5_z_8s r 3 h13)
    (cut2_3_z_5s r 3 h15)
    (cut2_9_z_us r 3 2 h16)
    (cut9_8_z_up r 2 9 h23)
    (cut9_5_z_up r 2 8 h22)
    (cut9_3_z_up r 2 5 h20)
    (cut9_2_z_up r 2 3 h18)

theorem seed29412 (r : Model) : Yes (asgn r) (seeds 29412) :=
  moveClause r 29412 (sparseMask 0xff01a301aa01c005da05ec061506c006d008f60913096e09fd0c8d30b730b930f330fb31b732b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_0_9_up r 4 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_0_8_us r 4 h12)
    (cut5_9_8_us r 0 h7)
    (cut4_8_5_9s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_9_5_us r 0 h10)
    (cut0_8_z_9s r 4 h11)
    (cut0_5_z_8s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_9_z_us r 4 0 h16)
    (cut9_8_z_up r 0 9 h23)
    (cut9_5_z_up r 0 8 h22)
    (cut9_4_z_up r 0 5 h20)
    (cut9_0_z_up r 0 4 h18)

theorem seed29413 (r : Model) : Yes (asgn r) (seeds 29413) :=
  moveClause r 29413 (sparseMask 0xff01a601a705d8061506be098509d009fd0ccb30b730b930f330fb31bf32b732d332d53373339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 5 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_10_up r 8 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_0_10_up r 4 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut5_8_z_10s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_0_8_us r 4 h12)
    (cut5_10_8_us r 0 h7)
    (cut4_8_5_10s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_10_5_us r 0 h10)
    (cut0_8_z_10s r 4 h11)
    (cut0_5_z_8s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_10_z_us r 4 0 h16)
    (cut10_8_z_up r 0 10)
    (cut10_5_z_up r 0 8)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)

theorem seed29414 (r : Model) : Yes (asgn r) (seeds 29414) :=
  moveClause r 29414 (sparseMask 0xff01a302c202d405da05ec061506c006d008f60921096e0a490b2530d730db319f31a331ef32b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_1_9_up r 4 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_1_8_us r 4 h12)
    (cut5_9_8_us r 1 h7)
    (cut4_8_5_9s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_1_5_us r 4 h14)
    (cut4_9_5_us r 1 h10)
    (cut1_8_z_9s r 4 h11)
    (cut1_5_z_8s r 4 h13)
    (cut1_4_z_5s r 4 h15)
    (cut1_9_z_us r 4 1 h16)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut9_4_z_up r 1 5 h20)
    (cut9_1_z_up r 1 4 h18)

theorem seed29415 (r : Model) : Yes (asgn r) (seeds 29415) :=
  moveClause r 29415 (sparseMask 0xff01a702c005d8061506be099109d00a4d0b2530d730db319f31a3322332b732d332d53373339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 5 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_10_up r 8 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_1_10_up r 4 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut5_8_z_10s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_1_8_us r 4 h12)
    (cut5_10_8_us r 1 h7)
    (cut4_8_5_10s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_1_5_us r 4 h14)
    (cut4_10_5_us r 1 h10)
    (cut1_8_z_10s r 4 h11)
    (cut1_5_z_8s r 4 h13)
    (cut1_4_z_5s r 4 h15)
    (cut1_10_z_us r 4 1 h16)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed29416 (r : Model) : Yes (asgn r) (seeds 29416) :=
  moveClause r 29416 (sparseMask 0xff01a303d003e205da05ec061506c006d008f6092f096e0aaf0b3330d930dd31a131a531f132b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_2_9_up r 4 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_2_8_us r 4 h12)
    (cut5_9_8_us r 2 h7)
    (cut4_8_5_9s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_2_5_us r 4 h14)
    (cut4_9_5_us r 2 h10)
    (cut2_8_z_9s r 4 h11)
    (cut2_5_z_8s r 4 h13)
    (cut2_4_z_5s r 4 h15)
    (cut2_9_z_us r 4 2 h16)
    (cut9_8_z_up r 2 9 h23)
    (cut9_5_z_up r 2 8 h22)
    (cut9_4_z_up r 2 5 h20)
    (cut9_2_z_up r 2 4 h18)

theorem seed29417 (r : Model) : Yes (asgn r) (seeds 29417) :=
  moveClause r 29417 (sparseMask 0xff01a304d804ea05da05ec061506c006d008f6093d096e0b110b41322f3231326f3271329332b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_3_9_up r 4 h17)
    (cut8_9_z_up r 9 3 h24)
    (cut5_8_z_9s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_3_8_us r 4 h12)
    (cut5_9_8_us r 3 h7)
    (cut4_8_5_9s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_3_5_us r 4 h14)
    (cut4_9_5_us r 3 h10)
    (cut3_8_z_9s r 4 h11)
    (cut3_5_z_8s r 4 h13)
    (cut3_4_z_5s r 4 h15)
    (cut3_9_z_us r 4 3 h16)
    (cut9_8_z_up r 3 9 h23)
    (cut9_5_z_up r 3 8 h22)
    (cut9_4_z_up r 3 5 h20)
    (cut9_3_z_up r 3 4 h18)

theorem seed29418 (r : Model) : Yes (asgn r) (seeds 29418) :=
  moveClause r 29418 (sparseMask 0xff01a704d605d8061506be09a909d00b150b41322f3231326f327132ab32b732d332d53373339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 5 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_10_up r 8 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_3_10_up r 4 h17)
    (cut8_10_z_up r 10 3 h20)
    (cut5_8_z_10s r 8 h6)
    (cut5_4_8_us r 5 h8)
    (cut5_3_8_us r 4 h12)
    (cut5_10_8_us r 3 h7)
    (cut4_8_5_10s r h5)
    (cut4_5_z_8s r 5 h9)
    (cut4_3_5_us r 4 h14)
    (cut4_10_5_us r 3 h10)
    (cut3_8_z_10s r 4 h11)
    (cut3_5_z_8s r 4 h13)
    (cut3_4_z_5s r 4 h15)
    (cut3_10_z_us r 4 3 h16)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed29419 (r : Model) : Yes (asgn r) (seeds 29419) :=
  moveClause r 29419 (sparseMask 0xff01a305b105da05ec061506c006d00790079e08f609010961096e0b5932af32d332d533633365338333ff35d335eb36ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7339 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7189 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6806 r) rfl
  let h13 := neg h (eq6805 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h19)
    (cut8_4_9_up r 5 h17)
    (cut8_6_9_up r 4 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut5_8_z_9s r 8 h9)
    (cut5_4_8_us r 5 h12)
    (cut5_6_8_us r 4 h11)
    (cut5_9_8_6s r h5)
    (cut4_8_5_9s r h6)
    (cut4_5_z_8s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_9_5_6s r h7)
    (cut6_8_z_9s r 4 h8)
    (cut6_5_z_8s r 4 h10)
    (cut6_4_z_us r 4 5 h16)
    (cut6_9_z_us r 4 6 h15)
    (cut9_8_z_up r 6 9 h23)
    (cut9_5_z_up r 6 8 h20)
    (cut9_4_z_up r 6 5 h18)
    (cut9_6_z_up r 6 4 h22)

theorem seed29420 (r : Model) : Yes (asgn r) (seeds 29420) :=
  moveClause r 29420 (sparseMask 0xff01a305c705da05ec061506c006d0084a085608ee08f609050969096e0b6332b132d332d53369336b338335db35eb37eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 5 4 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h18)
    (cut8_4_9_up r 5 h16)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut5_8_z_9s r 8 h8)
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h10)
    (cut5_9_8_7s r h5)
    (cut4_8_5_9s r h6)
    (cut4_5_z_8s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_9_5_7s r h7)
    (cut7_8_z_9p r 4 h22)
    (cut7_5_z_8s r 4 h9)
    (cut7_4_z_us r 4 5 h15)
    (cut7_9_z_us r 4 7 h14)
    (cut9_8_z_up r 7 9 h23)
    (cut9_5_z_up r 7 8 h19)
    (cut9_4_z_up r 7 5 h17)
    (cut9_7_z_up r 7 4 h21)

theorem seed29421 (r : Model) : Yes (asgn r) (seeds 29421) :=
  moveClause r 29421 (sparseMask 0xff01a705d805ec061506be06d009810b7132b532d332d5336f339735ed35f33895) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := pos h (eq749 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTestAlt r.q 8 5 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_10_up r 8 h15)
    (cut8_4_10_up r 5 h13)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)
    (cut5_8_z_10s r 8 h8)
    (cut5_4_8_us r 5 h10)
    (cut5_9_8_us r 4 h9)
    (cut5_10_8_9s r h5)
    (cut4_8_5_10s r h6)
    (cut4_5_z_8s r 5 h11)
    (cut4_9_5_us r 4 h12)
    (cut4_10_5_9s r h7)
    (cut9_8_z_10p r 4)
    (cut9_5_z_up r 4 8 h16)
    (cut9_4_z_up r 4 5 h14)
    (cut9_10_z_up r 4 9)
    (cut10_8_z_up r 9 10)
    (cut10_5_z_up r 9 8)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed29422 (r : Model) : Yes (asgn r) (seeds 29422) :=
  moveClause r 29422 (sparseMask 0xff01a305da061506c0090f0b7532b732d332d53373338335eb35f5389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7201 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 8 5 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_5_9_up r 8 h14)
    (cut8_4_9_up r 5 h13)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut5_8_z_9s r 8 h8)
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h9)
    (cut5_9_8_10s r h5)
    (cut4_8_5_9s r h7)
    (cut4_5_z_8s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut4_9_5_10s r h6)
    (cut10_8_z_up r 4 9)
    (cut10_5_z_up r 4 8)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)

theorem seed29423 (r : Model) : Yes (asgn r) (seeds 29423) :=
  moveClause r 29423 (sparseMask 0x13901a3050f05b105da05ec06c006d006e70790079e08f60961096e0b7132af32c133633365336f338333ff36d936db36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7321 r) rfl
  let h7 := neg h (eq7320 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 5 6 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_5_9_up r 8 h19)
    (cut8_6_9_up r 5 h21)
    (cut8_4_9_up r 6 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut5_8_z_9s r 8 h9)
    (cut5_6_8_us r 5 h12)
    (cut5_4_8_6s r h6)
    (cut5_9_8_us r 4 h10)
    (cut6_8_z_9s r 5 h8)
    (cut6_5_z_8s r 5 h11)
    (cut6_4_z_us r 5 6 h16)
    (cut6_9_z_us r 5 4 h15)
    (cut4_8_6_9s r h5)
    (cut4_5_6_8s r h7)
    (cut4_6_z_5s r 6 h14)
    (cut4_9_6_us r 4 h13)
    (cut9_8_z_up r 4 9 h23)
    (cut9_5_z_up r 4 8 h20)
    (cut9_6_z_up r 4 5 h22)
    (cut9_4_z_up r 4 6 h18)

theorem seed29424 (r : Model) : Yes (asgn r) (seeds 29424) :=
  moveClause r 29424 (sparseMask 0x8f01a302c202d403d003e206f30790079e08f60921096e0a490a5f314331a731a931ab31ad31ef323d323f33f133ff3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_2_9_up r 6 h19)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut6_8_z_9s r 8 h6)
    (cut6_2_8_us r 6 h11)
    (cut6_1_8_us r 2 h12)
    (cut6_9_8_us r 1 h7)
    (cut2_8_6_9s r h5)
    (cut2_6_z_8s r 6 h13)
    (cut2_1_6_us r 2 h8)
    (cut2_9_6_us r 1 h15)
    (cut1_8_z_9s r 2 h10)
    (cut1_6_z_8s r 2 h14)
    (cut1_2_z_6s r 2 h9)
    (cut1_9_z_us r 2 1 h16)
    (cut9_8_z_up r 1 9 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut9_2_z_up r 1 6 h20)
    (cut9_1_z_up r 1 2 h18)

theorem seed29425 (r : Model) : Yes (asgn r) (seeds 29425) :=
  moveClause r 29425 (sparseMask 0x8f01a703ce04d606f3078e09a909d00a6d0b1531133117314d31a931ad3273327532ab33f5340d3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 6 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_10_up r 8 h19)
    (cut8_2_10_up r 6 h17)
    (cut8_3_10_up r 2 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut6_8_z_10s r 8 h6)
    (cut6_2_8_us r 6 h11)
    (cut6_3_8_us r 2 h9)
    (cut6_10_8_us r 3 h7)
    (cut2_8_6_10s r h5)
    (cut2_6_z_8s r 6 h12)
    (cut2_3_6_us r 2 h15)
    (cut2_10_6_us r 3 h13)
    (cut3_8_z_10s r 2 h8)
    (cut3_6_z_8s r 2 h10)
    (cut3_2_z_6s r 2 h14)
    (cut3_10_z_us r 2 3 h16)
    (cut10_8_z_up r 3 10)
    (cut10_6_z_up r 3 8)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)

theorem seed29426 (r : Model) : Yes (asgn r) (seeds 29426) :=
  moveClause r 29426 (sparseMask 0x8f01a703ce05d806f3078e09b509d00a7d0b75311b311f314d31a931ad32d732d932ff33f5340d3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 6 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_10_up r 8 h19)
    (cut8_2_10_up r 6 h17)
    (cut8_4_10_up r 2 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut6_8_z_10s r 8 h6)
    (cut6_2_8_us r 6 h11)
    (cut6_4_8_us r 2 h9)
    (cut6_10_8_us r 4 h7)
    (cut2_8_6_10s r h5)
    (cut2_6_z_8s r 6 h12)
    (cut2_4_6_us r 2 h15)
    (cut2_10_6_us r 4 h13)
    (cut4_8_z_10s r 2 h8)
    (cut4_6_z_8s r 2 h10)
    (cut4_2_z_6s r 2 h14)
    (cut4_10_z_us r 2 4 h16)
    (cut10_8_z_up r 4 10)
    (cut10_6_z_up r 4 8)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)

theorem seed29427 (r : Model) : Yes (asgn r) (seeds 29427) :=
  moveClause r 29427 (sparseMask 0xc901a301aa01c004d804ea06f30790079e08f60913096e09e90c8d307f30853133313b31b7324d3273327533f133ff36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_3_9_up r 6 h19)
    (cut8_0_9_up r 3 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut6_8_z_9s r 8 h6)
    (cut6_3_8_us r 6 h8)
    (cut6_0_8_us r 3 h12)
    (cut6_9_8_us r 0 h7)
    (cut3_8_6_9s r h5)
    (cut3_6_z_8s r 6 h9)
    (cut3_0_6_us r 3 h14)
    (cut3_9_6_us r 0 h10)
    (cut0_8_z_9s r 3 h11)
    (cut0_6_z_8s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_9_z_us r 3 0 h16)
    (cut9_8_z_up r 0 9 h23)
    (cut9_6_z_up r 0 8 h22)
    (cut9_3_z_up r 0 6 h20)
    (cut9_0_z_up r 0 3 h18)

theorem seed29428 (r : Model) : Yes (asgn r) (seeds 29428) :=
  moveClause r 29428 (sparseMask 0xc901a302c202d404d804ea06f30790079e08f60921096e0a490ac33111311531a731ab31ef324d3273327533f133ff36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_3_9_up r 6 h19)
    (cut8_1_9_up r 3 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut6_8_z_9s r 8 h6)
    (cut6_3_8_us r 6 h8)
    (cut6_1_8_us r 3 h12)
    (cut6_9_8_us r 1 h7)
    (cut3_8_6_9s r h5)
    (cut3_6_z_8s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_9_6_us r 1 h10)
    (cut1_8_z_9s r 3 h11)
    (cut1_6_z_8s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_9_z_us r 3 1 h16)
    (cut9_8_z_up r 1 9 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut9_3_z_up r 1 6 h20)
    (cut9_1_z_up r 1 3 h18)

theorem seed29429 (r : Model) : Yes (asgn r) (seeds 29429) :=
  moveClause r 29429 (sparseMask 0xc901a703ce04d606f3078e099d09d00ab30ad13113311731a931ad3225324f3273327533f5340d36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 6 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_10_up r 8 h19)
    (cut8_3_10_up r 6 h18)
    (cut8_2_10_up r 3 h17)
    (cut8_10_z_up r 10 2 h20)
    (cut6_8_z_10s r 8 h6)
    (cut6_3_8_us r 6 h8)
    (cut6_2_8_us r 3 h12)
    (cut6_10_8_us r 2 h7)
    (cut3_8_6_10s r h5)
    (cut3_6_z_8s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_10_6_us r 2 h10)
    (cut2_8_z_10s r 3 h11)
    (cut2_6_z_8s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_10_z_us r 3 2 h16)
    (cut10_8_z_up r 2 10)
    (cut10_6_z_up r 2 8)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed29430 (r : Model) : Yes (asgn r) (seeds 29430) :=
  moveClause r 29430 (sparseMask 0xc901a304d804ea05da05ec06f30790079e08f6094b096e0adf0b7132413243324d3273327532d732d932ef33f133ff36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6733 r) rfl
  let h15 := neg h (eq6732 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_3_9_up r 6 h17)
    (cut8_4_9_up r 3 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut6_8_z_9s r 8 h6)
    (cut6_3_8_us r 6 h11)
    (cut6_4_8_us r 3 h9)
    (cut6_9_8_us r 4 h7)
    (cut3_8_6_9s r h5)
    (cut3_6_z_8s r 6 h12)
    (cut3_4_6_us r 3 h15)
    (cut3_9_6_us r 4 h13)
    (cut4_8_z_9s r 3 h8)
    (cut4_6_z_8s r 3 h10)
    (cut4_3_z_6s r 3 h14)
    (cut4_9_z_us r 3 4 h16)
    (cut9_8_z_up r 4 9 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut9_3_z_up r 4 6 h18)
    (cut9_4_z_up r 4 3 h20)

theorem seed29431 (r : Model) : Yes (asgn r) (seeds 29431) :=
  moveClause r 29431 (sparseMask 0xc901a304d804ea06c006d006f30790079e08f608fd0957096e0aed324532473273327533633365338333f133ff359b36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7161 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 3 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_3_9_up r 6 h17)
    (cut8_5_9_up r 3 h19)
    (cut8_9_z_up r 9 5 h24)
    (cut6_8_z_9s r 8 h7)
    (cut6_3_8_us r 6 h12)
    (cut6_5_8_us r 3 h10)
    (cut6_9_8_us r 5 h8)
    (cut3_8_6_9s r h5)
    (cut3_6_z_8s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_9_6_5s r h6)
    (cut5_8_z_9s r 3 h9)
    (cut5_6_z_8s r 3 h11)
    (cut5_3_z_6s r 3 h14)
    (cut5_9_z_us r 3 5 h16)
    (cut9_8_z_up r 5 9 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut9_3_z_up r 5 6 h18)
    (cut9_5_z_up r 5 3 h20)

theorem seed29432 (r : Model) : Yes (asgn r) (seeds 29432) :=
  moveClause r 29432 (sparseMask 0xc901a704d606be06f3078e097109bf09d00aed324532473273327533633365339733f5340d359d36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 6 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_10_up r 8 h19)
    (cut8_3_10_up r 6 h17)
    (cut8_5_10_up r 3 h18)
    (cut8_10_z_up r 10 5 h20)
    (cut6_8_z_10s r 8 h7)
    (cut6_3_8_us r 6 h12)
    (cut6_5_8_us r 3 h10)
    (cut6_10_8_us r 5 h8)
    (cut3_8_6_10s r h5)
    (cut3_6_z_8s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_10_6_5s r h6)
    (cut5_8_z_10s r 3 h9)
    (cut5_6_z_8s r 3 h11)
    (cut5_3_z_6s r 3 h14)
    (cut5_10_z_us r 3 5 h16)
    (cut10_8_z_up r 5 10)
    (cut10_6_z_up r 5 8)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed29433 (r : Model) : Yes (asgn r) (seeds 29433) :=
  moveClause r 29433 (sparseMask 0xc901a304c504d804ea06f30790079e084a085608ee08f6090509600969096e0b0332493273327533eb33ed33ff36a136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq612 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 6 3 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h17)
    (cut8_3_9_up r 6 h15)
    (cut8_7_9_up r 3 h19)
    (cut8_9_z_up r 9 7 h24)
    (cut6_8_z_9s r 8 h7)
    (cut6_3_8_us r 6 h10)
    (cut6_7_8_us r 3 h9)
    (cut6_9_8_7p r h23)
    (cut3_8_6_9s r h5)
    (cut3_6_z_8s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_9_6_7s r h6)
    (cut7_8_z_9p r 3 h21)
    (cut7_6_z_8s r 3 h8)
    (cut7_3_z_us r 3 6 h14)
    (cut7_9_z_us r 3 7 h13)
    (cut9_8_z_up r 7 9 h22)
    (cut9_6_z_up r 7 8 h18)
    (cut9_3_z_up r 7 6 h16)
    (cut9_7_z_up r 7 3 h20)

theorem seed29434 (r : Model) : Yes (asgn r) (seeds 29434) :=
  moveClause r 29434 (sparseMask 0x16101a301aa01c0050f05da05ec0790079e08f60913096e09fd0c8d30bb30bd3133313b31b732c132d732d933f133ff36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 6 4 0 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_6_9_up r 8 h21)
    (cut8_4_9_up r 6 h19)
    (cut8_0_9_up r 4 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut6_8_z_9s r 8 h6)
    (cut6_4_8_us r 6 h8)
    (cut6_0_8_us r 4 h12)
    (cut6_9_8_us r 0 h7)
    (cut4_8_6_9s r h5)
    (cut4_6_z_8s r 6 h9)
    (cut4_0_6_us r 4 h14)
    (cut4_9_6_us r 0 h10)
    (cut0_8_z_9s r 4 h11)
    (cut0_6_z_8s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut0_9_z_us r 4 0 h16)
    (cut9_8_z_up r 0 9 h23)
    (cut9_6_z_up r 0 8 h22)
    (cut9_4_z_up r 0 6 h20)
    (cut9_0_z_up r 0 4 h18)

theorem seed29435 (r : Model) : Yes (asgn r) (seeds 29435) :=
  moveClause r 29435 (sparseMask 0x10301a305da06f30790090f095c0b7532c332d732d933f533ff36e936f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7328 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1199 r) rfl
  fiveTestAlt r.q 8 6 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_6_9_up r 8 h13)
    (cut8_4_9_up r 6 h12)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut6_8_z_9s r 8 h7)
    (cut6_4_8_us r 6 h9)
    (cut6_10_8_us r 4 h8)
    (cut6_9_8_10p r h14)
    (cut4_8_6_9s r h6)
    (cut4_6_z_8s r 6 h10)
    (cut4_10_6_us r 4 h11)
    (cut4_9_6_10s r h5)
    (cut10_8_z_up r 4 9)
    (cut10_6_z_up r 4 8)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_6_10_up r 8)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)

theorem seed29436 (r : Model) : Yes (asgn r) (seeds 29436) :=
  moveClause r 29436 (sparseMask 0x47018301a301aa01c006c006d0084a085608ee08f608fd09570968096e0b8130e930f1317131793369336b337b3383344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 7 0 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_0_9_up r 7 h15)
    (cut8_5_9_up r 0 h17)
    (cut8_9_z_up r 9 5 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_0_8_us r 7 h10)
    (cut7_5_8_us r 0 h8)
    (cut7_9_8_up r 5 h23)
    (cut0_8_7_9s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut0_5_7_us r 0 h13)
    (cut0_9_7_5s r h7)
    (cut5_8_z_9s r 0 h6)
    (cut5_7_z_8s r 0 h9)
    (cut5_0_z_7s r 0 h12)
    (cut5_9_z_us r 0 5 h14)
    (cut9_8_z_up r 5 9 h22)
    (cut9_7_z_up r 5 8 h20)
    (cut9_0_z_up r 5 7 h16)
    (cut9_5_z_up r 5 0 h18)

theorem seed29437 (r : Model) : Yes (asgn r) (seeds 29437) :=
  moveClause r 29437 (sparseMask 0x47018301a301aa01c00790079e084a085608ee08f6090109610968096e0bc7312931313171317933eb33ed33f733ff344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 8 7 0 6 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_0_9_up r 7 h15)
    (cut8_6_9_up r 0 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_0_8_us r 7 h10)
    (cut7_6_8_us r 0 h8)
    (cut7_9_8_up r 6 h23)
    (cut0_8_7_9s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut0_6_7_us r 0 h13)
    (cut0_9_7_6s r h7)
    (cut6_8_z_9s r 0 h6)
    (cut6_7_z_8s r 0 h9)
    (cut6_0_z_7s r 0 h12)
    (cut6_9_z_us r 0 6 h14)
    (cut9_8_z_up r 6 9 h22)
    (cut9_7_z_up r 6 8 h20)
    (cut9_0_z_up r 6 7 h16)
    (cut9_6_z_up r 6 0 h18)

theorem seed29438 (r : Model) : Yes (asgn r) (seeds 29438) :=
  moveClause r 29438 (sparseMask 0x4101a302c202d403d003e207bb084a085608ee08f6092f0968096e09e30aaf317f31af31b131b331b531f132513253373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_1_9_up r 7 h15)
    (cut8_2_9_up r 1 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_1_8_us r 7 h10)
    (cut7_2_8_us r 1 h9)
    (cut7_9_8_up r 2 h23)
    (cut1_8_7_9s r h5)
    (cut1_7_z_8s r 7 h12)
    (cut1_2_7_us r 1 h7)
    (cut1_9_7_us r 2 h13)
    (cut2_8_z_9s r 1 h8)
    (cut2_7_z_8s r 1 h11)
    (cut2_1_z_7s r 1 h6)
    (cut2_9_z_us r 1 2 h14)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h20)
    (cut9_1_z_up r 2 7 h16)
    (cut9_2_z_up r 2 1 h18)

theorem seed29439 (r : Model) : Yes (asgn r) (seeds 29439) :=
  moveClause r 29439 (sparseMask 0x9301a301aa01c003d003e207bb084a085608ee08f609130968096e09d10c8d3089308f31713179318131b131b531b7377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6663 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h17)
    (cut8_0_9_up r 2 h15)
    (cut8_9_z_up r 9 0 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_2_8_us r 7 h7)
    (cut7_0_8_us r 2 h10)
    (cut7_9_8_up r 0 h23)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h8)
    (cut2_0_7_us r 2 h12)
    (cut2_9_7_us r 0 h9)
    (cut0_8_z_9s r 2 h6)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut0_9_z_us r 2 0 h14)
    (cut9_8_z_up r 0 9 h22)
    (cut9_7_z_up r 0 8 h20)
    (cut9_2_z_up r 0 7 h18)
    (cut9_0_z_up r 0 2 h16)

end ElevenFiveSAT
