import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26240 (r : Model) : Yes (asgn r) (seeds 26240) :=
  moveClause r 26240 (sparseMask 0x3700d1029902c303a703d104d90719072f079108a108b308e30a410a970ad1313731913195323d323f3273327536113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 8 3 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_6_us r 1 h13)
    (cut1_3_6_8s r h6)
    (cut1_2_6_us r 3 h10)
    (cut1_6_z_us r 6 2 h19)
    (cut8_1_z_us r 1 6 h23)
    (cut8_3_z_us r 1 8 h20)
    (cut8_2_z_us r 1 3 h21)
    (cut8_6_z_us r 1 2 h17)
    (cut3_1_8_6s r h5)
    (cut3_8_z_us r 8 1 h15)
    (cut3_2_8_us r 3 h11)
    (cut3_6_8_us r 2 h8)
    (cut2_1_z_6s r 3 h9)
    (cut2_8_z_us r 3 1 h16)
    (cut2_3_z_8s r 3 h12)
    (cut2_6_z_us r 3 2 h18)
    (cut6_1_z_us r 2 6 h24)
    (cut6_8_z_us r 2 1 h14)
    (cut6_3_z_8s r 2 h7)
    (cut6_2_z_us r 2 3 h22)

theorem seed26241 (r : Model) : Yes (asgn r) (seeds 26241) :=
  moveClause r 26241 (sparseMask 0x5500d102c202d404d904ea05db05ec08b308c508f60921094b096e0a410adf0b7131cf31d331ef326b326d327b38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_3_9_8s r h6)
    (cut1_4_9_us r 3 h12)
    (cut1_9_z_us r 9 4 h14)
    (cut8_1_z_9p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_4_z_us r 1 3 h17)
    (cut8_9_z_up r 1 4 h24)
    (cut3_1_8_9s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_9_8_us r 4 h7)
    (cut4_1_z_9s r 3 h11)
    (cut4_8_z_us r 3 1 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_9_z_us r 3 4 h13)
    (cut9_1_z_up r 4 9 h20)
    (cut9_8_z_up r 4 1 h23)
    (cut9_3_z_up r 4 8 h21)
    (cut9_4_z_up r 4 3 h22)

theorem seed26242 (r : Model) : Yes (asgn r) (seeds 26242) :=
  moveClause r 26242 (sparseMask 0x5f00d102c004d905db08b308c5099109b509d00a410adf0b75320332073223326b326d327d381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_3_10_8s r h6)
    (cut1_4_10_us r 3 h12)
    (cut1_10_z_us r 10 4 h14)
    (cut8_1_z_10p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_4_z_us r 1 3 h17)
    (cut8_10_z_up r 1 4 h20)
    (cut3_1_8_10s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_10_8_us r 4 h7)
    (cut4_1_z_10s r 3 h11)
    (cut4_8_z_us r 3 1 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_1_z_up r 4 10)
    (cut10_8_z_up r 4 1)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)

theorem seed26243 (r : Model) : Yes (asgn r) (seeds 26243) :=
  moveClause r 26243 (sparseMask 0x5500d102c202d404d904ea06c106d008b308d508f608fd0957096e0a410aed310131d731db31ef326f327135b338033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 3 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_3_9_8s r h6)
    (cut1_5_9_us r 3 h12)
    (cut1_9_z_5s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_5_z_us r 1 3 h17)
    (cut8_9_z_up r 1 5 h24)
    (cut3_1_8_9s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_5_8_us r 3 h9)
    (cut3_9_8_5s r h7)
    (cut5_1_z_9s r 3 h11)
    (cut5_8_z_us r 3 1 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_9_z_us r 3 5 h14)
    (cut9_1_z_up r 5 9 h20)
    (cut9_8_z_up r 5 1 h23)
    (cut9_3_z_up r 5 8 h21)
    (cut9_5_z_up r 5 3 h22)

theorem seed26244 (r : Model) : Yes (asgn r) (seeds 26244) :=
  moveClause r 26244 (sparseMask 0x1fd02c0041304d906c108b308d5097109bf09d00a410aed310b320b320f3223326f327135b5381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_3_10_8s r h6)
    (cut1_5_10_us r 3 h12)
    (cut1_10_z_5s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_5_z_us r 1 3 h17)
    (cut8_10_z_up r 1 5 h20)
    (cut3_1_8_10s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_5_8_us r 3 h9)
    (cut3_10_8_5s r h7)
    (cut5_1_z_10s r 3 h11)
    (cut5_8_z_us r 3 1 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_10_z_us r 3 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)

theorem seed26245 (r : Model) : Yes (asgn r) (seeds 26245) :=
  moveClause r 26245 (sparseMask 0x5f00d102c004d9079108b308e3097509c709d00a410af9314b3213321732233273327536b1381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 3 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_3_10_8s r h6)
    (cut1_6_10_us r 3 h12)
    (cut1_10_z_6s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_6_z_us r 1 3 h17)
    (cut8_10_z_up r 1 6 h20)
    (cut3_1_8_10s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_6_8_us r 3 h9)
    (cut3_10_8_6s r h7)
    (cut6_1_z_10s r 3 h11)
    (cut6_8_z_us r 3 1 h15)
    (cut6_3_z_8s r 3 h8)
    (cut6_10_z_us r 3 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)

theorem seed26246 (r : Model) : Yes (asgn r) (seeds 26246) :=
  moveClause r 26246 (sparseMask 0x1e502af02c3041304d906ed07810791083d084b08b308ef0a410b03312d31373169316d3277327933df36113613379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 8 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_6_us r 1 h14)
    (cut1_3_6_8s r h8)
    (cut1_7_6_us r 3 h15)
    (cut1_6_z_7s r 6 h13)
    (cut8_1_z_us r 1 6 h23)
    (cut8_3_z_us r 1 8 h22)
    (cut8_7_z_us r 1 3 h18)
    (cut8_6_z_us r 1 7 h20)
    (cut3_1_8_6s r h7)
    (cut3_8_z_us r 8 1 h17)
    (cut3_7_8_us r 3 h11)
    (cut3_6_8_7s r h6)
    (cut7_1_z_us r 3 6 h24)
    (cut7_8_z_us r 3 1 h16)
    (cut7_3_z_8s r 3 h10)
    (cut7_6_z_us r 3 7 h21)
    (cut6_1_7_us r 6 h12)
    (cut6_8_7_us r 1 h9)
    (cut6_3_7_8s r h5)
    (cut6_7_z_us r 7 3 h19)

theorem seed26247 (r : Model) : Yes (asgn r) (seeds 26247) :=
  moveClause r 26247 (sparseMask 0x5500d102c202d404d904ea084b085608b308ef08f609050969096e0a410b03317f31e731eb31ef32773279379f38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 3 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_3_9_8s r h6)
    (cut1_7_9_us r 3 h12)
    (cut1_9_z_7s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_7_z_us r 1 3 h17)
    (cut8_9_z_up r 1 7 h24)
    (cut3_1_8_9s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_9_8_7s r h7)
    (cut7_1_z_9s r 3 h11)
    (cut7_8_z_us r 3 1 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_9_z_us r 3 7 h14)
    (cut9_1_z_up r 7 9 h20)
    (cut9_8_z_up r 7 1 h23)
    (cut9_3_z_up r 7 8 h21)
    (cut9_7_z_up r 7 3 h22)

theorem seed26248 (r : Model) : Yes (asgn r) (seeds 26248) :=
  moveClause r 26248 (sparseMask 0x5f00d102c004d9084b08b308ef097909cd09d00a410b033189321b321f32233277327937a1381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 3 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_3_10_8s r h6)
    (cut1_7_10_us r 3 h12)
    (cut1_10_z_7s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_3_z_us r 1 8 h18)
    (cut8_7_z_us r 1 3 h17)
    (cut8_10_z_up r 1 7 h20)
    (cut3_1_8_10s r h5)
    (cut3_8_z_us r 8 1 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_10_8_7s r h7)
    (cut7_1_z_10s r 3 h11)
    (cut7_8_z_us r 3 1 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_10_z_us r 3 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)

theorem seed26249 (r : Model) : Yes (asgn r) (seeds 26249) :=
  moveClause r 26249 (sparseMask 0x1e502c302d4041304d904ea06f90790079e08b308f60961096e0a410b113137314131df31e3327b33ff36113613385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 3 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_6_us r 1 h14)
    (cut1_3_6_8s r h8)
    (cut1_9_6_us r 3 h13)
    (cut1_6_z_9s r 6 h12)
    (cut8_1_z_us r 1 6 h18)
    (cut8_3_z_us r 1 8 h17)
    (cut8_9_z_up r 1 3 h24)
    (cut8_6_z_9p r 1 h21)
    (cut3_1_8_6s r h7)
    (cut3_8_z_us r 8 1 h16)
    (cut3_9_8_us r 3 h10)
    (cut3_6_8_9s r h6)
    (cut9_1_z_up r 3 6 h19)
    (cut9_8_z_up r 3 1 h23)
    (cut9_3_z_up r 3 8 h20)
    (cut9_6_z_up r 3 9 h22)
    (cut6_1_9_us r 6 h11)
    (cut6_8_9_us r 1 h9)
    (cut6_3_9_8s r h5)
    (cut6_9_z_us r 9 3 h15)

theorem seed26250 (r : Model) : Yes (asgn r) (seeds 26250) :=
  moveClause r 26250 (sparseMask 0x1eb02c302d4041304c404d904ea07c1084a085608b308ee08f60969096e0a410b113175317f31e731eb327b371337153863) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h12)
    (cut1_3_7_8s r h7)
    (cut1_9_7_us r 3 h11)
    (cut1_7_z_9s r 7 h10)
    (cut8_1_z_us r 1 7 h16)
    (cut8_3_z_us r 1 8 h15)
    (cut8_9_z_up r 1 3 h24)
    (cut8_7_z_9p r 1 h20)
    (cut3_1_8_7s r h6)
    (cut3_8_z_us r 8 1 h14)
    (cut3_9_8_us r 3 h8)
    (cut3_7_8_9s r h5)
    (cut9_1_z_up r 3 7 h17)
    (cut9_8_z_up r 3 1 h23)
    (cut9_3_z_up r 3 8 h19)
    (cut9_7_z_up r 3 9 h21)
    (cut7_1_9_us r 7 h9)
    (cut7_8_9_up r 1 h22)
    (cut7_3_9_8p r h18)
    (cut7_9_z_us r 9 3 h13)

theorem seed26251 (r : Model) : Yes (asgn r) (seeds 26251) :=
  moveClause r 26251 (sparseMask 0x5f00d102c004d904ea08b308f6096e09810a410b1131f732233227327b381b381d3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7482 r) rfl
  let h7 := neg h (eq7481 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_3_10_8s r h7)
    (cut1_9_10_us r 3 h9)
    (cut1_10_z_9s r 10 h11)
    (cut8_1_z_10p r 1 h14)
    (cut8_3_z_us r 1 8 h13)
    (cut8_9_z_up r 1 3 h17)
    (cut8_10_z_9p r 1)
    (cut3_1_8_10s r h6)
    (cut3_8_z_us r 8 1 h12)
    (cut3_9_8_us r 3 h8)
    (cut3_10_8_9s r h5)
    (cut9_1_z_10p r 3)
    (cut9_8_z_up r 3 1 h16)
    (cut9_3_z_up r 3 8 h15)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)

theorem seed26252 (r : Model) : Yes (asgn r) (seeds 26252) :=
  moveClause r 26252 (sparseMask 0x1f702c2041304d908b3090f09d00a410b1531ef31f73227327d380338053875) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h11)
    (cut1_3_9_8s r h7)
    (cut1_10_9_us r 3 h10)
    (cut1_9_z_10s r 9 h9)
    (cut8_1_z_9p r 1 h14)
    (cut8_3_z_us r 1 8 h13)
    (cut8_10_z_up r 1 3 h15)
    (cut8_9_z_10p r 1)
    (cut3_1_8_9s r h6)
    (cut3_8_z_us r 8 1 h12)
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_8_z_up r 3 1)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed26253 (r : Model) : Yes (asgn r) (seeds 26253) :=
  moveClause r 26253 (sparseMask 0x5500d102c204d908b3090f09d00a410b1531ef31f73227327d380338053875) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h11)
    (cut1_3_9_8s r h7)
    (cut1_10_9_us r 3 h10)
    (cut1_9_z_10s r 9 h9)
    (cut8_1_z_9p r 1 h14)
    (cut8_3_z_us r 1 8 h13)
    (cut8_10_z_up r 1 3 h15)
    (cut8_9_z_10p r 1)
    (cut3_1_8_9s r h6)
    (cut3_8_z_us r 8 1 h12)
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_8_z_up r 3 1)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed26254 (r : Model) : Yes (asgn r) (seeds 26254) :=
  moveClause r 26254 (sparseMask 0x1fd02c003d1051b05db08a108c50991099d09d00a410ab30b333199319d32233297329932e1381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_4_10_8s r h6)
    (cut1_2_10_us r 4 h9)
    (cut1_10_z_us r 10 2 h14)
    (cut8_1_z_10p r 1 h19)
    (cut8_4_z_us r 1 8 h17)
    (cut8_2_z_us r 1 4 h18)
    (cut8_10_z_up r 1 2 h20)
    (cut4_1_8_10s r h5)
    (cut4_8_z_us r 8 1 h15)
    (cut4_2_8_us r 4 h11)
    (cut4_10_8_us r 2 h7)
    (cut2_1_z_10s r 4 h8)
    (cut2_8_z_us r 4 1 h16)
    (cut2_4_z_8s r 4 h12)
    (cut2_10_z_us r 4 2 h13)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut10_4_z_up r 2 8)
    (cut10_2_z_up r 2 4)

theorem seed26255 (r : Model) : Yes (asgn r) (seeds 26255) :=
  moveClause r 26255 (sparseMask 0x55010b02c202d404d904ea05db05ec08b308c508f60921093d096e0a410b110b4131c731cb31ef326b326d32df38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 4 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_4_9_8s r h6)
    (cut1_3_9_us r 4 h12)
    (cut1_9_z_us r 9 3 h14)
    (cut8_1_z_9p r 1 h19)
    (cut8_4_z_us r 1 8 h17)
    (cut8_3_z_us r 1 4 h18)
    (cut8_9_z_up r 1 3 h24)
    (cut4_1_8_9s r h5)
    (cut4_8_z_us r 8 1 h15)
    (cut4_3_8_us r 4 h8)
    (cut4_9_8_us r 3 h7)
    (cut3_1_z_9s r 4 h11)
    (cut3_8_z_us r 4 1 h16)
    (cut3_4_z_8s r 4 h9)
    (cut3_9_z_us r 4 3 h13)
    (cut9_1_z_up r 3 9 h20)
    (cut9_8_z_up r 3 1 h23)
    (cut9_4_z_up r 3 8 h22)
    (cut9_3_z_up r 3 4 h21)

theorem seed26256 (r : Model) : Yes (asgn r) (seeds 26256) :=
  moveClause r 26256 (sparseMask 0x1f702c202d4051b05db05ec084b085608c508ef08f609050969096e0a410b63317f31e731eb31ef32db32dd37cb38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_4_9_8s r h6)
    (cut1_7_9_us r 4 h12)
    (cut1_9_z_7s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_4_z_us r 1 8 h18)
    (cut8_7_z_us r 1 4 h17)
    (cut8_9_z_up r 1 7 h24)
    (cut4_1_8_9s r h5)
    (cut4_8_z_us r 8 1 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h7)
    (cut7_1_z_9s r 4 h11)
    (cut7_8_z_us r 4 1 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h14)
    (cut9_1_z_up r 7 9 h20)
    (cut9_8_z_up r 7 1 h23)
    (cut9_4_z_up r 7 8 h21)
    (cut9_7_z_up r 7 4 h22)

theorem seed26257 (r : Model) : Yes (asgn r) (seeds 26257) :=
  moveClause r 26257 (sparseMask 0x55010b02c202d405db05ec084b085608c508ef08f609050969096e0a410b63317f31e731eb31ef32db32dd37cb38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 4 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_4_9_8s r h6)
    (cut1_7_9_us r 4 h12)
    (cut1_9_z_7s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_4_z_us r 1 8 h18)
    (cut8_7_z_us r 1 4 h17)
    (cut8_9_z_up r 1 7 h24)
    (cut4_1_8_9s r h5)
    (cut4_8_z_us r 8 1 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h7)
    (cut7_1_z_9s r 4 h11)
    (cut7_8_z_us r 4 1 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h14)
    (cut9_1_z_up r 7 9 h20)
    (cut9_8_z_up r 7 1 h23)
    (cut9_4_z_up r 7 8 h21)
    (cut9_7_z_up r 7 4 h22)

theorem seed26258 (r : Model) : Yes (asgn r) (seeds 26258) :=
  moveClause r 26258 (sparseMask 0x1fd02c0051b05db084b08c508ef097909cd09d00a410b633189321b321f322332db32dd37cd381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_4_10_8s r h6)
    (cut1_7_10_us r 4 h12)
    (cut1_10_z_7s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_4_z_us r 1 8 h18)
    (cut8_7_z_us r 1 4 h17)
    (cut8_10_z_up r 1 7 h20)
    (cut4_1_8_10s r h5)
    (cut4_8_z_us r 8 1 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h7)
    (cut7_1_z_10s r 4 h11)
    (cut7_8_z_us r 4 1 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed26259 (r : Model) : Yes (asgn r) (seeds 26259) :=
  moveClause r 26259 (sparseMask 0x2c302d4030b03d003e2051b05db05ec088f08c508f60921092f096e0a410a5f0b713197319b31f1327f328132df38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h16)
    (cut1_4_z_8s r 2 h12)
    (cut1_9_z_us r 2 4 h14)
    (cut1_2_z_9s r 2 h9)
    (cut8_1_z_us r 1 2 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_9_z_up r 1 4 h24)
    (cut8_2_z_9p r 1 h20)
    (cut4_1_8_us r 2 h11)
    (cut4_8_z_us r 8 1 h15)
    (cut4_9_8_us r 4 h7)
    (cut4_2_8_9s r h5)
    (cut9_1_z_up r 4 2 h19)
    (cut9_8_z_up r 4 1 h23)
    (cut9_4_z_up r 4 8 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut2_1_9_us r 2 h8)
    (cut2_8_9_us r 1 h10)
    (cut2_4_9_8s r h6)
    (cut2_9_z_us r 9 4 h13)

theorem seed26260 (r : Model) : Yes (asgn r) (seeds 26260) :=
  moveClause r 26260 (sparseMask 0x2c302d4041904d804ea051b05db05ec088f08c508f60921093d096e0a410ac30b713197319b31c731cb329332df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_4_z_8s r 3 h12)
    (cut1_9_z_us r 3 4 h14)
    (cut1_3_z_9s r 3 h10)
    (cut8_1_z_us r 1 3 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_9_z_up r 1 4 h24)
    (cut8_3_z_9p r 1 h20)
    (cut4_1_8_us r 3 h11)
    (cut4_8_z_us r 8 1 h15)
    (cut4_9_8_us r 4 h7)
    (cut4_3_8_9s r h5)
    (cut9_1_z_up r 4 3 h19)
    (cut9_8_z_up r 4 1 h23)
    (cut9_4_z_up r 4 8 h22)
    (cut9_3_z_up r 4 9 h21)
    (cut3_1_9_us r 3 h9)
    (cut3_8_9_us r 1 h8)
    (cut3_4_9_8s r h6)
    (cut3_9_z_us r 9 4 h13)

theorem seed26261 (r : Model) : Yes (asgn r) (seeds 26261) :=
  moveClause r 26261 (sparseMask 0x1eb02c302d4051b05c605db05ec07c1084a085608c508ee08f60969096e0a410b713175317f31e731eb32df37173719387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h12)
    (cut1_4_7_8s r h7)
    (cut1_9_7_us r 4 h11)
    (cut1_7_z_9s r 7 h10)
    (cut8_1_z_us r 1 7 h16)
    (cut8_4_z_us r 1 8 h15)
    (cut8_9_z_up r 1 4 h24)
    (cut8_7_z_9p r 1 h20)
    (cut4_1_8_7s r h6)
    (cut4_8_z_us r 8 1 h14)
    (cut4_9_8_us r 4 h8)
    (cut4_7_8_9s r h5)
    (cut9_1_z_up r 4 7 h17)
    (cut9_8_z_up r 4 1 h23)
    (cut9_4_z_up r 4 8 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut7_1_9_us r 7 h9)
    (cut7_8_9_up r 1 h22)
    (cut7_4_9_8p r h18)
    (cut7_9_z_us r 9 4 h13)

theorem seed26262 (r : Model) : Yes (asgn r) (seeds 26262) :=
  moveClause r 26262 (sparseMask 0x1fd02c0051b05db05ec08c508f6096e09810a410b7131f73223322732df381f38213881) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_4_10_8s r h7)
    (cut1_9_10_us r 4 h9)
    (cut1_10_z_9s r 10 h11)
    (cut8_1_z_10p r 1 h14)
    (cut8_4_z_us r 1 8 h13)
    (cut8_9_z_up r 1 4 h17)
    (cut8_10_z_9p r 1)
    (cut4_1_8_10s r h6)
    (cut4_8_z_us r 8 1 h12)
    (cut4_9_8_us r 4 h8)
    (cut4_10_8_9s r h5)
    (cut9_1_z_10p r 4)
    (cut9_8_z_up r 4 1 h16)
    (cut9_4_z_up r 4 8 h15)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed26263 (r : Model) : Yes (asgn r) (seeds 26263) :=
  moveClause r 26263 (sparseMask 0x2c3031103ce051b05db088f08c50991099d09d00a410a5f0b753197319b32253297329932e138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h16)
    (cut1_4_z_8s r 2 h12)
    (cut1_10_z_us r 2 4 h14)
    (cut1_2_z_10s r 2 h9)
    (cut8_1_z_us r 1 2 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_10_z_up r 1 4 h20)
    (cut8_2_z_10p r 1 h19)
    (cut4_1_8_us r 2 h11)
    (cut4_8_z_us r 8 1 h15)
    (cut4_10_8_us r 4 h7)
    (cut4_2_8_10s r h5)
    (cut10_1_z_up r 4 2)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)
    (cut10_2_z_up r 4 10)
    (cut2_1_10_us r 2 h8)
    (cut2_8_10_us r 1 h10)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h13)

theorem seed26264 (r : Model) : Yes (asgn r) (seeds 26264) :=
  moveClause r 26264 (sparseMask 0x2c3041f04d6051b05db088f08c5099109a909d00a410ac30b753197319b31fb31ff32ab32e138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_4_z_8s r 3 h12)
    (cut1_10_z_us r 3 4 h14)
    (cut1_3_z_10s r 3 h10)
    (cut8_1_z_us r 1 3 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_10_z_up r 1 4 h20)
    (cut8_3_z_10p r 1 h19)
    (cut4_1_8_us r 3 h11)
    (cut4_8_z_us r 8 1 h15)
    (cut4_10_8_us r 4 h7)
    (cut4_3_8_10s r h5)
    (cut10_1_z_up r 4 3)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h9)
    (cut3_8_10_us r 1 h8)
    (cut3_4_10_8s r h6)
    (cut3_10_z_us r 10 4 h13)

theorem seed26265 (r : Model) : Yes (asgn r) (seeds 26265) :=
  moveClause r 26265 (sparseMask 0x1eb02c3051b05c405db07c7084808c508ec09cd09d00a410b7531753189321b321f32e137173719388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h12)
    (cut1_4_7_8s r h7)
    (cut1_10_7_us r 4 h11)
    (cut1_7_z_10s r 7 h10)
    (cut8_1_z_us r 1 7 h16)
    (cut8_4_z_us r 1 8 h15)
    (cut8_10_z_up r 1 4 h20)
    (cut8_7_z_10p r 1 h18)
    (cut4_1_8_7s r h6)
    (cut4_8_z_us r 8 1 h14)
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut10_1_z_up r 4 7)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_1_10_us r 7 h9)
    (cut7_8_10_up r 1 h19)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h13)

theorem seed26266 (r : Model) : Yes (asgn r) (seeds 26266) :=
  moveClause r 26266 (sparseMask 0x1f702c2051b05db08c5090f09d00a410b7531ef31f7322732e138073809388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h11)
    (cut1_4_9_8s r h7)
    (cut1_10_9_us r 4 h10)
    (cut1_9_z_10s r 9 h9)
    (cut8_1_z_9p r 1 h14)
    (cut8_4_z_us r 1 8 h13)
    (cut8_10_z_up r 1 4 h15)
    (cut8_9_z_10p r 1)
    (cut4_1_8_9s r h6)
    (cut4_8_z_us r 8 1 h12)
    (cut4_10_8_us r 4 h8)
    (cut4_9_8_10s r h5)
    (cut10_1_z_up r 4 9)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed26267 (r : Model) : Yes (asgn r) (seeds 26267) :=
  moveClause r 26267 (sparseMask 0x55013902c202d4040104d904ea06c106d008d508f60921096e0a410b1131ef32373239326f3271336f351f3521380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq7100 r) rfl
  let h8 := neg h (eq7099 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 5 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h14)
    (cut1_5_9_8s r h6)
    (cut1_3_9_5s r h8)
    (cut1_9_z_us r 9 3 h15)
    (cut8_1_z_9p r 1 h19)
    (cut8_5_z_us r 1 8 h17)
    (cut8_3_z_us r 1 5 h18)
    (cut8_9_z_up r 1 3 h24)
    (cut5_1_8_9s r h5)
    (cut5_8_z_us r 8 1 h16)
    (cut5_3_8_us r 5 h10)
    (cut5_9_8_us r 3 h9)
    (cut3_1_5_9s r h7)
    (cut3_8_5_us r 1 h13)
    (cut3_5_z_8s r 5 h11)
    (cut3_9_5_us r 3 h12)
    (cut9_1_z_up r 3 9 h20)
    (cut9_8_z_up r 3 1 h23)
    (cut9_5_z_up r 3 8 h22)
    (cut9_3_z_up r 3 5 h21)

theorem seed26268 (r : Model) : Yes (asgn r) (seeds 26268) :=
  moveClause r 26268 (sparseMask 0x1fd02c0040104d9061506c108d5099109d00a410b1532233237323b326f327133733533353538233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7110 r) rfl
  let h8 := neg h (eq7109 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h14)
    (cut1_5_10_8s r h6)
    (cut1_3_10_5s r h8)
    (cut1_10_z_us r 10 3 h15)
    (cut8_1_z_10p r 1 h19)
    (cut8_5_z_us r 1 8 h17)
    (cut8_3_z_us r 1 5 h18)
    (cut8_10_z_up r 1 3 h20)
    (cut5_1_8_10s r h5)
    (cut5_8_z_us r 8 1 h16)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h9)
    (cut3_1_5_10s r h7)
    (cut3_8_5_us r 1 h13)
    (cut3_5_z_8s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_5_z_up r 3 8)
    (cut10_3_z_up r 3 5)

theorem seed26269 (r : Model) : Yes (asgn r) (seeds 26269) :=
  moveClause r 26269 (sparseMask 0x29902c302f903a703d1061506c106e70791088f08d508e30a410a5f30e330e53139319f31a3323d323f336333653669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 8 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h18)
    (cut1_5_z_8s r 2 h12)
    (cut1_6_z_5s r 2 h15)
    (cut1_2_z_6s r 2 h10)
    (cut8_1_z_us r 1 2 h23)
    (cut8_5_z_us r 1 8 h20)
    (cut8_6_z_us r 1 5 h19)
    (cut8_2_z_us r 1 6 h21)
    (cut5_1_8_us r 2 h11)
    (cut5_8_z_us r 8 1 h17)
    (cut5_6_8_us r 5 h8)
    (cut5_2_8_6s r h5)
    (cut6_1_z_us r 5 2 h24)
    (cut6_8_z_us r 5 1 h16)
    (cut6_5_z_8s r 5 h7)
    (cut6_2_z_us r 5 6 h22)
    (cut2_1_6_us r 2 h9)
    (cut2_8_6_us r 1 h13)
    (cut2_5_6_8s r h6)
    (cut2_6_z_5s r 6 h14)

theorem seed26270 (r : Model) : Yes (asgn r) (seeds 26270) :=
  moveClause r 26270 (sparseMask 0x1fd02c0061506c106e7079108d508e3097509c709d00a41314b3217322333633365353b370138233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7340 r) rfl
  let h8 := neg h (eq7113 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h11)
    (cut1_5_10_8s r h6)
    (cut1_6_10_5s r h8)
    (cut1_10_z_6s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_5_z_us r 1 8 h18)
    (cut8_6_z_us r 1 5 h17)
    (cut8_10_z_up r 1 6 h20)
    (cut5_1_8_10s r h5)
    (cut5_8_z_us r 8 1 h16)
    (cut5_6_8_us r 5 h10)
    (cut5_10_8_6s r h7)
    (cut6_1_z_10s r 5 h12)
    (cut6_8_z_us r 5 1 h15)
    (cut6_5_z_8s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)

theorem seed26271 (r : Model) : Yes (asgn r) (seeds 26271) :=
  moveClause r 26271 (sparseMask 0x2af02c302ff03bd03d1061506c107b1084b088f08d508ef0a410a5f30ed30ef3177319f31a3325132533369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 8 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h18)
    (cut1_5_z_8s r 2 h12)
    (cut1_7_z_5s r 2 h15)
    (cut1_2_z_7s r 2 h10)
    (cut8_1_z_us r 1 2 h23)
    (cut8_5_z_us r 1 8 h20)
    (cut8_7_z_us r 1 5 h19)
    (cut8_2_z_us r 1 7 h21)
    (cut5_1_8_us r 2 h11)
    (cut5_8_z_us r 8 1 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_2_8_7s r h5)
    (cut7_1_z_us r 5 2 h24)
    (cut7_8_z_us r 5 1 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_2_z_us r 5 7 h22)
    (cut2_1_7_us r 2 h9)
    (cut2_8_7_us r 1 h13)
    (cut2_5_7_8s r h6)
    (cut2_7_z_5s r 7 h14)

theorem seed26272 (r : Model) : Yes (asgn r) (seeds 26272) :=
  moveClause r 26272 (sparseMask 0x1e502af02c3061506c106ed0781079107b1083d084b08d508ef0a4131373169316d3369336b33df34eb3619361b37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7225 r) rfl
  let h8 := neg h (eq7224 r) rfl
  let h9 := neg h (eq7073 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6880 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 8 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_6_us r 1 h15)
    (cut1_5_6_8s r h8)
    (cut1_7_6_5s r h9)
    (cut1_6_z_7s r 6 h14)
    (cut8_1_z_us r 1 6 h23)
    (cut8_5_z_us r 1 8 h22)
    (cut8_7_z_us r 1 5 h18)
    (cut8_6_z_us r 1 7 h20)
    (cut5_1_8_6s r h7)
    (cut5_8_z_us r 8 1 h17)
    (cut5_7_8_us r 5 h12)
    (cut5_6_8_7s r h6)
    (cut7_1_z_us r 5 6 h24)
    (cut7_8_z_us r 5 1 h16)
    (cut7_5_z_8s r 5 h11)
    (cut7_6_z_us r 5 7 h21)
    (cut6_1_7_us r 6 h13)
    (cut6_8_7_us r 1 h10)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h19)

theorem seed26273 (r : Model) : Yes (asgn r) (seeds 26273) :=
  moveClause r 26273 (sparseMask 0x1fd02c0061506c107b1084b08d508ef097909cd09d00a413189321f32233369336b353d37ed38233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7458 r) rfl
  let h8 := neg h (eq7114 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h11)
    (cut1_5_10_8s r h6)
    (cut1_7_10_5s r h8)
    (cut1_10_z_7s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_5_z_us r 1 8 h18)
    (cut8_7_z_us r 1 5 h17)
    (cut8_10_z_up r 1 7 h20)
    (cut5_1_8_10s r h5)
    (cut5_8_z_us r 8 1 h16)
    (cut5_7_8_us r 5 h10)
    (cut5_10_8_7s r h7)
    (cut7_1_z_10s r 5 h12)
    (cut7_8_z_us r 5 1 h15)
    (cut7_5_z_8s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)

theorem seed26274 (r : Model) : Yes (asgn r) (seeds 26274) :=
  moveClause r 26274 (sparseMask 0x2c302d4030b03d003e2061506c106d0088f08d508f608fd096e0a410a5f31013103319f31a331f1327f3281336f38373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h16)
    (cut1_5_z_8s r 2 h12)
    (cut1_9_z_5s r 2 h14)
    (cut1_2_z_9s r 2 h9)
    (cut8_1_z_us r 1 2 h18)
    (cut8_5_z_us r 1 8 h17)
    (cut8_9_z_up r 1 5 h24)
    (cut8_2_z_9p r 1 h20)
    (cut5_1_8_us r 2 h11)
    (cut5_8_z_us r 8 1 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_2_8_9s r h5)
    (cut9_1_z_up r 5 2 h19)
    (cut9_8_z_up r 5 1 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_2_z_up r 5 9 h21)
    (cut2_1_9_us r 2 h8)
    (cut2_8_9_us r 1 h10)
    (cut2_5_9_8s r h6)
    (cut2_9_z_5s r 9 h13)

theorem seed26275 (r : Model) : Yes (asgn r) (seeds 26275) :=
  moveClause r 26275 (sparseMask 0x2c302d4041904d804ea061506c106d0088f08d508f608fd096e0a410ac33101319f31a331c731cb32393293336f385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_5_z_8s r 3 h13)
    (cut1_9_z_5s r 3 h14)
    (cut1_3_z_9s r 3 h11)
    (cut8_1_z_us r 1 3 h18)
    (cut8_5_z_us r 1 8 h17)
    (cut8_9_z_up r 1 5 h24)
    (cut8_3_z_9p r 1 h20)
    (cut5_1_8_us r 3 h12)
    (cut5_8_z_us r 8 1 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_3_8_9s r h5)
    (cut9_1_z_up r 5 3 h19)
    (cut9_8_z_up r 5 1 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_3_z_up r 5 9 h21)
    (cut3_1_9_us r 3 h10)
    (cut3_8_9_us r 1 h8)
    (cut3_5_9_8s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed26276 (r : Model) : Yes (asgn r) (seeds 26276) :=
  moveClause r 26276 (sparseMask 0x1fd02c0061506c106d008d508f608fd096e09810a4131f73223336f3541382338253895) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq7116 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_5_10_8s r h7)
    (cut1_9_10_5s r h8)
    (cut1_10_z_9s r 10 h11)
    (cut8_1_z_10p r 1 h14)
    (cut8_5_z_us r 1 8 h13)
    (cut8_9_z_up r 1 5 h17)
    (cut8_10_z_9p r 1)
    (cut5_1_8_10s r h6)
    (cut5_8_z_us r 8 1 h12)
    (cut5_9_8_us r 5 h9)
    (cut5_10_8_9s r h5)
    (cut9_1_z_10p r 5)
    (cut9_8_z_up r 5 1 h16)
    (cut9_5_z_up r 5 8 h15)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)

theorem seed26277 (r : Model) : Yes (asgn r) (seeds 26277) :=
  moveClause r 26277 (sparseMask 0x2c3031103ce061506c1088f08d5097109d00a410a5f310b310d319f31a33225329732993373384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h16)
    (cut1_5_z_8s r 2 h12)
    (cut1_10_z_5s r 2 h14)
    (cut1_2_z_10s r 2 h9)
    (cut8_1_z_us r 1 2 h18)
    (cut8_5_z_us r 1 8 h17)
    (cut8_10_z_up r 1 5 h20)
    (cut8_2_z_10p r 1 h19)
    (cut5_1_8_us r 2 h11)
    (cut5_8_z_us r 8 1 h15)
    (cut5_10_8_us r 5 h7)
    (cut5_2_8_10s r h5)
    (cut10_1_z_up r 5 2)
    (cut10_8_z_up r 5 1)
    (cut10_5_z_up r 5 8)
    (cut10_2_z_up r 5 10)
    (cut2_1_10_us r 2 h8)
    (cut2_8_10_us r 1 h10)
    (cut2_5_10_8s r h6)
    (cut2_10_z_5s r 10 h13)

theorem seed26278 (r : Model) : Yes (asgn r) (seeds 26278) :=
  moveClause r 26278 (sparseMask 0x2c3041f04d6061506c1088f08d5097109d00a410ac3310b319f31a331fb31ff323b32ab3373386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_5_z_8s r 3 h13)
    (cut1_10_z_5s r 3 h14)
    (cut1_3_z_10s r 3 h11)
    (cut8_1_z_us r 1 3 h18)
    (cut8_5_z_us r 1 8 h17)
    (cut8_10_z_up r 1 5 h20)
    (cut8_3_z_10p r 1 h19)
    (cut5_1_8_us r 3 h12)
    (cut5_8_z_us r 8 1 h15)
    (cut5_10_8_us r 5 h7)
    (cut5_3_8_10s r h5)
    (cut10_1_z_up r 5 3)
    (cut10_8_z_up r 5 1)
    (cut10_5_z_up r 5 8)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h10)
    (cut3_8_10_us r 1 h8)
    (cut3_5_10_8s r h6)
    (cut3_10_z_5s r 10 h9)

theorem seed26279 (r : Model) : Yes (asgn r) (seeds 26279) :=
  moveClause r 26279 (sparseMask 0x55013902c206c108d5090f097109d00a4131ef32273373352d380b380d389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq7106 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 5 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h11)
    (cut1_5_9_8s r h7)
    (cut1_10_9_5s r h8)
    (cut1_9_z_10s r 9 h10)
    (cut8_1_z_9p r 1 h14)
    (cut8_5_z_us r 1 8 h13)
    (cut8_10_z_up r 1 5 h15)
    (cut8_9_z_10p r 1)
    (cut5_1_8_9s r h6)
    (cut5_8_z_us r 8 1 h12)
    (cut5_10_8_us r 5 h9)
    (cut5_9_8_10s r h5)
    (cut10_1_z_up r 5 9)
    (cut10_8_z_up r 5 1)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)

theorem seed26280 (r : Model) : Yes (asgn r) (seeds 26280) :=
  moveClause r 26280 (sparseMask 0x22302c3033103d1040704d906f30791088f08a108e30a410a5f0ad1311131133115311731a731a931ab31ad324b32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6581 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq410 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 8 6 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h18)
    (cut1_6_z_8s r 2 h11)
    (cut1_3_z_6s r 2 h15)
    (cut1_2_z_us r 2 3 h22)
    (cut8_1_z_us r 1 2 h23)
    (cut8_6_z_us r 1 8 h19)
    (cut8_3_z_us r 1 6 h20)
    (cut8_2_z_us r 1 3 h21)
    (cut6_1_8_us r 2 h9)
    (cut6_8_z_us r 8 1 h16)
    (cut6_3_8_us r 6 h5)
    (cut6_2_8_us r 3 h8)
    (cut3_1_6_us r 2 h13)
    (cut3_8_6_us r 1 h7)
    (cut3_6_z_8s r 6 h6)
    (cut3_2_6_us r 3 h12)
    (cut2_1_z_us r 3 2 h24)
    (cut2_8_z_us r 3 1 h17)
    (cut2_6_z_8s r 3 h10)
    (cut2_3_z_6s r 3 h14)

theorem seed26281 (r : Model) : Yes (asgn r) (seeds 26281) :=
  moveClause r 26281 (sparseMask 0x55016102c202d4060906c106d00791079e08e308f608fd096e0a41310131ef334533493363336533f1362f3631380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 6 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h14)
    (cut1_6_9_8s r h6)
    (cut1_5_9_6s r h8)
    (cut1_9_z_5s r 9 h15)
    (cut8_1_z_9p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut8_5_z_us r 1 6 h18)
    (cut8_9_z_up r 1 5 h24)
    (cut6_1_8_9s r h5)
    (cut6_8_z_us r 8 1 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h9)
    (cut5_1_6_9s r h7)
    (cut5_8_6_us r 1 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_9_6_us r 5 h12)
    (cut9_1_z_up r 5 9 h20)
    (cut9_8_z_up r 5 1 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut9_5_z_up r 5 6 h21)

theorem seed26282 (r : Model) : Yes (asgn r) (seeds 26282) :=
  moveClause r 26282 (sparseMask 0x1fd02c0060906c106f3079108e3097109d00a41310b32233345334d3363336533f53645364738273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h14)
    (cut1_6_10_8s r h6)
    (cut1_5_10_6s r h8)
    (cut1_10_z_5s r 10 h15)
    (cut8_1_z_10p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut8_5_z_us r 1 6 h18)
    (cut8_10_z_up r 1 5 h20)
    (cut6_1_8_10s r h5)
    (cut6_8_z_us r 8 1 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h9)
    (cut5_1_6_10s r h7)
    (cut5_8_6_us r 1 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)

theorem seed26283 (r : Model) : Yes (asgn r) (seeds 26283) :=
  moveClause r 26283 (sparseMask 0x5f016102c0060906c1079108e3097109d00a41310b32233345334d3363336533f53645364738273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 6 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h14)
    (cut1_6_10_8s r h6)
    (cut1_5_10_6s r h8)
    (cut1_10_z_5s r 10 h15)
    (cut8_1_z_10p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut8_5_z_us r 1 6 h18)
    (cut8_10_z_up r 1 5 h20)
    (cut6_1_8_10s r h5)
    (cut6_8_z_us r 8 1 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h9)
    (cut5_1_6_10s r h7)
    (cut5_8_6_us r 1 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)

theorem seed26284 (r : Model) : Yes (asgn r) (seeds 26284) :=
  moveClause r 26284 (sparseMask 0x1fd02c006f3079107b5084b08e308ef097909c609cd09d00a413189321f322333eb33ed364938273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7248 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h10)
    (cut1_6_10_8s r h6)
    (cut1_7_10_6s r h7)
    (cut1_10_z_7s r 10 h12)
    (cut8_1_z_10p r 1 h18)
    (cut8_6_z_us r 1 8 h17)
    (cut8_7_z_us r 1 6 h16)
    (cut8_10_z_up r 1 7 h20)
    (cut6_1_8_10s r h5)
    (cut6_8_z_us r 8 1 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_10_8_7p r h19)
    (cut7_1_z_10s r 6 h11)
    (cut7_8_z_us r 6 1 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed26285 (r : Model) : Yes (asgn r) (seeds 26285) :=
  moveClause r 26285 (sparseMask 0x2c302d4041904d804ea06f30791079e088f08e308f60901096e0a410ac3314131a731ab31c731cb324d329333f1385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_6_z_8s r 3 h13)
    (cut1_9_z_6s r 3 h14)
    (cut1_3_z_9s r 3 h11)
    (cut8_1_z_us r 1 3 h18)
    (cut8_6_z_us r 1 8 h17)
    (cut8_9_z_up r 1 6 h24)
    (cut8_3_z_9p r 1 h20)
    (cut6_1_8_us r 3 h12)
    (cut6_8_z_us r 8 1 h15)
    (cut6_9_8_us r 6 h7)
    (cut6_3_8_9s r h5)
    (cut9_1_z_up r 6 3 h19)
    (cut9_8_z_up r 6 1 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_3_z_up r 6 9 h21)
    (cut3_1_9_us r 3 h10)
    (cut3_8_9_us r 1 h8)
    (cut3_6_9_8s r h6)
    (cut3_9_z_6s r 9 h9)

theorem seed26286 (r : Model) : Yes (asgn r) (seeds 26286) :=
  moveClause r 26286 (sparseMask 0x1eb02c302d406f307800791079e07c1083c084a085608e308ee08f609010969096e0a41317531e731eb33f13609371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7216 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h11)
    (cut1_6_7_8s r h6)
    (cut1_9_7_6s r h7)
    (cut1_7_z_9s r 7 h10)
    (cut8_1_z_us r 1 7 h15)
    (cut8_6_z_us r 1 8 h14)
    (cut8_9_z_up r 1 6 h24)
    (cut8_7_z_9p r 1 h20)
    (cut6_1_8_7s r h5)
    (cut6_8_z_us r 8 1 h13)
    (cut6_9_8_us r 6 h8)
    (cut6_7_8_9p r h19)
    (cut9_1_z_up r 6 7 h16)
    (cut9_8_z_up r 6 1 h23)
    (cut9_6_z_up r 6 8 h18)
    (cut9_7_z_up r 6 9 h21)
    (cut7_1_9_us r 7 h9)
    (cut7_8_9_up r 1 h22)
    (cut7_6_9_8p r h17)
    (cut7_9_z_us r 9 6 h12)

theorem seed26287 (r : Model) : Yes (asgn r) (seeds 26287) :=
  moveClause r 26287 (sparseMask 0x1fd02c006f30791079e08e308f60901096e098109c20a4131f7322333f1364d38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7250 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  fiveTest r.q 1 8 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h9)
    (cut1_6_10_8s r h6)
    (cut1_9_10_6s r h7)
    (cut1_10_z_9s r 10 h10)
    (cut8_1_z_10p r 1 h13)
    (cut8_6_z_us r 1 8 h12)
    (cut8_9_z_up r 1 6 h16)
    (cut8_10_z_9p r 1)
    (cut6_1_8_10s r h5)
    (cut6_8_z_us r 8 1 h11)
    (cut6_9_8_us r 6 h8)
    (cut6_10_8_9p r h17)
    (cut9_1_z_10p r 6)
    (cut9_8_z_up r 6 1 h15)
    (cut9_6_z_up r 6 8 h14)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)

theorem seed26288 (r : Model) : Yes (asgn r) (seeds 26288) :=
  moveClause r 26288 (sparseMask 0x2c3041f04d606f30791088f08e3097509d00a410ac3314b31a731ab31fb31ff324f32ab33f5386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_6_z_8s r 3 h13)
    (cut1_10_z_6s r 3 h14)
    (cut1_3_z_10s r 3 h11)
    (cut8_1_z_us r 1 3 h18)
    (cut8_6_z_us r 1 8 h17)
    (cut8_10_z_up r 1 6 h20)
    (cut8_3_z_10p r 1 h19)
    (cut6_1_8_us r 3 h12)
    (cut6_8_z_us r 8 1 h15)
    (cut6_10_8_us r 6 h7)
    (cut6_3_8_10s r h5)
    (cut10_1_z_up r 6 3)
    (cut10_8_z_up r 6 1)
    (cut10_6_z_up r 6 8)
    (cut10_3_z_up r 6 10)
    (cut3_1_10_us r 3 h10)
    (cut3_8_10_us r 1 h8)
    (cut3_6_10_8s r h6)
    (cut3_10_z_6s r 10 h9)

theorem seed26289 (r : Model) : Yes (asgn r) (seeds 26289) :=
  moveClause r 26289 (sparseMask 0x1eb02c306f3077e079107c7083a084808e308ec097509cd09d00a413175321b321f33f5360b371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h11)
    (cut1_6_7_8s r h6)
    (cut1_10_7_6s r h7)
    (cut1_7_z_10s r 7 h10)
    (cut8_1_z_us r 1 7 h15)
    (cut8_6_z_us r 1 8 h14)
    (cut8_10_z_up r 1 6 h20)
    (cut8_7_z_10p r 1 h18)
    (cut6_1_8_7s r h5)
    (cut6_8_z_us r 8 1 h13)
    (cut6_10_8_us r 6 h8)
    (cut6_7_8_10p r h17)
    (cut10_1_z_up r 6 7)
    (cut10_8_z_up r 6 1)
    (cut10_6_z_up r 6 8)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h9)
    (cut7_8_10_up r 1 h19)
    (cut7_6_10_8p r h16)
    (cut7_10_z_us r 10 6 h12)

theorem seed26290 (r : Model) : Yes (asgn r) (seeds 26290) :=
  moveClause r 26290 (sparseMask 0x47005f018301ab02ac02c0084b08ef099109cc09d00a410ccb3171317331793187322334cf34d1382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7060 r) rfl
  let h7 := neg h (eq7059 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 7 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h8)
    (cut1_7_10_8s r h5)
    (cut1_0_10_7s r h6)
    (cut1_10_z_us r 10 0 h13)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_0_z_us r 1 7 h16)
    (cut8_10_z_up r 1 0 h20)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_0_8_us r 7 h10)
    (cut7_10_8_up r 0 h19)
    (cut0_1_7_10s r h7)
    (cut0_8_7_us r 1 h11)
    (cut0_7_z_8s r 7 h12)
    (cut0_10_7_us r 0 h9)
    (cut10_1_z_up r 0 10)
    (cut10_8_z_up r 0 1)
    (cut10_7_z_up r 0 8)
    (cut10_0_z_up r 0 7)

theorem seed26291 (r : Model) : Yes (asgn r) (seeds 26291) :=
  moveClause r 26291 (sparseMask 0x55018302ae02c202d4040d04d904ea084b085608ef08f609210968096e0a410b1131ef3261326332773279372b372d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAlt r.q 1 8 7 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h12)
    (cut1_7_9_8s r h5)
    (cut1_3_9_7s r h7)
    (cut1_9_z_us r 9 3 h13)
    (cut8_1_z_9p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_3_z_us r 1 7 h16)
    (cut8_9_z_up r 1 3 h24)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_3_8_us r 7 h8)
    (cut7_9_8_up r 3 h23)
    (cut3_1_7_9s r h6)
    (cut3_8_7_us r 1 h11)
    (cut3_7_z_8s r 7 h9)
    (cut3_9_7_us r 3 h10)
    (cut9_1_z_up r 3 9 h19)
    (cut9_8_z_up r 3 1 h22)
    (cut9_7_z_up r 3 8 h21)
    (cut9_3_z_up r 3 7 h20)

theorem seed26292 (r : Model) : Yes (asgn r) (seeds 26292) :=
  moveClause r 26292 (sparseMask 0x5f018302ac02c0040d04d9084b08ef099109cc09d00a410b153223326132653277327937433745382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 7 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut1_3_10_7s r h7)
    (cut1_10_z_us r 10 3 h13)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_3_z_us r 1 7 h16)
    (cut8_10_z_up r 1 3 h20)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_3_8_us r 7 h8)
    (cut7_10_8_up r 3 h19)
    (cut3_1_7_10s r h6)
    (cut3_8_7_us r 1 h11)
    (cut3_7_z_8s r 7 h9)
    (cut3_10_7_us r 3 h10)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)

theorem seed26293 (r : Model) : Yes (asgn r) (seeds 26293) :=
  moveClause r 26293 (sparseMask 0x55018302ae02c202d4051505db05ec084b085608ef08f609210968096e0a410b7131ef32cd32cf32db32dd372f37313813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAlt r.q 1 8 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h12)
    (cut1_7_9_8s r h5)
    (cut1_4_9_7s r h7)
    (cut1_9_z_us r 9 4 h13)
    (cut8_1_z_9p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_4_z_us r 1 7 h16)
    (cut8_9_z_up r 1 4 h24)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut4_1_7_9s r h6)
    (cut4_8_7_us r 1 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_9_7_us r 4 h10)
    (cut9_1_z_up r 4 9 h19)
    (cut9_8_z_up r 4 1 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut9_4_z_up r 4 7 h20)

theorem seed26294 (r : Model) : Yes (asgn r) (seeds 26294) :=
  moveClause r 26294 (sparseMask 0x5f018302ac02c0051505db084b08ef099109cc09d00a410b75322332cd32d132db32dd37473749382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 7 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut1_4_10_7s r h7)
    (cut1_10_z_us r 10 4 h13)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_4_z_us r 1 7 h16)
    (cut8_10_z_up r 1 4 h20)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_10_8_up r 4 h19)
    (cut4_1_7_10s r h6)
    (cut4_8_7_us r 1 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_1_z_up r 4 10)
    (cut10_8_z_up r 4 1)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)

theorem seed26295 (r : Model) : Yes (asgn r) (seeds 26295) :=
  moveClause r 26295 (sparseMask 0x55018302ae02c202d4060f06c106d0084b085608ef08f608fd0968096e0a41310131ef3357335b3369336b373337353813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7366 r) rfl
  let h7 := neg h (eq7365 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAlt r.q 1 8 7 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h12)
    (cut1_7_9_8s r h5)
    (cut1_5_9_7s r h7)
    (cut1_9_z_5s r 9 h13)
    (cut8_1_z_9p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_5_z_us r 1 7 h16)
    (cut8_9_z_up r 1 5 h24)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_9_8_up r 5 h23)
    (cut5_1_7_9s r h6)
    (cut5_8_7_us r 1 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_9_7_us r 5 h10)
    (cut9_1_z_up r 5 9 h19)
    (cut9_8_z_up r 5 1 h22)
    (cut9_7_z_up r 5 8 h21)
    (cut9_5_z_up r 5 7 h20)

theorem seed26296 (r : Model) : Yes (asgn r) (seeds 26296) :=
  moveClause r 26296 (sparseMask 0x1fd02ac02c0060f06c107bb084b08ef097109cc09d00a41310b32233357335f3369336b374b374d382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut1_5_10_7s r h7)
    (cut1_10_z_5s r 10 h13)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut8_5_z_us r 1 7 h16)
    (cut8_10_z_up r 1 5 h20)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut5_1_7_10s r h6)
    (cut5_8_7_us r 1 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed26297 (r : Model) : Yes (asgn r) (seeds 26297) :=
  moveClause r 26297 (sparseMask 0x2c302d4041904c404d804ea07bb084b0856088f08ef08f609050968096e0a410ac3317f31af31b331c731cb326332933863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h14)
    (cut1_7_z_8s r 3 h11)
    (cut1_9_z_7s r 3 h12)
    (cut1_3_z_9s r 3 h9)
    (cut8_1_z_us r 1 3 h16)
    (cut8_7_z_us r 1 8 h15)
    (cut8_9_z_up r 1 7 h24)
    (cut8_3_z_9p r 1 h19)
    (cut7_1_8_us r 3 h10)
    (cut7_8_z_us r 8 1 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_3_8_9p r h18)
    (cut9_1_z_up r 7 3 h17)
    (cut9_8_z_up r 7 1 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_3_z_up r 7 9 h20)
    (cut3_1_9_us r 3 h8)
    (cut3_8_9_us r 1 h6)
    (cut3_7_9_8s r h5)
    (cut3_9_z_7s r 9 h7)

theorem seed26298 (r : Model) : Yes (asgn r) (seeds 26298) :=
  moveClause r 26298 (sparseMask 0x2c302d4052105c605da05ec07bb084b0856088f08ef08f609050968096e0a410b25317f31af31b331cf31d332cf32ef387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h14)
    (cut1_7_z_8s r 4 h11)
    (cut1_9_z_7s r 4 h12)
    (cut1_4_z_9s r 4 h9)
    (cut8_1_z_us r 1 4 h16)
    (cut8_7_z_us r 1 8 h15)
    (cut8_9_z_up r 1 7 h24)
    (cut8_4_z_9p r 1 h19)
    (cut7_1_8_us r 4 h10)
    (cut7_8_z_us r 8 1 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_4_8_9p r h18)
    (cut9_1_z_up r 7 4 h17)
    (cut9_8_z_up r 7 1 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_4_z_up r 7 9 h20)
    (cut4_1_9_us r 4 h8)
    (cut4_8_9_us r 1 h6)
    (cut4_7_9_8s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed26299 (r : Model) : Yes (asgn r) (seeds 26299) :=
  moveClause r 26299 (sparseMask 0x1fd02ac02c007bb084b085608ef08f609050968096e09810a4131f732233755382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7382 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq343 r) rfl
  let h12 := pos h (eq353 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h7)
    (cut1_7_10_8s r h5)
    (cut1_9_10_7s r h6)
    (cut1_10_z_9s r 10 h8)
    (cut8_1_z_10p r 1 h12)
    (cut8_7_z_us r 1 8 h10)
    (cut8_9_z_up r 1 7 h16)
    (cut8_10_z_9p r 1)
    (cut7_1_8_10p r h11)
    (cut7_8_z_us r 8 1 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_1_z_10p r 7)
    (cut9_8_z_up r 7 1 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed26300 (r : Model) : Yes (asgn r) (seeds 26300) :=
  moveClause r 26300 (sparseMask 0x55018302ae02c2084b08ef090f097909cc09d00a4131ef3227373d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq344 r) rfl
  let h12 := pos h (eq354 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 7 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_7_9_8s r h5)
    (cut1_10_9_7s r h6)
    (cut1_9_z_10s r 9 h7)
    (cut8_1_z_9p r 1 h12)
    (cut8_7_z_us r 1 8 h10)
    (cut8_10_z_up r 1 7 h14)
    (cut8_9_z_10p r 1)
    (cut7_1_8_9p r h11)
    (cut7_8_z_us r 8 1 h9)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_1_z_up r 7 9)
    (cut10_8_z_up r 7 1)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed26301 (r : Model) : Yes (asgn r) (seeds 26301) :=
  moveClause r 26301 (sparseMask 0x26702c302d4041904d804ea054705db05ec088f08c508f60909096e0a410adf0b2531bb31c731cb327b32833285329332df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_z_us r 4 1 h14)
    (cut1_9_z_8s r 4 h12)
    (cut1_3_z_9s r 4 h11)
    (cut1_4_z_us r 4 3 h16)
    (cut8_1_z_us r 1 4 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut8_3_z_9p r 1 h20)
    (cut8_4_z_us r 1 3 h15)
    (cut9_1_z_up r 8 4 h19)
    (cut9_8_z_up r 8 1 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut9_4_z_up r 8 3 h22)
    (cut3_1_9_us r 4 h10)
    (cut3_8_9_us r 1 h6)
    (cut3_9_z_8s r 9 h9)
    (cut3_4_9_us r 3 h8)
    (cut4_1_z_us r 3 4 h18)
    (cut4_8_z_us r 3 1 h13)
    (cut4_9_z_8s r 3 h5)
    (cut4_3_z_9s r 3 h7)

theorem seed26302 (r : Model) : Yes (asgn r) (seeds 26302) :=
  moveClause r 26302 (sparseMask 0x24502c302d4043f04d904ea052105da05ec088f08b308f60909096e0a410ac30b4131bb31cf31d3327b3283328532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h14)
    (cut1_9_z_8s r 3 h12)
    (cut1_4_z_9s r 3 h11)
    (cut1_3_z_us r 3 4 h16)
    (cut8_1_z_us r 1 3 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut8_4_z_9p r 1 h21)
    (cut8_3_z_us r 1 4 h15)
    (cut9_1_z_up r 8 3 h19)
    (cut9_8_z_up r 8 1 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut9_3_z_up r 8 4 h20)
    (cut4_1_9_us r 3 h10)
    (cut4_8_9_us r 1 h5)
    (cut4_9_z_8s r 9 h6)
    (cut4_3_9_us r 4 h7)
    (cut3_1_z_us r 4 3 h18)
    (cut3_8_z_us r 4 1 h13)
    (cut3_9_z_8s r 4 h9)
    (cut3_4_z_9s r 4 h8)

theorem seed26303 (r : Model) : Yes (asgn r) (seeds 26303) :=
  moveClause r 26303 (sparseMask 0x2c302d4040104d904ea061b06c006d0088f08f60909096e0a410ac330cf30d331bb31d731db323732873289336f338335b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_9_z_8s r 3 h13)
    (cut1_5_z_9s r 3 h12)
    (cut1_3_z_5s r 3 h15)
    (cut8_1_z_us r 1 3 h18)
    (cut8_9_z_up r 1 8 h24)
    (cut8_5_z_9p r 1 h21)
    (cut8_3_z_us r 1 5 h17)
    (cut9_1_z_up r 8 3 h19)
    (cut9_8_z_up r 8 1 h23)
    (cut9_5_z_up r 8 9 h22)
    (cut9_3_z_up r 8 5 h20)
    (cut5_1_9_us r 3 h11)
    (cut5_8_9_us r 1 h6)
    (cut5_9_z_8s r 9 h7)
    (cut5_3_9_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_8_5_us r 1 h10)
    (cut3_9_5_8s r h5)
    (cut3_5_z_9s r 5 h9)

theorem seed26304 (r : Model) : Yes (asgn r) (seeds 26304) :=
  moveClause r 26304 (sparseMask 0x1fd02c006f90790079e08f60909096e097509d00a41314b322333f133ff3403382d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7490 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h11)
    (cut1_9_10_8s r h7)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h12)
    (cut8_1_z_10p r 1 h13)
    (cut8_9_z_up r 1 8 h17)
    (cut8_6_z_9p r 1 h14)
    (cut8_10_z_up r 1 6 h18)
    (cut9_1_z_10p r 8)
    (cut9_8_z_up r 8 1 h16)
    (cut9_6_z_up r 8 9 h15)
    (cut9_10_z_up r 8 6)
    (cut6_1_9_10s r h5)
    (cut6_8_9_us r 1 h9)
    (cut6_9_z_8s r 9 h10)
    (cut6_10_9_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_9_z_up r 6 8)
    (cut10_6_z_up r 6 9)

theorem seed26305 (r : Model) : Yes (asgn r) (seeds 26305) :=
  moveClause r 26305 (sparseMask 0x2c302d4051505db05ec07c1084a0856088f08ee08f609090968096e0a410b253159315d31bb31e731eb32cd32eb32ed37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h14)
    (cut1_9_z_8s r 4 h11)
    (cut1_7_z_9s r 4 h10)
    (cut1_4_z_7s r 4 h13)
    (cut8_1_z_us r 1 4 h16)
    (cut8_9_z_up r 1 8 h24)
    (cut8_7_z_9p r 1 h19)
    (cut8_4_z_us r 1 7 h15)
    (cut9_1_z_up r 8 4 h17)
    (cut9_8_z_up r 8 1 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut9_4_z_up r 8 7 h18)
    (cut7_1_9_us r 4 h9)
    (cut7_8_9_up r 1 h21)
    (cut7_9_z_8p r 9 h23)
    (cut7_4_9_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_8_7_us r 1 h8)
    (cut4_9_7_8s r h5)
    (cut4_7_z_9s r 7 h7)

theorem seed26306 (r : Model) : Yes (asgn r) (seeds 26306) :=
  moveClause r 26306 (sparseMask 0x1fd02aa02c007c1084a085608ee08f609090968096e097909ca09d00a4131893223382d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7490 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := pos h (eq342 r) rfl
  let h10 := pos h (eq353 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h7)
    (cut1_9_10_8s r h6)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h8)
    (cut8_1_z_10p r 1 h10)
    (cut8_9_z_up r 1 8 h16)
    (cut8_7_z_9p r 1 h11)
    (cut8_10_z_up r 1 7 h18)
    (cut9_1_z_10p r 8)
    (cut9_8_z_up r 8 1 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_1_9_10p r h9)
    (cut7_8_9_up r 1 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed26307 (r : Model) : Yes (asgn r) (seeds 26307) :=
  moveClause r 26307 (sparseMask 0x2c302d4041f04d6088f08f60909096e09810a410ac331bb31f731fb31ff329532ab3875) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h12)
    (cut1_9_z_8s r 3 h11)
    (cut1_10_z_9s r 3 h10)
    (cut1_3_z_10s r 3 h9)
    (cut8_1_z_us r 1 3 h13)
    (cut8_9_z_up r 1 8 h17)
    (cut8_10_z_9p r 1)
    (cut8_3_z_10p r 1 h15)
    (cut9_1_z_up r 8 3 h14)
    (cut9_8_z_up r 8 1 h16)
    (cut9_10_z_up r 8 9)
    (cut9_3_z_10p r 8)
    (cut10_1_z_up r 9 3)
    (cut10_8_z_up r 9 1)
    (cut10_9_z_up r 9 8)
    (cut10_3_z_up r 9 10)
    (cut3_1_10_us r 3 h8)
    (cut3_8_10_us r 1 h6)
    (cut3_9_10_8s r h5)
    (cut3_10_z_9s r 10 h7)

theorem seed26308 (r : Model) : Yes (asgn r) (seeds 26308) :=
  moveClause r 26308 (sparseMask 0x2c302d4052705d8088f08f60909096e09810a410b2531bb31f73203320732f132ff388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h12)
    (cut1_9_z_8s r 4 h11)
    (cut1_10_z_9s r 4 h10)
    (cut1_4_z_10s r 4 h9)
    (cut8_1_z_us r 1 4 h13)
    (cut8_9_z_up r 1 8 h17)
    (cut8_10_z_9p r 1)
    (cut8_4_z_10p r 1 h15)
    (cut9_1_z_up r 8 4 h14)
    (cut9_8_z_up r 8 1 h16)
    (cut9_10_z_up r 8 9)
    (cut9_4_z_10p r 8)
    (cut10_1_z_up r 9 4)
    (cut10_8_z_up r 9 1)
    (cut10_9_z_up r 9 8)
    (cut10_4_z_up r 9 10)
    (cut4_1_10_us r 4 h8)
    (cut4_8_10_us r 1 h6)
    (cut4_9_10_8s r h5)
    (cut4_10_z_9s r 10 h7)

theorem seed26309 (r : Model) : Yes (asgn r) (seeds 26309) :=
  moveClause r 26309 (sparseMask 0x26702c3031103ce054705db088f08c5097d09d00a410a7d0b2531c331c53205320932253297329932e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_z_us r 4 1 h14)
    (cut1_10_z_8s r 4 h12)
    (cut1_2_z_10s r 4 h7)
    (cut1_4_z_us r 4 2 h16)
    (cut8_1_z_us r 1 4 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut8_2_z_10p r 1 h19)
    (cut8_4_z_us r 1 2 h15)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut2_1_10_us r 4 h6)
    (cut2_8_10_us r 1 h8)
    (cut2_10_z_8s r 10 h11)
    (cut2_4_10_us r 2 h10)
    (cut4_1_z_us r 2 4 h18)
    (cut4_8_z_us r 2 1 h13)
    (cut4_10_z_8s r 2 h5)
    (cut4_2_z_10s r 2 h9)

theorem seed26310 (r : Model) : Yes (asgn r) (seeds 26310) :=
  moveClause r 26310 (sparseMask 0x1df028102c3041f04d6063d06c108d5097d09d00a410aed30f7327d329f32a132ab3373351935333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq7096 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq322 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_5_us r 1 h13)
    (cut1_10_5_8s r h7)
    (cut1_3_5_10s r h6)
    (cut1_5_z_us r 5 3 h16)
    (cut8_1_z_us r 1 5 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut8_3_z_10p r 1 h19)
    (cut8_5_z_us r 1 3 h15)
    (cut10_1_z_up r 8 5)
    (cut10_8_z_up r 8 1)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut3_1_10_5s r h5)
    (cut3_8_10_us r 1 h9)
    (cut3_10_z_8s r 10 h12)
    (cut3_5_10_us r 3 h11)
    (cut5_1_z_us r 3 5 h18)
    (cut5_8_z_us r 3 1 h14)
    (cut5_10_z_8s r 3 h8)
    (cut5_3_z_10s r 3 h10)

theorem seed26311 (r : Model) : Yes (asgn r) (seeds 26311) :=
  moveClause r 26311 (sparseMask 0x22302c3033103d1052705d8088f08a1097d09d00a410a5f0b3331c331c5320332053207320932e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq410 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq275 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h14)
    (cut1_10_z_8s r 2 h12)
    (cut1_4_z_10s r 2 h10)
    (cut1_2_z_us r 2 4 h16)
    (cut8_1_z_us r 1 2 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut8_4_z_10p r 1 h19)
    (cut8_2_z_us r 1 4 h15)
    (cut10_1_z_up r 8 2)
    (cut10_8_z_up r 8 1)
    (cut10_4_z_up r 8 10)
    (cut10_2_z_up r 8 4)
    (cut4_1_10_us r 2 h8)
    (cut4_8_10_us r 1 h5)
    (cut4_10_z_8s r 10 h6)
    (cut4_2_10_us r 4 h7)
    (cut2_1_z_us r 4 2 h18)
    (cut2_8_z_us r 4 1 h13)
    (cut2_10_z_8s r 4 h11)
    (cut2_4_z_10s r 4 h9)

theorem seed26312 (r : Model) : Yes (asgn r) (seeds 26312) :=
  moveClause r 26312 (sparseMask 0x24502c3043f04d9052705d8088f08b3097d09d00a410ac30b4131c332033207327d329b329d32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h14)
    (cut1_10_z_8s r 3 h12)
    (cut1_4_z_10s r 3 h11)
    (cut1_3_z_us r 3 4 h16)
    (cut8_1_z_us r 1 3 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut8_4_z_10p r 1 h19)
    (cut8_3_z_us r 1 4 h15)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)
    (cut10_4_z_up r 8 10)
    (cut10_3_z_up r 8 4)
    (cut4_1_10_us r 3 h10)
    (cut4_8_10_us r 1 h5)
    (cut4_10_z_8s r 10 h6)
    (cut4_3_10_us r 4 h7)
    (cut3_1_z_us r 4 3 h18)
    (cut3_8_z_us r 4 1 h13)
    (cut3_10_z_8s r 4 h9)
    (cut3_4_z_10s r 4 h8)

theorem seed26313 (r : Model) : Yes (asgn r) (seeds 26313) :=
  moveClause r 26313 (sparseMask 0x1eb02af02c3052705d807df084b08ef097d09cc09d00a410b63317532e132fb32fd32ff372537473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7358 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_7_us r 1 h12)
    (cut1_10_7_8s r h7)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h15)
    (cut8_1_z_us r 1 7 h16)
    (cut8_10_z_up r 1 8 h20)
    (cut8_4_z_10p r 1 h18)
    (cut8_7_z_us r 1 4 h14)
    (cut10_1_z_up r 8 7)
    (cut10_8_z_up r 8 1)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut4_1_10_7s r h5)
    (cut4_8_10_us r 1 h8)
    (cut4_10_z_8s r 10 h11)
    (cut4_7_10_us r 4 h10)
    (cut7_1_z_us r 4 7 h17)
    (cut7_8_z_us r 4 1 h13)
    (cut7_10_z_8p r 4 h19)
    (cut7_4_z_10s r 4 h9)

theorem seed26314 (r : Model) : Yes (asgn r) (seeds 26314) :=
  moveClause r 26314 (sparseMask 0x1f702c202d4052705d808f60921096e097d09d00a410b7131ef32e132ff3301381538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7478 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h11)
    (cut1_10_9_8s r h7)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h12)
    (cut8_1_z_9p r 1 h13)
    (cut8_10_z_up r 1 8 h18)
    (cut8_4_z_10p r 1 h15)
    (cut8_9_z_up r 1 4 h17)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut4_1_10_9s r h5)
    (cut4_8_10_us r 1 h9)
    (cut4_10_z_8s r 10 h10)
    (cut4_9_10_us r 4 h8)
    (cut9_1_z_up r 4 9 h14)
    (cut9_8_z_up r 4 1 h16)
    (cut9_10_z_up r 4 8)
    (cut9_4_z_10p r 4)

theorem seed26315 (r : Model) : Yes (asgn r) (seeds 26315) :=
  moveClause r 26315 (sparseMask 0x2c3040104d9062106be088f097d09d00a410ac330cf30d331c3320b320f3237329f32a13373339735b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_10_z_8s r 3 h13)
    (cut1_5_z_10s r 3 h12)
    (cut1_3_z_5s r 3 h15)
    (cut8_1_z_us r 1 3 h18)
    (cut8_10_z_up r 1 8 h20)
    (cut8_5_z_10p r 1 h19)
    (cut8_3_z_us r 1 5 h17)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)
    (cut10_5_z_up r 8 10)
    (cut10_3_z_up r 8 5)
    (cut5_1_10_us r 3 h11)
    (cut5_8_10_us r 1 h6)
    (cut5_10_z_8s r 10 h7)
    (cut5_3_10_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_8_5_us r 1 h10)
    (cut3_10_5_8s r h5)
    (cut3_5_z_10s r 5 h9)

theorem seed26316 (r : Model) : Yes (asgn r) (seeds 26316) :=
  moveClause r 26316 (sparseMask 0x2c3040704d906ff078e088f097d09d00a410ac33111311531c332133217324b32a332a533f5340d36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_10_z_8s r 3 h13)
    (cut1_6_z_10s r 3 h12)
    (cut1_3_z_6s r 3 h15)
    (cut8_1_z_us r 1 3 h18)
    (cut8_10_z_up r 1 8 h20)
    (cut8_6_z_10p r 1 h19)
    (cut8_3_z_us r 1 6 h17)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)
    (cut10_6_z_up r 8 10)
    (cut10_3_z_up r 8 6)
    (cut6_1_10_us r 3 h11)
    (cut6_8_10_us r 1 h6)
    (cut6_10_z_8s r 10 h7)
    (cut6_3_10_us r 6 h8)
    (cut3_1_6_us r 3 h14)
    (cut3_8_6_us r 1 h10)
    (cut3_10_6_8s r h5)
    (cut3_6_z_10s r 6 h9)

theorem seed26317 (r : Model) : Yes (asgn r) (seeds 26317) :=
  moveClause r 26317 (sparseMask 0x2c3040d04d907c70848088f08ec097d09cc09d00a410ac33151315531c3321b321f326132a732a937a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h14)
    (cut1_10_z_8s r 3 h11)
    (cut1_7_z_10s r 3 h10)
    (cut1_3_z_7s r 3 h13)
    (cut8_1_z_us r 1 3 h16)
    (cut8_10_z_up r 1 8 h20)
    (cut8_7_z_10p r 1 h17)
    (cut8_3_z_us r 1 7 h15)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)
    (cut10_7_z_up r 8 10)
    (cut10_3_z_up r 8 7)
    (cut7_1_10_us r 3 h9)
    (cut7_8_10_up r 1 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_3_10_us r 7 h6)
    (cut3_1_7_us r 3 h12)
    (cut3_8_7_us r 1 h8)
    (cut3_10_7_8s r h5)
    (cut3_7_z_10s r 7 h7)

theorem seed26318 (r : Model) : Yes (asgn r) (seeds 26318) :=
  moveClause r 26318 (sparseMask 0x2c3051505db07c70848088f08ec097d09cc09d00a410b253159315d31c3321b321f32cd32fb32fd37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h14)
    (cut1_10_z_8s r 4 h11)
    (cut1_7_z_10s r 4 h10)
    (cut1_4_z_7s r 4 h13)
    (cut8_1_z_us r 1 4 h16)
    (cut8_10_z_up r 1 8 h20)
    (cut8_7_z_10p r 1 h17)
    (cut8_4_z_us r 1 7 h15)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)
    (cut10_7_z_up r 8 10)
    (cut10_4_z_up r 8 7)
    (cut7_1_10_us r 4 h9)
    (cut7_8_10_up r 1 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_4_10_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_8_7_us r 1 h8)
    (cut4_10_7_8s r h5)
    (cut4_7_z_10s r 7 h7)

theorem seed26319 (r : Model) : Yes (asgn r) (seeds 26319) :=
  moveClause r 26319 (sparseMask 0x1df02c3060f06c107c7084808ec097d09cc09d00a4130f731613165321f3357339133933519353d37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq7096 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_5_us r 1 h14)
    (cut1_10_5_8s r h7)
    (cut1_7_5_10s r h6)
    (cut1_5_z_7s r 5 h13)
    (cut8_1_z_us r 1 5 h16)
    (cut8_10_z_up r 1 8 h20)
    (cut8_7_z_10p r 1 h17)
    (cut8_5_z_us r 1 7 h15)
    (cut10_1_z_up r 8 5)
    (cut10_8_z_up r 8 1)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut7_1_10_us r 5 h11)
    (cut7_8_10_up r 1 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_5_10_us r 7 h8)
    (cut5_1_7_us r 5 h12)
    (cut5_8_7_us r 1 h10)
    (cut5_10_7_8s r h5)
    (cut5_7_z_10s r 7 h9)

theorem seed26320 (r : Model) : Yes (asgn r) (seeds 26320) :=
  moveClause r 26320 (sparseMask 0x2c3030b03d0088f090f097d09d00a410a5f31c331f132273229327f32813841) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 2 1 h12)
    (cut1_10_z_8s r 2 h11)
    (cut1_9_z_10s r 2 h9)
    (cut1_2_z_9s r 2 h7)
    (cut8_1_z_us r 1 2 h13)
    (cut8_10_z_up r 1 8 h15)
    (cut8_9_z_10p r 1)
    (cut8_2_z_9p r 1 h14)
    (cut10_1_z_up r 8 2)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut10_2_z_up r 8 9)
    (cut9_1_10_up r 2)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut9_2_10_up r 9)
    (cut2_1_9_us r 2 h6)
    (cut2_8_9_us r 1 h10)
    (cut2_10_9_8s r h5)
    (cut2_9_z_10s r 9 h8)

theorem seed26321 (r : Model) : Yes (asgn r) (seeds 26321) :=
  moveClause r 26321 (sparseMask 0x2c3052105da088f090f097d09d00a410b2531c331cf31d3322732ef33013881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h12)
    (cut1_10_z_8s r 4 h11)
    (cut1_9_z_10s r 4 h8)
    (cut1_4_z_9s r 4 h10)
    (cut8_1_z_us r 1 4 h13)
    (cut8_10_z_up r 1 8 h15)
    (cut8_9_z_10p r 1)
    (cut8_4_z_9p r 1 h14)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut10_4_z_up r 8 9)
    (cut9_1_10_up r 4)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut9_4_10_up r 9)
    (cut4_1_9_us r 4 h9)
    (cut4_8_9_us r 1 h7)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed26322 (r : Model) : Yes (asgn r) (seeds 26322) :=
  moveClause r 26322 (sparseMask 0x1e502c306f90790090f097d09c209d00a41313731df31e333ff34113621364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7228 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq355 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_6_us r 1 h11)
    (cut1_10_6_8s r h6)
    (cut1_9_6_10s r h5)
    (cut1_6_z_9s r 6 h10)
    (cut8_1_z_us r 1 6 h12)
    (cut8_10_z_up r 1 8 h15)
    (cut8_9_z_10p r 1)
    (cut8_6_z_9p r 1 h13)
    (cut10_1_z_up r 8 6)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut9_1_10_up r 6)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut9_6_10_up r 9)
    (cut6_1_9_us r 6 h9)
    (cut6_8_9_us r 1 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)

theorem seed26323 (r : Model) : Yes (asgn r) (seeds 26323) :=
  moveClause r 26323 (sparseMask 0x1eb02c307c1084a08ee090f0966097d09d00a41317531e731eb37253755) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7358 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq355 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 1 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_7_us r 1 h9)
    (cut1_10_7_8s r h6)
    (cut1_9_7_10s r h5)
    (cut1_7_z_9s r 7 h8)
    (cut8_1_z_us r 1 7 h10)
    (cut8_10_z_up r 1 8 h14)
    (cut8_9_z_10p r 1)
    (cut8_7_z_9p r 1 h11)
    (cut10_1_z_up r 8 7)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_1_10_up r 7)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_1_9_us r 7 h7)
    (cut7_8_9_up r 1 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)

theorem seed26324 (r : Model) : Yes (asgn r) (seeds 26324) :=
  moveClause r 26324 (sparseMask 0x1f004101c002af02d403bd03e207df07f308560913092f09690a490a5d0aa130a130a7317b317f31833251325334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 0 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h10)
    (cut1_0_7_9s r h5)
    (cut1_2_7_us r 0 h8)
    (cut1_7_z_us r 7 2 h18)
    (cut9_1_z_up r 1 7 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_2_z_up r 1 0 h23)
    (cut9_7_z_up r 1 2 h24)
    (cut0_1_9_7s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_2_9_us r 0 h13)
    (cut0_7_9_us r 2 h11)
    (cut2_1_z_7s r 0 h7)
    (cut2_9_z_us r 0 1 h15)
    (cut2_0_z_9s r 0 h12)
    (cut2_7_z_us r 0 2 h17)
    (cut7_1_z_us r 2 7 h20)
    (cut7_9_z_us r 2 1 h14)
    (cut7_0_z_9s r 2 h9)
    (cut7_2_z_us r 2 0 h19)

theorem seed26325 (r : Model) : Yes (asgn r) (seeds 26325) :=
  moveClause r 26325 (sparseMask 0x1f004b01aa01c002c302d403d103e2088f08a108f60913092f096e0a490a5d0aa930a130a731b731bb3267326934d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h9)
    (cut1_0_8_9s r h5)
    (cut1_2_8_us r 0 h8)
    (cut1_8_z_us r 8 2 h16)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_2_z_up r 1 0 h22)
    (cut9_8_z_up r 1 2 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h14)
    (cut0_2_9_us r 0 h12)
    (cut0_8_9_us r 2 h10)
    (cut2_1_z_8s r 0 h7)
    (cut2_9_z_us r 0 1 h13)
    (cut2_0_z_9s r 0 h11)
    (cut2_8_z_us r 0 2 h15)
    (cut8_1_z_us r 2 8 h18)
    (cut8_9_z_up r 2 1 h24)
    (cut8_0_z_9p r 2 h19)
    (cut8_2_z_us r 2 0 h17)

theorem seed26326 (r : Model) : Yes (asgn r) (seeds 26326) :=
  moveClause r 26326 (sparseMask 0x1f004101c002af02d404c504ea07df080708560913093d09690a490ac10b0330a330a931513155317b317f318334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h8)
    (cut1_0_7_9s r h5)
    (cut1_3_7_us r 0 h11)
    (cut1_7_z_us r 7 3 h18)
    (cut9_1_z_up r 1 7 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_3_z_up r 1 0 h23)
    (cut9_7_z_up r 1 3 h24)
    (cut0_1_9_7s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_3_9_us r 0 h13)
    (cut0_7_9_us r 3 h9)
    (cut3_1_z_7s r 0 h10)
    (cut3_9_z_us r 0 1 h15)
    (cut3_0_z_9s r 0 h12)
    (cut3_7_z_us r 0 3 h17)
    (cut7_1_z_us r 3 7 h20)
    (cut7_9_z_us r 3 1 h14)
    (cut7_0_z_9s r 3 h7)
    (cut7_3_z_us r 3 0 h19)

theorem seed26327 (r : Model) : Yes (asgn r) (seeds 26327) :=
  moveClause r 26327 (sparseMask 0x1f004b01aa01c002c302d404d904ea088f08b308f60913093d096e0a490ac10b0b30a330a9318f319331b731bb34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h7)
    (cut1_0_8_9s r h5)
    (cut1_3_8_us r 0 h10)
    (cut1_8_z_us r 8 3 h16)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_3_z_up r 1 0 h22)
    (cut9_8_z_up r 1 3 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h14)
    (cut0_3_9_us r 0 h12)
    (cut0_8_9_us r 3 h8)
    (cut3_1_z_8s r 0 h9)
    (cut3_9_z_us r 0 1 h13)
    (cut3_0_z_9s r 0 h11)
    (cut3_8_z_us r 0 3 h15)
    (cut8_1_z_us r 3 8 h18)
    (cut8_9_z_up r 3 1 h24)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h17)

theorem seed26328 (r : Model) : Yes (asgn r) (seeds 26328) :=
  moveClause r 26328 (sparseMask 0x1f002d01c0028102d4059905ec063d068506d00913094b09570a490b230b4d30c730c930d730db30fd3101310534af34b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7044 r) rfl
  let h6 := neg h (eq7043 r) rfl
  let h7 := neg h (eq6574 r) rfl
  let h8 := neg h (eq6572 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 9 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_5_us r 1 h8)
    (cut1_0_5_9s r h5)
    (cut1_4_5_us r 0 h11)
    (cut1_5_z_us r 5 4 h18)
    (cut9_1_z_up r 1 5 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_5_z_up r 1 4 h24)
    (cut0_1_9_5s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_5_9_us r 4 h9)
    (cut4_1_z_5s r 0 h10)
    (cut4_9_z_us r 0 1 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_5_z_us r 0 4 h17)
    (cut5_1_z_us r 4 5 h20)
    (cut5_9_z_us r 4 1 h14)
    (cut5_0_z_9s r 4 h7)
    (cut5_4_z_us r 4 0 h19)

theorem seed26329 (r : Model) : Yes (asgn r) (seeds 26329) :=
  moveClause r 26329 (sparseMask 0x1f003701c0029902d405b105ec0719075b079e0913094b09610a490b230b5930c730c93119311d313d3141314534bf34c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7052 r) rfl
  let h6 := neg h (eq7051 r) rfl
  let h7 := neg h (eq6606 r) rfl
  let h8 := neg h (eq6604 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 9 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_6_us r 1 h8)
    (cut1_0_6_9s r h5)
    (cut1_4_6_us r 0 h11)
    (cut1_6_z_us r 6 4 h18)
    (cut9_1_z_up r 1 6 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_6_z_up r 1 4 h24)
    (cut0_1_9_6s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_6_9_us r 4 h9)
    (cut4_1_z_6s r 0 h10)
    (cut4_9_z_us r 0 1 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_6_z_us r 0 4 h17)
    (cut6_1_z_us r 4 6 h20)
    (cut6_9_z_us r 4 1 h14)
    (cut6_0_z_9s r 4 h7)
    (cut6_4_z_us r 4 0 h19)

theorem seed26330 (r : Model) : Yes (asgn r) (seeds 26330) :=
  moveClause r 26330 (sparseMask 0x1f004101c002af02d405c705ec07df081b08560913094b09690a490b230b6330c730c93159315d317b317f318334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h8)
    (cut1_0_7_9s r h5)
    (cut1_4_7_us r 0 h11)
    (cut1_7_z_us r 7 4 h18)
    (cut9_1_z_up r 1 7 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_7_z_up r 1 4 h24)
    (cut0_1_9_7s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_7_9_us r 4 h9)
    (cut4_1_z_7s r 0 h10)
    (cut4_9_z_us r 0 1 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut7_1_z_us r 4 7 h20)
    (cut7_9_z_us r 4 1 h14)
    (cut7_0_z_9s r 4 h7)
    (cut7_4_z_us r 4 0 h19)

theorem seed26331 (r : Model) : Yes (asgn r) (seeds 26331) :=
  moveClause r 26331 (sparseMask 0x1f004b01aa01c002c302d405db05ec088f08c508f60913094b096e0a490b230b6b30c730c93197319b31b731bb34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h7)
    (cut1_0_8_9s r h5)
    (cut1_4_8_us r 0 h10)
    (cut1_8_z_us r 8 4 h16)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_4_z_up r 1 0 h22)
    (cut9_8_z_up r 1 4 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h14)
    (cut0_4_9_us r 0 h12)
    (cut0_8_9_us r 4 h8)
    (cut4_1_z_8s r 0 h9)
    (cut4_9_z_us r 0 1 h13)
    (cut4_0_z_9s r 0 h11)
    (cut4_8_z_us r 0 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_0_z_9p r 4 h19)
    (cut8_4_z_us r 4 0 h17)

theorem seed26332 (r : Model) : Yes (asgn r) (seeds 26332) :=
  moveClause r 26332 (sparseMask 0x1f004b01aa01c002c302d406c106d0086508d508f609130957096e0a490b8130f730fd3105319f31a331bb336d34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6882 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h8)
    (cut1_0_8_9s r h5)
    (cut1_5_8_us r 0 h10)
    (cut1_8_z_5s r 8 h13)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_5_z_up r 1 0 h22)
    (cut9_8_z_up r 1 5 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h15)
    (cut0_5_9_us r 0 h12)
    (cut0_8_9_5s r h7)
    (cut5_1_z_8s r 0 h9)
    (cut5_9_z_us r 0 1 h14)
    (cut5_0_z_9s r 0 h11)
    (cut5_8_z_us r 0 5 h16)
    (cut8_1_z_us r 5 8 h18)
    (cut8_9_z_up r 5 1 h24)
    (cut8_0_z_9p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed26333 (r : Model) : Yes (asgn r) (seeds 26333) :=
  moveClause r 26333 (sparseMask 0x1f004101c002af02d40781079e07b5083d08560913096109690a490bc7312d313d31453169316d317f318333e134cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 0 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h9)
    (cut1_0_7_9s r h5)
    (cut1_6_7_us r 0 h11)
    (cut1_7_z_6s r 7 h14)
    (cut9_1_z_up r 1 7 h22)
    (cut9_0_z_up r 1 9 h21)
    (cut9_6_z_up r 1 0 h23)
    (cut9_7_z_up r 1 6 h24)
    (cut0_1_9_7s r h6)
    (cut0_9_z_us r 9 1 h17)
    (cut0_6_9_us r 0 h13)
    (cut0_7_9_6s r h7)
    (cut6_1_z_7s r 0 h10)
    (cut6_9_z_us r 0 1 h16)
    (cut6_0_z_9s r 0 h12)
    (cut6_7_z_us r 0 6 h18)
    (cut7_1_z_us r 6 7 h20)
    (cut7_9_z_us r 6 1 h15)
    (cut7_0_z_9s r 6 h8)
    (cut7_6_z_us r 6 0 h19)

theorem seed26334 (r : Model) : Yes (asgn r) (seeds 26334) :=
  moveClause r 26334 (sparseMask 0x1f004b01aa01c002c302d40791079e086908e308f609130961096e0a490bc73137313d314531a731ab31bb33ef34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h8)
    (cut1_0_8_9s r h5)
    (cut1_6_8_us r 0 h10)
    (cut1_8_z_6s r 8 h13)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_6_z_up r 1 0 h22)
    (cut9_8_z_up r 1 6 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h15)
    (cut0_6_9_us r 0 h12)
    (cut0_8_9_6s r h7)
    (cut6_1_z_8s r 0 h9)
    (cut6_9_z_us r 0 1 h14)
    (cut6_0_z_9s r 0 h11)
    (cut6_8_z_us r 0 6 h16)
    (cut8_1_z_us r 6 8 h18)
    (cut8_9_z_up r 6 1 h24)
    (cut8_0_z_9p r 6 h19)
    (cut8_6_z_us r 6 0 h17)

theorem seed26335 (r : Model) : Yes (asgn r) (seeds 26335) :=
  moveClause r 26335 (sparseMask 0x1f005f01c0079e09130961097509c70a490bc7313d3145314b321332173227340f34db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6963 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 9 0 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_0_10_9s r h5)
    (cut1_6_10_us r 0 h10)
    (cut1_10_z_6s r 10 h11)
    (cut9_1_z_10p r 1)
    (cut9_0_z_up r 1 9 h17)
    (cut9_6_z_up r 1 0 h18)
    (cut9_10_z_up r 1 6)
    (cut0_1_9_10s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_6_9_us r 0 h13)
    (cut0_10_9_6s r h7)
    (cut6_1_z_10s r 0 h9)
    (cut6_9_z_us r 0 1 h15)
    (cut6_0_z_9s r 0 h12)
    (cut6_10_z_us r 0 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_9_z_up r 6 1)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)

theorem seed26336 (r : Model) : Yes (asgn r) (seeds 26336) :=
  moveClause r 26336 (sparseMask 0x1f004b01aa01c002c302d4084b0856086d08ef08f609130969096e0a490c0b3175317b318331af31b331bb344f34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6995 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h8)
    (cut1_0_8_9s r h5)
    (cut1_7_8_us r 0 h10)
    (cut1_8_z_7s r 8 h13)
    (cut9_1_z_up r 1 8 h21)
    (cut9_0_z_up r 1 9 h20)
    (cut9_7_z_up r 1 0 h22)
    (cut9_8_z_up r 1 7 h23)
    (cut0_1_9_8s r h6)
    (cut0_9_z_us r 9 1 h15)
    (cut0_7_9_us r 0 h12)
    (cut0_8_9_7s r h7)
    (cut7_1_z_8s r 0 h9)
    (cut7_9_z_us r 0 1 h14)
    (cut7_0_z_9s r 0 h11)
    (cut7_8_z_us r 0 7 h16)
    (cut8_1_z_us r 7 8 h18)
    (cut8_9_z_up r 7 1 h24)
    (cut8_0_z_9p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed26337 (r : Model) : Yes (asgn r) (seeds 26337) :=
  moveClause r 26337 (sparseMask 0x1f005f01c0085609130969097909cd0a490c0b317b31833189321b321f3227345934db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq7000 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 0 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_0_10_9s r h5)
    (cut1_7_10_us r 0 h10)
    (cut1_10_z_7s r 10 h11)
    (cut9_1_z_10p r 1)
    (cut9_0_z_up r 1 9 h17)
    (cut9_7_z_up r 1 0 h18)
    (cut9_10_z_up r 1 7)
    (cut0_1_9_10s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut0_7_9_us r 0 h13)
    (cut0_10_9_7s r h7)
    (cut7_1_z_10s r 0 h9)
    (cut7_9_z_us r 0 1 h15)
    (cut7_0_z_9s r 0 h12)
    (cut7_10_z_us r 0 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_9_z_up r 7 1)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)

theorem seed26338 (r : Model) : Yes (asgn r) (seeds 26338) :=
  moveClause r 26338 (sparseMask 0x5f009b01c003e20913092f0985099109d10a490ccb30a130a730ab30b131f93227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 1 9 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h7)
    (cut1_2_10_9s r h6)
    (cut1_0_10_us r 2 h9)
    (cut1_10_z_us r 10 0 h13)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h18)
    (cut9_0_z_up r 1 2 h17)
    (cut9_10_z_up r 1 0)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h15)
    (cut2_0_9_us r 2 h11)
    (cut2_10_9_us r 0 h8)
    (cut0_1_z_10s r 2 h10)
    (cut0_9_z_us r 2 1 h16)
    (cut0_2_z_9s r 2 h12)
    (cut0_10_z_us r 2 0 h14)
    (cut10_1_z_up r 0 10)
    (cut10_9_z_up r 0 1)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)

theorem seed26339 (r : Model) : Yes (asgn r) (seeds 26339) :=
  moveClause r 26339 (sparseMask 0x5f009b03e204ea092f093d099109a90a490a6d0b1531c931cd31f931fb31ff3227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 1 9 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h7)
    (cut1_2_10_9s r h6)
    (cut1_3_10_us r 2 h9)
    (cut1_10_z_us r 10 3 h14)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_3_z_up r 1 2 h18)
    (cut9_10_z_up r 1 3)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_3_9_us r 2 h12)
    (cut2_10_9_us r 3 h10)
    (cut3_1_z_10s r 2 h8)
    (cut3_9_z_us r 2 1 h15)
    (cut3_2_z_9s r 2 h11)
    (cut3_10_z_us r 2 3 h13)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)

theorem seed26340 (r : Model) : Yes (asgn r) (seeds 26340) :=
  moveClause r 26340 (sparseMask 0x245026702d4030b03e2043f047d04ea0547057f05ec0921092f093d094b0a490a7d0ac30b4131c931cd31d131d5327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 2 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h14)
    (cut1_2_z_9s r 3 h6)
    (cut1_4_z_us r 3 2 h16)
    (cut1_3_z_us r 3 4 h18)
    (cut9_1_z_up r 1 3 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_4_z_up r 1 2 h24)
    (cut9_3_z_up r 1 4 h23)
    (cut2_1_9_us r 3 h5)
    (cut2_9_z_us r 9 1 h13)
    (cut2_4_9_us r 2 h8)
    (cut2_3_9_us r 4 h10)
    (cut4_1_z_us r 2 3 h19)
    (cut4_9_z_us r 2 1 h11)
    (cut4_2_z_9s r 2 h7)
    (cut4_3_z_us r 2 4 h17)
    (cut3_1_z_us r 4 3 h20)
    (cut3_9_z_us r 4 1 h12)
    (cut3_2_z_9s r 4 h9)
    (cut3_4_z_us r 4 2 h15)

theorem seed26341 (r : Model) : Yes (asgn r) (seeds 26341) :=
  moveClause r 26341 (sparseMask 0x1df028102d4030b03e2059905ec063d068506d0092f094b09570a490a7d0b4d30d730db310131d131d531d931dd351b351d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7098 r) rfl
  let h6 := neg h (eq7097 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 2 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_5_us r 1 h11)
    (cut1_2_5_9s r h6)
    (cut1_4_5_us r 2 h13)
    (cut1_5_z_us r 5 4 h18)
    (cut9_1_z_up r 1 5 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_4_z_up r 1 2 h23)
    (cut9_5_z_up r 1 4 h24)
    (cut2_1_9_5s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_4_9_us r 2 h10)
    (cut2_5_9_us r 4 h8)
    (cut4_1_z_5s r 2 h12)
    (cut4_9_z_us r 2 1 h15)
    (cut4_2_z_9s r 2 h9)
    (cut4_5_z_us r 2 4 h17)
    (cut5_1_z_us r 4 5 h20)
    (cut5_9_z_us r 4 1 h14)
    (cut5_2_z_9s r 4 h7)
    (cut5_4_z_us r 4 2 h19)

theorem seed26342 (r : Model) : Yes (asgn r) (seeds 26342) :=
  moveClause r 26342 (sparseMask 0x1eb02af02d4030b03e205c705ec07df081b0856092f094b09690a490a7d0b633159315d317f31d131d531e931ed37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 2 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_2_7_9s r h6)
    (cut1_4_7_us r 2 h13)
    (cut1_7_z_us r 7 4 h18)
    (cut9_1_z_up r 1 7 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_4_z_up r 1 2 h23)
    (cut9_7_z_up r 1 4 h24)
    (cut2_1_9_7s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_4_9_us r 2 h10)
    (cut2_7_9_us r 4 h8)
    (cut4_1_z_7s r 2 h12)
    (cut4_9_z_us r 2 1 h15)
    (cut4_2_z_9s r 2 h9)
    (cut4_7_z_us r 2 4 h17)
    (cut7_1_z_us r 4 7 h20)
    (cut7_9_z_us r 4 1 h14)
    (cut7_2_z_9s r 4 h7)
    (cut7_4_z_us r 4 2 h19)

theorem seed26343 (r : Model) : Yes (asgn r) (seeds 26343) :=
  moveClause r 26343 (sparseMask 0x1fd030b03e205ec092f094b099109b50a490a7d0b7531d131d531f9320332073227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 2 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h7)
    (cut1_2_10_9s r h6)
    (cut1_4_10_us r 2 h9)
    (cut1_10_z_us r 10 4 h14)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_4_z_up r 1 2 h18)
    (cut9_10_z_up r 1 4)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_4_9_us r 2 h12)
    (cut2_10_9_us r 4 h10)
    (cut4_1_z_10s r 2 h8)
    (cut4_9_z_us r 2 1 h15)
    (cut4_2_z_9s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)

theorem seed26344 (r : Model) : Yes (asgn r) (seeds 26344) :=
  moveClause r 26344 (sparseMask 0x5f009b03e205ec092f094b099109b50a490a7d0b7531d131d531f9320332073227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 1 9 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h7)
    (cut1_2_10_9s r h6)
    (cut1_4_10_us r 2 h9)
    (cut1_10_z_us r 10 4 h14)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_4_z_up r 1 2 h18)
    (cut9_10_z_up r 1 4)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_4_9_us r 2 h12)
    (cut2_10_9_us r 4 h10)
    (cut4_1_z_10s r 2 h8)
    (cut4_9_z_us r 2 1 h15)
    (cut4_2_z_9s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)

theorem seed26345 (r : Model) : Yes (asgn r) (seeds 26345) :=
  moveClause r 26345 (sparseMask 0x28102d4030b03e20401049704ea063d066d06d00921092f09570a490a8b0ac330cf30d331d931dd3239327f328135733575) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7142 r) rfl
  let h6 := neg h (eq7141 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 2 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_2_z_9s r 3 h8)
    (cut1_5_z_us r 3 2 h18)
    (cut1_3_z_5s r 3 h13)
    (cut9_1_z_up r 1 3 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_5_z_up r 1 2 h24)
    (cut9_3_z_up r 1 5 h23)
    (cut2_1_9_us r 3 h7)
    (cut2_9_z_us r 9 1 h15)
    (cut2_5_9_us r 2 h11)
    (cut2_3_9_5s r h6)
    (cut5_1_z_us r 2 3 h20)
    (cut5_9_z_us r 2 1 h14)
    (cut5_2_z_9s r 2 h10)
    (cut5_3_z_us r 2 5 h19)
    (cut3_1_5_us r 3 h12)
    (cut3_9_5_us r 1 h9)
    (cut3_2_5_9s r h5)
    (cut3_5_z_us r 5 2 h17)

theorem seed26346 (r : Model) : Yes (asgn r) (seeds 26346) :=
  moveClause r 26346 (sparseMask 0x28102d4030b03e20509059905ec063d068506d00921092f09570a490a8b0b2530d730db31d931dd327f328132b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 2 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_2_z_9s r 4 h9)
    (cut1_5_z_us r 4 2 h18)
    (cut1_4_z_5s r 4 h13)
    (cut9_1_z_up r 1 4 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_5_z_up r 1 2 h24)
    (cut9_4_z_up r 1 5 h23)
    (cut2_1_9_us r 4 h8)
    (cut2_9_z_us r 9 1 h15)
    (cut2_5_9_us r 2 h11)
    (cut2_4_9_5s r h6)
    (cut5_1_z_us r 2 4 h20)
    (cut5_9_z_us r 2 1 h14)
    (cut5_2_z_9s r 2 h10)
    (cut5_4_z_us r 2 5 h19)
    (cut4_1_5_us r 4 h12)
    (cut4_9_5_us r 1 h7)
    (cut4_2_5_9s r h5)
    (cut4_5_z_us r 5 2 h17)

theorem seed26347 (r : Model) : Yes (asgn r) (seeds 26347) :=
  moveClause r 26347 (sparseMask 0x1e5029902d4030b03e2069b06d006e7076f079e092f095709610a490a8b30e331213125314131d931dd31e5357b36233625) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7230 r) rfl
  let h6 := neg h (eq7229 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6604 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 2 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_6_us r 1 h11)
    (cut1_2_6_9s r h6)
    (cut1_5_6_us r 2 h13)
    (cut1_6_z_5s r 6 h14)
    (cut9_1_z_up r 1 6 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_5_z_up r 1 2 h23)
    (cut9_6_z_up r 1 5 h24)
    (cut2_1_9_6s r h5)
    (cut2_9_z_us r 9 1 h17)
    (cut2_5_9_us r 2 h10)
    (cut2_6_9_5s r h7)
    (cut5_1_z_6s r 2 h12)
    (cut5_9_z_us r 2 1 h16)
    (cut5_2_z_9s r 2 h9)
    (cut5_6_z_us r 2 5 h18)
    (cut6_1_z_us r 5 6 h20)
    (cut6_9_z_us r 5 1 h15)
    (cut6_2_z_9s r 5 h8)
    (cut6_5_z_us r 5 2 h19)

theorem seed26348 (r : Model) : Yes (asgn r) (seeds 26348) :=
  moveClause r 26348 (sparseMask 0x5f009b03e206d0092f0957097109bf0a490a8b310b31d931dd320b320f32273581389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 9 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_2_10_9s r h6)
    (cut1_5_10_us r 2 h10)
    (cut1_10_z_5s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_5_z_up r 1 2 h18)
    (cut9_10_z_up r 1 5)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_5_9_us r 2 h12)
    (cut2_10_9_5s r h7)
    (cut5_1_z_10s r 2 h9)
    (cut5_9_z_us r 2 1 h15)
    (cut5_2_z_9s r 2 h11)
    (cut5_10_z_us r 2 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)

theorem seed26349 (r : Model) : Yes (asgn r) (seeds 26349) :=
  moveClause r 26349 (sparseMask 0x29902d4030b03e2040704af04ea07190745079e0921092f09610a490a970ac33111311531e131e5324d327f328136733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 2 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_2_z_9s r 3 h8)
    (cut1_6_z_us r 3 2 h18)
    (cut1_3_z_6s r 3 h13)
    (cut9_1_z_up r 1 3 h21)
    (cut9_2_z_up r 1 9 h22)
    (cut9_6_z_up r 1 2 h24)
    (cut9_3_z_up r 1 6 h23)
    (cut2_1_9_us r 3 h7)
    (cut2_9_z_us r 9 1 h15)
    (cut2_6_9_us r 2 h11)
    (cut2_3_9_6s r h6)
    (cut6_1_z_us r 2 3 h20)
    (cut6_9_z_us r 2 1 h14)
    (cut6_2_z_9s r 2 h10)
    (cut6_3_z_us r 2 6 h19)
    (cut3_1_6_us r 3 h12)
    (cut3_9_6_us r 1 h9)
    (cut3_2_6_9s r h5)
    (cut3_6_z_us r 6 2 h17)

theorem seed26350 (r : Model) : Yes (asgn r) (seeds 26350) :=
  moveClause r 26350 (sparseMask 0x5f009b03e2079e092f0961097509c70a490a97314b31e131e53213321732273683389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 9 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_2_10_9s r h6)
    (cut1_6_10_us r 2 h10)
    (cut1_10_z_6s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_6_z_up r 1 2 h18)
    (cut9_10_z_up r 1 6)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_6_9_us r 2 h12)
    (cut2_10_9_6s r h7)
    (cut6_1_z_10s r 2 h9)
    (cut6_9_z_us r 2 1 h15)
    (cut6_2_z_9s r 2 h11)
    (cut6_10_z_us r 2 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_9_z_up r 6 1)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed26351 (r : Model) : Yes (asgn r) (seeds 26351) :=
  moveClause r 26351 (sparseMask 0x5f009b03e20856092f0969097909cd0a490aa1318931e931ed321b321f3227377d389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_2_10_9s r h6)
    (cut1_7_10_us r 2 h10)
    (cut1_10_z_7s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_7_z_up r 1 2 h18)
    (cut9_10_z_up r 1 7)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h16)
    (cut2_7_9_us r 2 h12)
    (cut2_10_9_7s r h7)
    (cut7_1_z_10s r 2 h9)
    (cut7_9_z_us r 2 1 h15)
    (cut7_2_z_9s r 2 h11)
    (cut7_10_z_us r 2 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_9_z_up r 7 1)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)

theorem seed26352 (r : Model) : Yes (asgn r) (seeds 26352) :=
  moveClause r 26352 (sparseMask 0x1e502c302d4030b03d003e206f30791079e08e308f6092f096e0a490aa93137314131a731ab31f133f136233625383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7230 r) rfl
  let h8 := neg h (eq7229 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 2 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h13)
    (cut1_2_6_9s r h8)
    (cut1_8_6_us r 2 h14)
    (cut1_6_z_8s r 6 h12)
    (cut9_1_z_up r 1 6 h19)
    (cut9_2_z_up r 1 9 h21)
    (cut9_8_z_up r 1 2 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut2_1_9_6s r h7)
    (cut2_9_z_us r 9 1 h15)
    (cut2_8_9_us r 2 h10)
    (cut2_6_9_8s r h6)
    (cut8_1_z_us r 2 6 h18)
    (cut8_9_z_up r 2 1 h24)
    (cut8_2_z_9p r 2 h20)
    (cut8_6_z_us r 2 8 h17)
    (cut6_1_8_us r 6 h11)
    (cut6_9_8_us r 1 h9)
    (cut6_2_8_9s r h5)
    (cut6_8_z_us r 8 2 h16)

theorem seed26353 (r : Model) : Yes (asgn r) (seeds 26353) :=
  moveClause r 26353 (sparseMask 0x1eb02c302d4030b03bc03d003e207bb084b085608ef08f6092f0968096e0a490aa93175317f31af31b331f137273729383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 2 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_2_7_9s r h7)
    (cut1_8_7_us r 2 h12)
    (cut1_7_z_8s r 7 h10)
    (cut9_1_z_up r 1 7 h17)
    (cut9_2_z_up r 1 9 h20)
    (cut9_8_z_up r 1 2 h22)
    (cut9_7_z_up r 1 8 h21)
    (cut2_1_9_7s r h6)
    (cut2_9_z_us r 9 1 h13)
    (cut2_8_9_us r 2 h8)
    (cut2_7_9_8s r h5)
    (cut8_1_z_us r 2 7 h16)
    (cut8_9_z_up r 2 1 h24)
    (cut8_2_z_9p r 2 h19)
    (cut8_7_z_us r 2 8 h15)
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_2_8_9p r h18)
    (cut7_8_z_us r 8 2 h14)

theorem seed26354 (r : Model) : Yes (asgn r) (seeds 26354) :=
  moveClause r 26354 (sparseMask 0x5f009b02c003d003e208f6092f096e097d09d00a490aa931c331f1322332273841389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 9 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_2_10_9s r h6)
    (cut1_8_10_us r 2 h9)
    (cut1_10_z_8s r 10 h11)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h15)
    (cut9_8_z_up r 1 2 h16)
    (cut9_10_z_up r 1 8)
    (cut2_1_9_10s r h5)
    (cut2_9_z_us r 9 1 h12)
    (cut2_8_9_us r 2 h10)
    (cut2_10_9_8s r h7)
    (cut8_1_z_10p r 2 h13)
    (cut8_9_z_up r 2 1 h17)
    (cut8_2_z_9p r 2 h14)
    (cut8_10_z_up r 2 8 h18)
    (cut10_1_z_up r 8 10)
    (cut10_9_z_up r 8 1)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)

theorem seed26355 (r : Model) : Yes (asgn r) (seeds 26355) :=
  moveClause r 26355 (sparseMask 0x2d4030b03e2041f0921092f099109a90a490ab30ac331f931fb31ff327f328132ad38b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 9 2 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_2_z_9s r 3 h9)
    (cut1_10_z_us r 3 2 h14)
    (cut1_3_z_10s r 3 h11)
    (cut9_1_z_up r 1 3 h17)
    (cut9_2_z_up r 1 9 h18)
    (cut9_10_z_up r 1 2)
    (cut9_3_z_10p r 1)
    (cut2_1_9_us r 3 h8)
    (cut2_9_z_us r 9 1 h15)
    (cut2_10_9_us r 2 h12)
    (cut2_3_9_10s r h6)
    (cut10_1_z_up r 2 3)
    (cut10_9_z_up r 2 1)
    (cut10_2_z_up r 2 9)
    (cut10_3_z_up r 2 10)
    (cut3_1_10_us r 3 h10)
    (cut3_9_10_us r 1 h7)
    (cut3_2_10_9s r h5)
    (cut3_10_z_us r 10 2 h13)

theorem seed26356 (r : Model) : Yes (asgn r) (seeds 26356) :=
  moveClause r 26356 (sparseMask 0x28102d4041904ea0509059905ec063d068506d00921093d09570a490aed0b2530d730db31c731cb3287328932b535b735b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7176 r) rfl
  let h6 := neg h (eq7175 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 3 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_3_z_9s r 4 h11)
    (cut1_5_z_us r 4 3 h18)
    (cut1_4_z_5s r 4 h13)
    (cut9_1_z_up r 1 4 h21)
    (cut9_3_z_up r 1 9 h22)
    (cut9_5_z_up r 1 3 h24)
    (cut9_4_z_up r 1 5 h23)
    (cut3_1_9_us r 4 h10)
    (cut3_9_z_us r 9 1 h15)
    (cut3_5_9_us r 3 h9)
    (cut3_4_9_5s r h6)
    (cut5_1_z_us r 3 4 h20)
    (cut5_9_z_us r 3 1 h14)
    (cut5_3_z_9s r 3 h8)
    (cut5_4_z_us r 3 5 h19)
    (cut4_1_5_us r 4 h12)
    (cut4_9_5_us r 1 h7)
    (cut4_3_5_9s r h5)
    (cut4_5_z_us r 5 3 h17)

theorem seed26357 (r : Model) : Yes (asgn r) (seeds 26357) :=
  moveClause r 26357 (sparseMask 0x1fd041904ea06d0093d0957097109bf0a490aed310b320b320f32273287328935c138a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7180 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h10)
    (cut1_3_10_9s r h6)
    (cut1_5_10_us r 3 h12)
    (cut1_10_z_5s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_3_z_up r 1 9 h17)
    (cut9_5_z_up r 1 3 h18)
    (cut9_10_z_up r 1 5)
    (cut3_1_9_10s r h5)
    (cut3_9_z_us r 9 1 h16)
    (cut3_5_9_us r 3 h9)
    (cut3_10_9_5s r h7)
    (cut5_1_z_10s r 3 h11)
    (cut5_9_z_us r 3 1 h15)
    (cut5_3_z_9s r 3 h8)
    (cut5_10_z_us r 3 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)

theorem seed26358 (r : Model) : Yes (asgn r) (seeds 26358) :=
  moveClause r 26358 (sparseMask 0x29902d402f903a703e2041904ea0719072f079e0921093d09610a490a5f0af9314331c731cb323d323f328b328d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 3 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_3_z_9s r 2 h12)
    (cut1_6_z_us r 2 3 h18)
    (cut1_2_z_6s r 2 h10)
    (cut9_1_z_up r 1 2 h21)
    (cut9_3_z_up r 1 9 h23)
    (cut9_6_z_up r 1 3 h24)
    (cut9_2_z_up r 1 6 h22)
    (cut3_1_9_us r 2 h11)
    (cut3_9_z_us r 9 1 h15)
    (cut3_6_9_us r 3 h8)
    (cut3_2_9_6s r h5)
    (cut6_1_z_us r 3 2 h20)
    (cut6_9_z_us r 3 1 h14)
    (cut6_3_z_9s r 3 h7)
    (cut6_2_z_us r 3 6 h19)
    (cut2_1_6_us r 2 h9)
    (cut2_9_6_us r 1 h13)
    (cut2_3_6_9s r h6)
    (cut2_6_z_us r 6 3 h17)

theorem seed26359 (r : Model) : Yes (asgn r) (seeds 26359) :=
  moveClause r 26359 (sparseMask 0x2af02d4041904ea051505c705ec07df081b08560921093d09690a490b030b253159315d31c731cb328f329132cf37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 3 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_3_z_9s r 4 h11)
    (cut1_7_z_us r 4 3 h18)
    (cut1_4_z_7s r 4 h13)
    (cut9_1_z_up r 1 4 h21)
    (cut9_3_z_up r 1 9 h22)
    (cut9_7_z_up r 1 3 h24)
    (cut9_4_z_up r 1 7 h23)
    (cut3_1_9_us r 4 h10)
    (cut3_9_z_us r 9 1 h15)
    (cut3_7_9_us r 3 h9)
    (cut3_4_9_7s r h6)
    (cut7_1_z_us r 3 4 h20)
    (cut7_9_z_us r 3 1 h14)
    (cut7_3_z_9s r 3 h8)
    (cut7_4_z_us r 3 7 h19)
    (cut4_1_7_us r 4 h12)
    (cut4_9_7_us r 1 h7)
    (cut4_3_7_9s r h5)
    (cut4_7_z_us r 7 3 h17)

theorem seed26360 (r : Model) : Yes (asgn r) (seeds 26360) :=
  moveClause r 26360 (sparseMask 0x1e502af02d4041904ea06ed0781079e083d0856093d09690a490b03312d31413169316d328f329133e33627362937ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h14)
    (cut1_3_6_9s r h8)
    (cut1_7_6_us r 3 h15)
    (cut1_6_z_7s r 6 h13)
    (cut9_1_z_up r 1 6 h21)
    (cut9_3_z_up r 1 9 h22)
    (cut9_7_z_up r 1 3 h24)
    (cut9_6_z_up r 1 7 h23)
    (cut3_1_9_6s r h7)
    (cut3_9_z_us r 9 1 h17)
    (cut3_7_9_us r 3 h11)
    (cut3_6_9_7s r h6)
    (cut7_1_z_us r 3 6 h20)
    (cut7_9_z_us r 3 1 h16)
    (cut7_3_z_9s r 3 h10)
    (cut7_6_z_us r 3 7 h19)
    (cut6_1_7_us r 6 h12)
    (cut6_9_7_us r 1 h9)
    (cut6_3_7_9s r h5)
    (cut6_7_z_us r 7 3 h18)

theorem seed26361 (r : Model) : Yes (asgn r) (seeds 26361) :=
  moveClause r 26361 (sparseMask 0x2c302d4041904d804ea051b05db05ec088f08c508f60921093d096e0a490b0b0b253197319b31c731cb329332df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h14)
    (cut1_3_z_9s r 4 h10)
    (cut1_8_z_us r 4 3 h16)
    (cut1_4_z_8s r 4 h12)
    (cut9_1_z_up r 1 4 h19)
    (cut9_3_z_up r 1 9 h21)
    (cut9_8_z_up r 1 3 h23)
    (cut9_4_z_up r 1 8 h22)
    (cut3_1_9_us r 4 h9)
    (cut3_9_z_us r 9 1 h13)
    (cut3_8_9_us r 3 h8)
    (cut3_4_9_8s r h6)
    (cut8_1_z_us r 3 4 h18)
    (cut8_9_z_up r 3 1 h24)
    (cut8_3_z_9p r 3 h20)
    (cut8_4_z_us r 3 8 h17)
    (cut4_1_8_us r 4 h11)
    (cut4_9_8_us r 1 h7)
    (cut4_3_8_9s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed26362 (r : Model) : Yes (asgn r) (seeds 26362) :=
  moveClause r 26362 (sparseMask 0x1eb02c302d4041904c404d804ea07bb084b085608ef08f6093d0968096e0a490b0b3175317f31af31b33293372b372d3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_3_7_9s r h7)
    (cut1_8_7_us r 3 h12)
    (cut1_7_z_8s r 7 h10)
    (cut9_1_z_up r 1 7 h17)
    (cut9_3_z_up r 1 9 h20)
    (cut9_8_z_up r 1 3 h22)
    (cut9_7_z_up r 1 8 h21)
    (cut3_1_9_7s r h6)
    (cut3_9_z_us r 9 1 h13)
    (cut3_8_9_us r 3 h8)
    (cut3_7_9_8s r h5)
    (cut8_1_z_us r 3 7 h16)
    (cut8_9_z_up r 3 1 h24)
    (cut8_3_z_9p r 3 h19)
    (cut8_7_z_us r 3 8 h15)
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_3_8_9p r h18)
    (cut7_8_z_us r 8 3 h14)

theorem seed26363 (r : Model) : Yes (asgn r) (seeds 26363) :=
  moveClause r 26363 (sparseMask 0x2d40311041904ea0921093d0991099d0a490a5f0b1531c731cb322932953297329938b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 3 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_3_z_9s r 2 h12)
    (cut1_10_z_us r 2 3 h14)
    (cut1_2_z_10s r 2 h8)
    (cut9_1_z_up r 1 2 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_2_z_10p r 1)
    (cut3_1_9_us r 2 h11)
    (cut3_9_z_us r 9 1 h15)
    (cut3_10_9_us r 3 h9)
    (cut3_2_9_10s r h5)
    (cut10_1_z_up r 3 2)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_2_z_up r 3 10)
    (cut2_1_10_us r 2 h7)
    (cut2_9_10_us r 1 h10)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h13)

theorem seed26364 (r : Model) : Yes (asgn r) (seeds 26364) :=
  moveClause r 26364 (sparseMask 0x2d4041904ea05270921093d099109b50a490b150b2531c731cb320332073295330138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_3_z_9s r 4 h12)
    (cut1_10_z_us r 4 3 h14)
    (cut1_4_z_10s r 4 h10)
    (cut9_1_z_up r 1 4 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_4_z_10p r 1)
    (cut3_1_9_us r 4 h11)
    (cut3_9_z_us r 9 1 h15)
    (cut3_10_9_us r 3 h8)
    (cut3_4_9_10s r h6)
    (cut10_1_z_up r 3 4)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut4_1_10_us r 4 h9)
    (cut4_9_10_us r 1 h7)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h13)

theorem seed26365 (r : Model) : Yes (asgn r) (seeds 26365) :=
  moveClause r 26365 (sparseMask 0x1df02d4041904ea0621093d09bf0a490b153101310b320b320f3295339b351f352138cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7100 r) rfl
  let h8 := neg h (eq7099 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h14)
    (cut1_3_5_9s r h8)
    (cut1_10_5_us r 3 h13)
    (cut1_5_z_10s r 5 h12)
    (cut9_1_z_up r 1 5 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_5_z_10p r 1)
    (cut3_1_9_5s r h7)
    (cut3_9_z_us r 9 1 h16)
    (cut3_10_9_us r 3 h10)
    (cut3_5_9_10s r h6)
    (cut10_1_z_up r 3 5)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut5_1_10_us r 5 h11)
    (cut5_9_10_us r 1 h9)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed26366 (r : Model) : Yes (asgn r) (seeds 26366) :=
  moveClause r 26366 (sparseMask 0x1e502d4041904ea06ff093d09c70a490b153141314b32133217329534113627362938d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h14)
    (cut1_3_6_9s r h8)
    (cut1_10_6_us r 3 h13)
    (cut1_6_z_10s r 6 h12)
    (cut9_1_z_up r 1 6 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_6_z_10p r 1)
    (cut3_1_9_6s r h7)
    (cut3_9_z_us r 9 1 h16)
    (cut3_10_9_us r 3 h10)
    (cut3_6_9_10s r h6)
    (cut10_1_z_up r 3 6)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_6_z_up r 3 10)
    (cut6_1_10_us r 6 h11)
    (cut6_9_10_us r 1 h9)
    (cut6_3_10_9s r h5)
    (cut6_10_z_us r 10 3 h15)

theorem seed26367 (r : Model) : Yes (asgn r) (seeds 26367) :=
  moveClause r 26367 (sparseMask 0x1eb02d4041904c004ea07c7093d096609cd0a490b15317f3189321b321f3295372b372d38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 9 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_3_7_9s r h7)
    (cut1_10_7_us r 3 h11)
    (cut1_7_z_10s r 7 h10)
    (cut9_1_z_up r 1 7 h15)
    (cut9_3_z_up r 1 9 h17)
    (cut9_10_z_up r 1 3)
    (cut9_7_z_10p r 1)
    (cut3_1_9_7s r h6)
    (cut3_9_z_us r 9 1 h14)
    (cut3_10_9_us r 3 h8)
    (cut3_7_9_10s r h5)
    (cut10_1_z_up r 3 7)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut7_1_10_us r 7 h9)
    (cut7_9_10_up r 1 h18)
    (cut7_3_10_9p r h16)
    (cut7_10_z_us r 10 3 h13)

theorem seed26368 (r : Model) : Yes (asgn r) (seeds 26368) :=
  moveClause r 26368 (sparseMask 0x1f102c002d4041904ea0879093d09d00a490b1531bb31c3322332953803380538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 9 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_8_us r 1 h11)
    (cut1_3_8_9s r h7)
    (cut1_10_8_us r 3 h10)
    (cut1_8_z_10s r 8 h9)
    (cut9_1_z_up r 1 8 h14)
    (cut9_3_z_up r 1 9 h15)
    (cut9_10_z_up r 1 3)
    (cut9_8_z_10p r 1)
    (cut3_1_9_8s r h6)
    (cut3_9_z_us r 9 1 h12)
    (cut3_10_9_us r 3 h8)
    (cut3_8_9_10s r h5)
    (cut10_1_z_up r 3 8)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h13)
    (cut8_9_10_up r 1)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)

theorem seed26369 (r : Model) : Yes (asgn r) (seeds 26369) :=
  moveClause r 26369 (sparseMask 0x1f102c302d403d103e2052105da05ec088f08a108f6092f094b096e0a490aa90b3331bb31d131d53267326932ef38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 4 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h12)
    (cut1_4_8_9s r h6)
    (cut1_2_8_us r 4 h9)
    (cut1_8_z_us r 8 2 h16)
    (cut9_1_z_up r 1 8 h19)
    (cut9_4_z_up r 1 9 h22)
    (cut9_2_z_up r 1 4 h20)
    (cut9_8_z_up r 1 2 h23)
    (cut4_1_9_8s r h5)
    (cut4_9_z_us r 9 1 h13)
    (cut4_2_9_us r 4 h10)
    (cut4_8_9_us r 2 h7)
    (cut2_1_z_8s r 4 h8)
    (cut2_9_z_us r 4 1 h14)
    (cut2_4_z_9s r 4 h11)
    (cut2_8_z_us r 4 2 h15)
    (cut8_1_z_us r 2 8 h18)
    (cut8_9_z_up r 2 1 h24)
    (cut8_4_z_9p r 2 h21)
    (cut8_2_z_us r 2 4 h17)

theorem seed26370 (r : Model) : Yes (asgn r) (seeds 26370) :=
  moveClause r 26370 (sparseMask 0x5f010f04ea05ec093d094b099109a90a490b150b4131fb31ff32273283328532f138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 1 9 4 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h10)
    (cut1_4_10_9s r h6)
    (cut1_3_10_us r 4 h12)
    (cut1_10_z_us r 10 3 h14)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h18)
    (cut9_3_z_up r 1 4 h17)
    (cut9_10_z_up r 1 3)
    (cut4_1_9_10s r h5)
    (cut4_9_z_us r 9 1 h15)
    (cut4_3_9_us r 4 h8)
    (cut4_10_9_us r 3 h7)
    (cut3_1_z_10s r 4 h11)
    (cut3_9_z_us r 4 1 h16)
    (cut3_4_z_9s r 4 h9)
    (cut3_10_z_us r 4 3 h13)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_4_z_up r 3 9)
    (cut10_3_z_up r 3 4)

theorem seed26371 (r : Model) : Yes (asgn r) (seeds 26371) :=
  moveClause r 26371 (sparseMask 0x1fd052105ec06d0094b0957097109bf0a490b4d310b320b320f322732e332e535ed38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h10)
    (cut1_4_10_9s r h6)
    (cut1_5_10_us r 4 h12)
    (cut1_10_z_5s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h17)
    (cut9_5_z_up r 1 4 h18)
    (cut9_10_z_up r 1 5)
    (cut4_1_9_10s r h5)
    (cut4_9_z_us r 9 1 h16)
    (cut4_5_9_us r 4 h9)
    (cut4_10_9_5s r h7)
    (cut5_1_z_10s r 4 h11)
    (cut5_9_z_us r 4 1 h15)
    (cut5_4_z_9s r 4 h8)
    (cut5_10_z_us r 4 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_4_z_up r 5 9)
    (cut10_5_z_up r 5 4)

theorem seed26372 (r : Model) : Yes (asgn r) (seeds 26372) :=
  moveClause r 26372 (sparseMask 0x1df029902d4052105ec0609069b06d0076f079e094b09610a490b5930e331013121312532e732e933493523352536e336e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7326 r) rfl
  let h6 := neg h (eq7325 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h14)
    (cut1_4_5_9s r h8)
    (cut1_6_5_us r 4 h15)
    (cut1_5_z_6s r 5 h13)
    (cut9_1_z_up r 1 5 h21)
    (cut9_4_z_up r 1 9 h22)
    (cut9_6_z_up r 1 4 h24)
    (cut9_5_z_up r 1 6 h23)
    (cut4_1_9_5s r h7)
    (cut4_9_z_us r 9 1 h17)
    (cut4_6_9_us r 4 h11)
    (cut4_5_9_6s r h6)
    (cut6_1_z_us r 4 5 h20)
    (cut6_9_z_us r 4 1 h16)
    (cut6_4_z_9s r 4 h10)
    (cut6_5_z_us r 4 6 h19)
    (cut5_1_6_us r 5 h12)
    (cut5_9_6_us r 1 h9)
    (cut5_4_6_9s r h5)
    (cut5_6_z_us r 6 4 h18)

theorem seed26373 (r : Model) : Yes (asgn r) (seeds 26373) :=
  moveClause r 26373 (sparseMask 0x1fd052105ec079e094b0961097509c70a490b59314b32133217322732e732e936eb38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7329 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h10)
    (cut1_4_10_9s r h6)
    (cut1_6_10_us r 4 h12)
    (cut1_10_z_6s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h17)
    (cut9_6_z_up r 1 4 h18)
    (cut9_10_z_up r 1 6)
    (cut4_1_9_10s r h5)
    (cut4_9_z_us r 9 1 h16)
    (cut4_6_9_us r 4 h9)
    (cut4_10_9_6s r h7)
    (cut6_1_z_10s r 4 h11)
    (cut6_9_z_us r 4 1 h15)
    (cut6_4_z_9s r 4 h8)
    (cut6_10_z_us r 4 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_9_z_up r 6 1)
    (cut10_4_z_up r 6 9)
    (cut10_6_z_up r 6 4)

theorem seed26374 (r : Model) : Yes (asgn r) (seeds 26374) :=
  moveClause r 26374 (sparseMask 0x2af02d4040d04c504ea052105ec07df080708560921094b09690a490ac30b633151315531cf31d3326332eb32ed37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 4 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_4_z_9s r 3 h11)
    (cut1_7_z_us r 3 4 h18)
    (cut1_3_z_7s r 3 h13)
    (cut9_1_z_up r 1 3 h21)
    (cut9_4_z_up r 1 9 h23)
    (cut9_7_z_up r 1 4 h24)
    (cut9_3_z_up r 1 7 h22)
    (cut4_1_9_us r 3 h10)
    (cut4_9_z_us r 9 1 h15)
    (cut4_7_9_us r 4 h8)
    (cut4_3_9_7s r h5)
    (cut7_1_z_us r 4 3 h20)
    (cut7_9_z_us r 4 1 h14)
    (cut7_4_z_9s r 4 h7)
    (cut7_3_z_us r 4 7 h19)
    (cut3_1_7_us r 3 h12)
    (cut3_9_7_us r 1 h9)
    (cut3_4_7_9s r h6)
    (cut3_7_z_us r 7 4 h17)

theorem seed26375 (r : Model) : Yes (asgn r) (seeds 26375) :=
  moveClause r 26375 (sparseMask 0x1fd052105ec0856094b0969097909cd0a490b633189321b321f322732eb32ed37d938a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h10)
    (cut1_4_10_9s r h6)
    (cut1_7_10_us r 4 h12)
    (cut1_10_z_7s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h17)
    (cut9_7_z_up r 1 4 h18)
    (cut9_10_z_up r 1 7)
    (cut4_1_9_10s r h5)
    (cut4_9_z_us r 9 1 h16)
    (cut4_7_9_us r 4 h9)
    (cut4_10_9_7s r h7)
    (cut7_1_z_10s r 4 h11)
    (cut7_9_z_us r 4 1 h15)
    (cut7_4_z_9s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_9_z_up r 7 1)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed26376 (r : Model) : Yes (asgn r) (seeds 26376) :=
  moveClause r 26376 (sparseMask 0x2c302d4041304d904ea052105da05ec088f08b308f60921094b096e0a490ac30b6b318f319331cf31d3327b32ef38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h14)
    (cut1_4_z_9s r 3 h10)
    (cut1_8_z_us r 3 4 h16)
    (cut1_3_z_8s r 3 h12)
    (cut9_1_z_up r 1 3 h19)
    (cut9_4_z_up r 1 9 h22)
    (cut9_8_z_up r 1 4 h23)
    (cut9_3_z_up r 1 8 h20)
    (cut4_1_9_us r 3 h9)
    (cut4_9_z_us r 9 1 h13)
    (cut4_8_9_us r 4 h7)
    (cut4_3_9_8s r h5)
    (cut8_1_z_us r 4 3 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h21)
    (cut8_3_z_us r 4 8 h17)
    (cut3_1_8_us r 3 h11)
    (cut3_9_8_us r 1 h8)
    (cut3_4_8_9s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed26377 (r : Model) : Yes (asgn r) (seeds 26377) :=
  moveClause r 26377 (sparseMask 0x1df02c302d4052105da05ec061506c106d008d508f6094b096e0a490b6b30f73101319f31a332ef336f3523352538773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h13)
    (cut1_4_5_9s r h8)
    (cut1_8_5_us r 4 h14)
    (cut1_5_z_8s r 5 h12)
    (cut9_1_z_up r 1 5 h19)
    (cut9_4_z_up r 1 9 h21)
    (cut9_8_z_up r 1 4 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut4_1_9_5s r h7)
    (cut4_9_z_us r 9 1 h15)
    (cut4_8_9_us r 4 h10)
    (cut4_5_9_8s r h6)
    (cut8_1_z_us r 4 5 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h20)
    (cut8_5_z_us r 4 8 h17)
    (cut5_1_8_us r 5 h11)
    (cut5_9_8_us r 1 h9)
    (cut5_4_8_9s r h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed26378 (r : Model) : Yes (asgn r) (seeds 26378) :=
  moveClause r 26378 (sparseMask 0x1e502c302d4052105da05ec06f30791079e08e308f6094b096e0a490b6b3137314131a731ab32ef33f1362b362d387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h13)
    (cut1_4_6_9s r h8)
    (cut1_8_6_us r 4 h14)
    (cut1_6_z_8s r 6 h12)
    (cut9_1_z_up r 1 6 h19)
    (cut9_4_z_up r 1 9 h21)
    (cut9_8_z_up r 1 4 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut4_1_9_6s r h7)
    (cut4_9_z_us r 9 1 h15)
    (cut4_8_9_us r 4 h10)
    (cut4_6_9_8s r h6)
    (cut8_1_z_us r 4 6 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h20)
    (cut8_6_z_us r 4 8 h17)
    (cut6_1_8_us r 6 h11)
    (cut6_9_8_us r 1 h9)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed26379 (r : Model) : Yes (asgn r) (seeds 26379) :=
  moveClause r 26379 (sparseMask 0x1eb02c302d4052105c605da05ec07bb084b085608ef08f6094b0968096e0a490b6b3175317f31af31b332ef372f3731387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_4_7_9s r h7)
    (cut1_8_7_us r 4 h12)
    (cut1_7_z_8s r 7 h10)
    (cut9_1_z_up r 1 7 h17)
    (cut9_4_z_up r 1 9 h20)
    (cut9_8_z_up r 1 4 h22)
    (cut9_7_z_up r 1 8 h21)
    (cut4_1_9_7s r h6)
    (cut4_9_z_us r 9 1 h13)
    (cut4_8_9_us r 4 h8)
    (cut4_7_9_8s r h5)
    (cut8_1_z_us r 4 7 h16)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h19)
    (cut8_7_z_us r 4 8 h15)
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_4_8_9p r h18)
    (cut7_8_z_us r 8 4 h14)

theorem seed26380 (r : Model) : Yes (asgn r) (seeds 26380) :=
  moveClause r 26380 (sparseMask 0x1fd02c0052105da05ec08f6094b096e097d09d00a490b6b31c33223322732ef388138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 1 9 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h9)
    (cut1_4_10_9s r h6)
    (cut1_8_10_us r 4 h10)
    (cut1_10_z_8s r 10 h11)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h15)
    (cut9_8_z_up r 1 4 h16)
    (cut9_10_z_up r 1 8)
    (cut4_1_9_10s r h5)
    (cut4_9_z_us r 9 1 h12)
    (cut4_8_9_us r 4 h8)
    (cut4_10_9_8s r h7)
    (cut8_1_z_10p r 4 h13)
    (cut8_9_z_up r 4 1 h17)
    (cut8_4_z_9p r 4 h14)
    (cut8_10_z_up r 4 8 h18)
    (cut10_1_z_up r 8 10)
    (cut10_9_z_up r 8 1)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed26381 (r : Model) : Yes (asgn r) (seeds 26381) :=
  moveClause r 26381 (sparseMask 0x2d40311052105ec0921094b0991099d0a490a5f0b7531cf31d332293297329932f138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_4_z_9s r 2 h12)
    (cut1_10_z_us r 2 4 h14)
    (cut1_2_z_10s r 2 h9)
    (cut9_1_z_up r 1 2 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_10_z_up r 1 4)
    (cut9_2_z_10p r 1)
    (cut4_1_9_us r 2 h11)
    (cut4_9_z_us r 9 1 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_2_9_10s r h5)
    (cut10_1_z_up r 4 2)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_2_z_up r 4 10)
    (cut2_1_10_us r 2 h8)
    (cut2_9_10_us r 1 h10)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h13)

theorem seed26382 (r : Model) : Yes (asgn r) (seeds 26382) :=
  moveClause r 26382 (sparseMask 0x2d4041f052105ec0921094b099109a90a490ac30b7531cf31d331fb31ff32ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_4_z_9s r 3 h12)
    (cut1_10_z_us r 3 4 h14)
    (cut1_3_z_10s r 3 h10)
    (cut9_1_z_up r 1 3 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_10_z_up r 1 4)
    (cut9_3_z_10p r 1)
    (cut4_1_9_us r 3 h11)
    (cut4_9_z_us r 9 1 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_3_9_10s r h5)
    (cut10_1_z_up r 4 3)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h9)
    (cut3_9_10_us r 1 h8)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h13)

theorem seed26383 (r : Model) : Yes (asgn r) (seeds 26383) :=
  moveClause r 26383 (sparseMask 0x1df02d4052105ec0621094b09bf0a490b753101310b320b320f32f1339b3523352538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h14)
    (cut1_4_5_9s r h8)
    (cut1_10_5_us r 4 h13)
    (cut1_5_z_10s r 5 h12)
    (cut9_1_z_up r 1 5 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_10_z_up r 1 4)
    (cut9_5_z_10p r 1)
    (cut4_1_9_5s r h7)
    (cut4_9_z_us r 9 1 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut10_1_z_up r 4 5)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_1_10_us r 5 h11)
    (cut5_9_10_us r 1 h9)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed26384 (r : Model) : Yes (asgn r) (seeds 26384) :=
  moveClause r 26384 (sparseMask 0x1e502d4052105ec06ff094b09c70a490b753141314b3213321732f13411362b362d38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 9 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h14)
    (cut1_4_6_9s r h8)
    (cut1_10_6_us r 4 h13)
    (cut1_6_z_10s r 6 h12)
    (cut9_1_z_up r 1 6 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_10_z_up r 1 4)
    (cut9_6_z_10p r 1)
    (cut4_1_9_6s r h7)
    (cut4_9_z_us r 9 1 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_6_9_10s r h6)
    (cut10_1_z_up r 4 6)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_1_10_us r 6 h11)
    (cut6_9_10_us r 1 h9)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed26385 (r : Model) : Yes (asgn r) (seeds 26385) :=
  moveClause r 26385 (sparseMask 0x1eb02d4052105c205ec07c7094b096609cd0a490b75317f3189321b321f32f1372f373138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 9 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_4_7_9s r h7)
    (cut1_10_7_us r 4 h11)
    (cut1_7_z_10s r 7 h10)
    (cut9_1_z_up r 1 7 h15)
    (cut9_4_z_up r 1 9 h17)
    (cut9_10_z_up r 1 4)
    (cut9_7_z_10p r 1)
    (cut4_1_9_7s r h6)
    (cut4_9_z_us r 9 1 h14)
    (cut4_10_9_us r 4 h8)
    (cut4_7_9_10s r h5)
    (cut10_1_z_up r 4 7)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_1_10_us r 7 h9)
    (cut7_9_10_up r 1 h18)
    (cut7_4_10_9p r h16)
    (cut7_10_z_us r 10 4 h13)

theorem seed26386 (r : Model) : Yes (asgn r) (seeds 26386) :=
  moveClause r 26386 (sparseMask 0x1f102c002d4052105ec0879094b09d00a490b7531bb31c3322332f13807380938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTest r.q 1 9 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_8_us r 1 h11)
    (cut1_4_8_9s r h7)
    (cut1_10_8_us r 4 h10)
    (cut1_8_z_10s r 8 h9)
    (cut9_1_z_up r 1 8 h14)
    (cut9_4_z_up r 1 9 h15)
    (cut9_10_z_up r 1 4)
    (cut9_8_z_10p r 1)
    (cut4_1_9_8s r h6)
    (cut4_9_z_us r 9 1 h12)
    (cut4_10_9_us r 4 h8)
    (cut4_8_9_10s r h5)
    (cut10_1_z_up r 4 8)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h13)
    (cut8_9_10_up r 1)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)

theorem seed26387 (r : Model) : Yes (asgn r) (seeds 26387) :=
  moveClause r 26387 (sparseMask 0x22302d4033103e2050905ec061b06d00921092f09570a490a5f0b3330d730d930db30dd31d731d931db31dd32b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6553 r) rfl
  let h14 := neg h (eq6552 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h18)
    (cut1_5_z_9s r 2 h11)
    (cut1_4_z_5s r 2 h15)
    (cut1_2_z_us r 2 4 h19)
    (cut9_1_z_up r 1 2 h21)
    (cut9_5_z_up r 1 9 h24)
    (cut9_4_z_up r 1 5 h23)
    (cut9_2_z_up r 1 4 h22)
    (cut5_1_9_us r 2 h9)
    (cut5_9_z_us r 9 1 h16)
    (cut5_4_9_us r 5 h5)
    (cut5_2_9_us r 4 h8)
    (cut4_1_5_us r 2 h13)
    (cut4_9_5_us r 1 h7)
    (cut4_5_z_9s r 5 h6)
    (cut4_2_5_us r 4 h12)
    (cut2_1_z_us r 4 2 h20)
    (cut2_9_z_us r 4 1 h17)
    (cut2_5_z_9s r 4 h10)
    (cut2_4_z_5s r 4 h14)

theorem seed26388 (r : Model) : Yes (asgn r) (seeds 26388) :=
  moveClause r 26388 (sparseMask 0x1e5029902d4050905b105ec061b06d00719079e095709610a490b59314132af32b532e332e53377337934e734e9362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7072 r) rfl
  let h8 := neg h (eq7071 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 5 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_6_us r 1 h15)
    (cut1_5_6_9s r h6)
    (cut1_4_6_5s r h8)
    (cut1_6_z_us r 6 4 h18)
    (cut9_1_z_up r 1 6 h21)
    (cut9_5_z_up r 1 9 h23)
    (cut9_4_z_up r 1 5 h22)
    (cut9_6_z_up r 1 4 h24)
    (cut5_1_9_6s r h5)
    (cut5_9_z_us r 9 1 h17)
    (cut5_4_9_us r 5 h11)
    (cut5_6_9_us r 4 h10)
    (cut4_1_5_6s r h7)
    (cut4_9_5_us r 1 h13)
    (cut4_5_z_9s r 5 h12)
    (cut4_6_5_us r 4 h14)
    (cut6_1_z_us r 4 6 h20)
    (cut6_9_z_us r 4 1 h16)
    (cut6_5_z_9s r 4 h9)
    (cut6_4_z_us r 4 5 h19)

theorem seed26389 (r : Model) : Yes (asgn r) (seeds 26389) :=
  moveClause r 26389 (sparseMask 0x1fd050905ec061b06d0095709910a490b75322732b532b732e332e533873537353938ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h14)
    (cut1_5_10_9s r h6)
    (cut1_4_10_5s r h8)
    (cut1_10_z_us r 10 4 h15)
    (cut9_1_z_10p r 1)
    (cut9_5_z_up r 1 9 h18)
    (cut9_4_z_up r 1 5 h17)
    (cut9_10_z_up r 1 4)
    (cut5_1_9_10s r h5)
    (cut5_9_z_us r 9 1 h16)
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut4_1_5_10s r h7)
    (cut4_9_5_us r 1 h13)
    (cut4_5_z_9s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)

theorem seed26390 (r : Model) : Yes (asgn r) (seeds 26390) :=
  moveClause r 26390 (sparseMask 0x1eb02af02d4061b06d006e70781079e07b5083d08560957096109690a49312d316d317f33773379337f34ff370337333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq7083 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_5_7_9s r h6)
    (cut1_6_7_5s r h8)
    (cut1_7_z_6s r 7 h14)
    (cut9_1_z_up r 1 7 h21)
    (cut9_5_z_up r 1 9 h22)
    (cut9_6_z_up r 1 5 h23)
    (cut9_7_z_up r 1 6 h24)
    (cut5_1_9_7s r h5)
    (cut5_9_z_us r 9 1 h17)
    (cut5_6_9_us r 5 h11)
    (cut5_7_9_6s r h7)
    (cut6_1_z_7s r 5 h13)
    (cut6_9_z_us r 5 1 h16)
    (cut6_5_z_9s r 5 h10)
    (cut6_7_z_us r 5 6 h18)
    (cut7_1_z_us r 6 7 h20)
    (cut7_9_z_us r 6 1 h15)
    (cut7_5_z_9s r 6 h9)
    (cut7_6_z_us r 6 5 h19)

theorem seed26391 (r : Model) : Yes (asgn r) (seeds 26391) :=
  moveClause r 26391 (sparseMask 0x4b013d02c302d406c006d006e70791079e086908e308f609570961096e0a49313731ab31bb3377337935133705380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq7342 r) rfl
  let h8 := neg h (eq7093 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 5 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h11)
    (cut1_5_8_9s r h6)
    (cut1_6_8_5s r h8)
    (cut1_8_z_6s r 8 h13)
    (cut9_1_z_up r 1 8 h19)
    (cut9_5_z_up r 1 9 h21)
    (cut9_6_z_up r 1 5 h22)
    (cut9_8_z_up r 1 6 h23)
    (cut5_1_9_8s r h5)
    (cut5_9_z_us r 9 1 h15)
    (cut5_6_9_us r 5 h10)
    (cut5_8_9_6s r h7)
    (cut6_1_z_8s r 5 h12)
    (cut6_9_z_us r 5 1 h14)
    (cut6_5_z_9s r 5 h9)
    (cut6_8_z_us r 5 6 h16)
    (cut8_1_z_us r 6 8 h18)
    (cut8_9_z_up r 6 1 h24)
    (cut8_5_z_9p r 6 h20)
    (cut8_6_z_us r 6 5 h17)

theorem seed26392 (r : Model) : Yes (asgn r) (seeds 26392) :=
  moveClause r 26392 (sparseMask 0x1fd061b06d006e7079e09570961097509c70a49314b3217322733773379353b370738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7343 r) rfl
  let h8 := neg h (eq7113 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h11)
    (cut1_5_10_9s r h6)
    (cut1_6_10_5s r h8)
    (cut1_10_z_6s r 10 h13)
    (cut9_1_z_10p r 1)
    (cut9_5_z_up r 1 9 h17)
    (cut9_6_z_up r 1 5 h18)
    (cut9_10_z_up r 1 6)
    (cut5_1_9_10s r h5)
    (cut5_9_z_us r 9 1 h16)
    (cut5_6_9_us r 5 h10)
    (cut5_10_9_6s r h7)
    (cut6_1_z_10s r 5 h12)
    (cut6_9_z_us r 5 1 h15)
    (cut6_5_z_9s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_9_z_up r 6 1)
    (cut10_5_z_up r 6 9)
    (cut10_6_z_up r 6 5)

theorem seed26393 (r : Model) : Yes (asgn r) (seeds 26393) :=
  moveClause r 26393 (sparseMask 0x2c302d4030503d103e2061b06c006d0086508f609210957096e0a490a5f30f730f931bd31d731db32673269338338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_5_z_9s r 2 h11)
    (cut1_8_z_5s r 2 h14)
    (cut1_2_z_8s r 2 h9)
    (cut9_1_z_up r 1 2 h19)
    (cut9_5_z_up r 1 9 h22)
    (cut9_8_z_up r 1 5 h23)
    (cut9_2_z_up r 1 8 h20)
    (cut5_1_9_us r 2 h10)
    (cut5_9_z_us r 9 1 h15)
    (cut5_8_9_us r 5 h7)
    (cut5_2_9_8s r h5)
    (cut8_1_z_us r 5 2 h18)
    (cut8_9_z_up r 5 1 h24)
    (cut8_5_z_9p r 5 h21)
    (cut8_2_z_us r 5 8 h17)
    (cut2_1_8_us r 2 h8)
    (cut2_9_8_us r 1 h12)
    (cut2_5_8_9s r h6)
    (cut2_8_z_5s r 8 h13)

theorem seed26394 (r : Model) : Yes (asgn r) (seeds 26394) :=
  moveClause r 26394 (sparseMask 0x1e502c302d4061b06c006d006f30791079e086508e308f60957096e0a49314131a731ab338333f134ed362f3631388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq7074 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6893 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h14)
    (cut1_5_6_9s r h8)
    (cut1_8_6_5s r h9)
    (cut1_6_z_8s r 6 h13)
    (cut9_1_z_up r 1 6 h19)
    (cut9_5_z_up r 1 9 h21)
    (cut9_8_z_up r 1 5 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut5_1_9_6s r h7)
    (cut5_9_z_us r 9 1 h15)
    (cut5_8_9_us r 5 h11)
    (cut5_6_9_8s r h6)
    (cut8_1_z_us r 5 6 h18)
    (cut8_9_z_up r 5 1 h24)
    (cut8_5_z_9p r 5 h20)
    (cut8_6_z_us r 5 8 h17)
    (cut6_1_8_us r 6 h12)
    (cut6_9_8_us r 1 h10)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed26395 (r : Model) : Yes (asgn r) (seeds 26395) :=
  moveClause r 26395 (sparseMask 0x1eb02c302d4061b06ae06c006d007bb084b0856086508ef08f609570968096e0a49317f31af31b333833501373337353893) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7366 r) rfl
  let h7 := neg h (eq7365 r) rfl
  let h8 := neg h (eq7084 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1197 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_5_7_9s r h7)
    (cut1_8_7_5s r h8)
    (cut1_7_z_8s r 7 h11)
    (cut9_1_z_up r 1 7 h17)
    (cut9_5_z_up r 1 9 h20)
    (cut9_8_z_up r 1 5 h22)
    (cut9_7_z_up r 1 8 h21)
    (cut5_1_9_7s r h6)
    (cut5_9_z_us r 9 1 h13)
    (cut5_8_9_us r 5 h9)
    (cut5_7_9_8s r h5)
    (cut8_1_z_us r 5 7 h16)
    (cut8_9_z_up r 5 1 h24)
    (cut8_5_z_9p r 5 h19)
    (cut8_7_z_us r 5 8 h15)
    (cut7_1_8_us r 7 h10)
    (cut7_9_8_up r 1 h23)
    (cut7_5_8_9p r h18)
    (cut7_8_z_us r 8 5 h14)

theorem seed26396 (r : Model) : Yes (asgn r) (seeds 26396) :=
  moveClause r 26396 (sparseMask 0x2d40311061b06d00921095709710a490a5f310b310d31d731db322932973299338738bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_5_z_9s r 2 h12)
    (cut1_10_z_5s r 2 h14)
    (cut1_2_z_10s r 2 h9)
    (cut9_1_z_up r 1 2 h17)
    (cut9_5_z_up r 1 9 h18)
    (cut9_10_z_up r 1 5)
    (cut9_2_z_10p r 1)
    (cut5_1_9_us r 2 h11)
    (cut5_9_z_us r 9 1 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_2_9_10s r h5)
    (cut10_1_z_up r 5 2)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)
    (cut10_2_z_up r 5 10)
    (cut2_1_10_us r 2 h8)
    (cut2_9_10_us r 1 h10)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h13)

theorem seed26397 (r : Model) : Yes (asgn r) (seeds 26397) :=
  moveClause r 26397 (sparseMask 0x2d4041f061b06d00921095709710a490ac3310b31d731db31fb31ff323b32ad338738cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_5_z_9s r 3 h13)
    (cut1_10_z_5s r 3 h14)
    (cut1_3_z_10s r 3 h11)
    (cut9_1_z_up r 1 3 h17)
    (cut9_5_z_up r 1 9 h18)
    (cut9_10_z_up r 1 5)
    (cut9_3_z_10p r 1)
    (cut5_1_9_us r 3 h12)
    (cut5_9_z_us r 9 1 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_3_9_10s r h5)
    (cut10_1_z_up r 5 3)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h10)
    (cut3_9_10_us r 1 h8)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h9)

theorem seed26398 (r : Model) : Yes (asgn r) (seeds 26398) :=
  moveClause r 26398 (sparseMask 0x2d40527061b06d00921095709710a490b25310b31d731db3203320732b73301338738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_5_z_9s r 4 h13)
    (cut1_10_z_5s r 4 h14)
    (cut1_4_z_10s r 4 h11)
    (cut9_1_z_up r 1 4 h17)
    (cut9_5_z_up r 1 9 h18)
    (cut9_10_z_up r 1 5)
    (cut9_4_z_10p r 1)
    (cut5_1_9_us r 4 h12)
    (cut5_9_z_us r 9 1 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_4_9_10s r h5)
    (cut10_1_z_up r 5 4)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)
    (cut10_4_z_up r 5 10)
    (cut4_1_10_us r 4 h10)
    (cut4_9_10_us r 1 h8)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h9)

theorem seed26399 (r : Model) : Yes (asgn r) (seeds 26399) :=
  moveClause r 26399 (sparseMask 0x1e502d4061b06d006ff0957097109c70a493141321332173387341134f1362f363138e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq7076 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 9 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h14)
    (cut1_5_6_9s r h8)
    (cut1_10_6_5s r h9)
    (cut1_6_z_10s r 6 h13)
    (cut9_1_z_up r 1 6 h17)
    (cut9_5_z_up r 1 9 h18)
    (cut9_10_z_up r 1 5)
    (cut9_6_z_10p r 1)
    (cut5_1_9_6s r h7)
    (cut5_9_z_us r 9 1 h16)
    (cut5_10_9_us r 5 h11)
    (cut5_6_9_10s r h6)
    (cut10_1_z_up r 5 6)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_us r 6 h12)
    (cut6_9_10_us r 1 h10)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)

end ElevenFiveSAT
