import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23040 (r : Model) : Yes (asgn r) (seeds 23040) :=
  moveClause r 23040 (sparseMask 0x33018f022302af033103bd060f06af07df07f3082d0a370a5d0a5f306f30713075307730e930eb30f13161316331653167) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6623 r) rfl
  let h6 := neg h (eq6622 r) rfl
  let h7 := neg h (eq6621 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6500 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 1 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h14)
    (cut0_1_5_us r 2 h15)
    (cut0_7_5_us r 1 h10)
    (cut0_5_z_7s r 5 h11)
    (cut2_0_z_5s r 0 h12)
    (cut2_1_z_us r 0 2 h23)
    (cut2_7_z_us r 0 1 h17)
    (cut2_5_z_7s r 0 h7)
    (cut1_0_z_5s r 2 h13)
    (cut1_2_z_us r 2 0 h21)
    (cut1_7_z_us r 2 1 h18)
    (cut1_5_z_7s r 2 h8)
    (cut7_0_z_us r 1 5 h24)
    (cut7_2_z_us r 1 0 h20)
    (cut7_1_z_us r 1 2 h22)
    (cut7_5_z_us r 1 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_2_7_us r 0 h5)
    (cut5_1_7_us r 2 h6)
    (cut5_7_z_us r 7 1 h16)

theorem seed23041 (r : Model) : Yes (asgn r) (seeds 23041) :=
  moveClause r 23041 (sparseMask 0x3d018f022302af033103bd06ed078107df07f3083d0a370a5d0a5f307b307d308130833129312b31313169316b316d316f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6627 r) rfl
  let h6 := neg h (eq6626 r) rfl
  let h7 := neg h (eq6625 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6506 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 1 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h14)
    (cut0_1_6_us r 2 h15)
    (cut0_7_6_us r 1 h10)
    (cut0_6_z_7s r 6 h11)
    (cut2_0_z_6s r 0 h12)
    (cut2_1_z_us r 0 2 h23)
    (cut2_7_z_us r 0 1 h17)
    (cut2_6_z_7s r 0 h7)
    (cut1_0_z_6s r 2 h13)
    (cut1_2_z_us r 2 0 h21)
    (cut1_7_z_us r 2 1 h18)
    (cut1_6_z_7s r 2 h8)
    (cut7_0_z_us r 1 6 h24)
    (cut7_2_z_us r 1 0 h20)
    (cut7_1_z_us r 1 2 h22)
    (cut7_6_z_us r 1 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_2_7_us r 0 h5)
    (cut6_1_7_us r 2 h6)
    (cut6_7_z_us r 7 1 h16)

theorem seed23042 (r : Model) : Yes (asgn r) (seeds 23042) :=
  moveClause r 23042 (sparseMask 0x5b01c0022302af02d4033103bd03e207df07f30856090509690a370a5d0a5f309f30a130a530a7317b317d317f31813183) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6637 r) rfl
  let h6 := neg h (eq6636 r) rfl
  let h7 := neg h (eq6635 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 1 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_1_9_us r 2 h13)
    (cut0_7_9_us r 1 h9)
    (cut0_9_z_7s r 9 h8)
    (cut2_0_z_9s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_7_z_us r 0 1 h15)
    (cut2_9_z_7s r 0 h6)
    (cut1_0_z_9s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_7_z_us r 2 1 h16)
    (cut1_9_z_7s r 2 h7)
    (cut7_0_z_9s r 1 h5)
    (cut7_2_z_us r 1 0 h17)
    (cut7_1_z_us r 1 2 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_2_z_up r 7 0 h23)
    (cut9_1_z_up r 7 2 h22)
    (cut9_7_z_up r 7 1 h24)

theorem seed23043 (r : Model) : Yes (asgn r) (seeds 23043) :=
  moveClause r 23043 (sparseMask 0x65022302af033103bd07df07f3097909cd0a370a5d0a5f30ab30ad30b130b3318531873189318b318d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6642 r) rfl
  let h6 := neg h (eq6641 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 0 2 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_1_10_us r 2 h13)
    (cut0_7_10_us r 1 h9)
    (cut0_10_z_7s r 10 h8)
    (cut2_0_z_10s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_7_z_us r 0 1 h15)
    (cut2_10_z_7s r 0 h6)
    (cut1_0_z_10s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_7_z_us r 2 1 h16)
    (cut1_10_z_7s r 2 h7)
    (cut7_0_z_10s r 1 h5)
    (cut7_2_z_us r 1 0 h17)
    (cut7_1_z_us r 1 2 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_1_z_up r 7 2)
    (cut10_7_z_up r 7 1)

theorem seed23044 (r : Model) : Yes (asgn r) (seeds 23044) :=
  moveClause r 23044 (sparseMask 0x4701ab022302c3033103d107bb084b088f08a108ef0a410a5d0a5f30873089308d308f31713173317931af31b131b331b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6662 r) rfl
  let h6 := neg h (eq6661 r) rfl
  let h7 := neg h (eq6660 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6514 r) rfl
  let h14 := neg h (eq6512 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 1 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h14)
    (cut0_1_7_us r 2 h15)
    (cut0_8_7_us r 1 h10)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h12)
    (cut2_1_z_us r 0 2 h23)
    (cut2_8_z_us r 0 1 h17)
    (cut2_7_z_8s r 0 h7)
    (cut1_0_z_7s r 2 h13)
    (cut1_2_z_us r 2 0 h21)
    (cut1_8_z_us r 2 1 h18)
    (cut1_7_z_8s r 2 h8)
    (cut8_0_z_us r 1 7 h24)
    (cut8_2_z_us r 1 0 h20)
    (cut8_1_z_us r 1 2 h22)
    (cut8_7_z_us r 1 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_2_8_us r 0 h5)
    (cut7_1_8_us r 2 h6)
    (cut7_8_z_us r 8 1 h16)

theorem seed23045 (r : Model) : Yes (asgn r) (seeds 23045) :=
  moveClause r 23045 (sparseMask 0x6501a6022302c3033103d1088f08a1097d09d00a410a5d0a5f30ab30ad30b130b331bf31c131c331c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6670 r) rfl
  let h6 := neg h (eq6669 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq410 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq275 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 1 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h11)
    (cut0_1_10_us r 2 h12)
    (cut0_8_10_us r 1 h8)
    (cut0_10_z_8s r 10 h7)
    (cut2_0_z_10s r 0 h9)
    (cut2_1_z_us r 0 2 h18)
    (cut2_8_z_us r 0 1 h13)
    (cut2_10_z_8s r 0 h5)
    (cut1_0_z_10s r 2 h10)
    (cut1_2_z_us r 2 0 h16)
    (cut1_8_z_us r 2 1 h14)
    (cut1_10_z_8s r 2 h6)
    (cut8_0_z_10p r 1 h19)
    (cut8_2_z_us r 1 0 h15)
    (cut8_1_z_us r 1 2 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_1_z_up r 8 2)
    (cut10_8_z_up r 8 1)

theorem seed23046 (r : Model) : Yes (asgn r) (seeds 23046) :=
  moveClause r 23046 (sparseMask 0x3d01c0022302d4033103e206f9079e0921092f09610a490a5d0a5f307b307d30813083313d313f314531df31e131e331e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6686 r) rfl
  let h6 := neg h (eq6685 r) rfl
  let h7 := neg h (eq6684 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6506 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 1 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h14)
    (cut0_1_6_us r 2 h15)
    (cut0_9_6_us r 1 h10)
    (cut0_6_z_9s r 6 h11)
    (cut2_0_z_6s r 0 h12)
    (cut2_1_z_us r 0 2 h20)
    (cut2_9_z_us r 0 1 h17)
    (cut2_6_z_9s r 0 h7)
    (cut1_0_z_6s r 2 h13)
    (cut1_2_z_us r 2 0 h19)
    (cut1_9_z_us r 2 1 h18)
    (cut1_6_z_9s r 2 h8)
    (cut9_0_z_up r 1 6 h21)
    (cut9_2_z_up r 1 0 h23)
    (cut9_1_z_up r 1 2 h22)
    (cut9_6_z_up r 1 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_2_9_us r 0 h5)
    (cut6_1_9_us r 2 h6)
    (cut6_9_z_us r 9 1 h16)

theorem seed23047 (r : Model) : Yes (asgn r) (seeds 23047) :=
  moveClause r 23047 (sparseMask 0x5b02230331090f0991099d0a4d0a5d0a5f309f30a130a530a731f331f532273229) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6720 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  fiveTest r.q 0 2 1 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h11)
    (cut0_1_9_us r 2 h12)
    (cut0_10_9_us r 1 h7)
    (cut0_9_z_10s r 9 h8)
    (cut2_0_z_9s r 0 h9)
    (cut2_1_z_us r 0 2 h16)
    (cut2_10_z_us r 0 1 h13)
    (cut2_9_z_10s r 0 h5)
    (cut1_0_z_9s r 2 h10)
    (cut1_2_z_us r 2 0 h15)
    (cut1_10_z_us r 2 1 h14)
    (cut1_9_z_10s r 2 h6)
    (cut10_0_z_up r 1 9)
    (cut10_2_z_up r 1 0)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)

theorem seed23048 (r : Model) : Yes (asgn r) (seeds 23048) :=
  moveClause r 23048 (sparseMask 0x6900a300dd0117020102230245026703150331035303750423043f045b047d052b05470563057f0a4f0a5d0a6d0adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq705 r) rfl
  let h6 := neg h (eq691 r) rfl
  let h7 := neg h (eq677 r) rfl
  let h8 := neg h (eq663 r) rfl
  let h9 := neg h (eq576 r) rfl
  let h10 := neg h (eq559 r) rfl
  let h11 := neg h (eq545 r) rfl
  let h12 := neg h (eq531 r) rfl
  let h13 := neg h (eq444 r) rfl
  let h14 := neg h (eq427 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := neg h (eq275 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq141 r) rfl
  let h22 := neg h (eq112 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 3 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_3_z_us r 1 2 h12)
    (cut0_4_z_us r 1 3 h8)
    (cut0_1_z_us r 1 4 h20)
    (cut2_0_z_us r 0 1 h23)
    (cut2_3_z_us r 0 2 h10)
    (cut2_4_z_us r 0 3 h6)
    (cut2_1_z_us r 0 4 h19)
    (cut3_0_z_us r 2 1 h22)
    (cut3_2_z_us r 2 0 h14)
    (cut3_4_z_us r 2 3 h5)
    (cut3_1_z_us r 2 4 h18)
    (cut4_0_z_us r 3 1 h21)
    (cut4_2_z_us r 3 0 h13)
    (cut4_3_z_us r 3 2 h9)
    (cut4_1_z_us r 3 4 h17)
    (cut1_0_z_us r 4 1 h24)
    (cut1_2_z_us r 4 0 h15)
    (cut1_3_z_us r 4 2 h11)
    (cut1_4_z_us r 4 3 h7)

theorem seed23049 (r : Model) : Yes (asgn r) (seeds 23049) :=
  moveClause r 23049 (sparseMask 0x33014503530375038f045b047d04970563057f059906250655066d06850a5d0a6d0adf0b4d307130733077307930b730b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6536 r) rfl
  let h6 := neg h (eq6535 r) rfl
  let h7 := neg h (eq6504 r) rfl
  let h8 := neg h (eq6503 r) rfl
  let h9 := neg h (eq6501 r) rfl
  let h10 := neg h (eq6500 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 2 3 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_5_us r 0 h10)
    (cut0_3_5_us r 2 h9)
    (cut0_4_5_us r 3 h6)
    (cut0_5_z_us r 5 4 h14)
    (cut2_0_z_5s r 0 h8)
    (cut2_3_z_us r 0 2 h20)
    (cut2_4_z_us r 0 3 h17)
    (cut2_5_z_us r 0 4 h13)
    (cut3_0_z_5s r 2 h7)
    (cut3_2_z_us r 2 0 h23)
    (cut3_4_z_us r 2 3 h16)
    (cut3_5_z_us r 2 4 h12)
    (cut4_0_z_5s r 3 h5)
    (cut4_2_z_us r 3 0 h22)
    (cut4_3_z_us r 3 2 h19)
    (cut4_5_z_us r 3 4 h11)
    (cut5_0_z_us r 4 5 h24)
    (cut5_2_z_us r 4 0 h21)
    (cut5_3_z_us r 4 2 h18)
    (cut5_4_z_us r 4 3 h15)

theorem seed23050 (r : Model) : Yes (asgn r) (seeds 23050) :=
  moveClause r 23050 (sparseMask 0x3d016d0353037503a7045b047d04af0563057f05b10703072f0745075b0a5d0a6d0adf0b59307d307f3083308530bb30bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6538 r) rfl
  let h6 := neg h (eq6537 r) rfl
  let h7 := neg h (eq6510 r) rfl
  let h8 := neg h (eq6509 r) rfl
  let h9 := neg h (eq6507 r) rfl
  let h10 := neg h (eq6506 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 3 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h10)
    (cut0_3_6_us r 2 h9)
    (cut0_4_6_us r 3 h6)
    (cut0_6_z_us r 6 4 h14)
    (cut2_0_z_6s r 0 h8)
    (cut2_3_z_us r 0 2 h20)
    (cut2_4_z_us r 0 3 h17)
    (cut2_6_z_us r 0 4 h13)
    (cut3_0_z_6s r 2 h7)
    (cut3_2_z_us r 2 0 h23)
    (cut3_4_z_us r 2 3 h16)
    (cut3_6_z_us r 2 4 h12)
    (cut4_0_z_6s r 3 h5)
    (cut4_2_z_us r 3 0 h22)
    (cut4_3_z_us r 3 2 h19)
    (cut4_6_z_us r 3 4 h11)
    (cut6_0_z_us r 4 6 h24)
    (cut6_2_z_us r 4 0 h21)
    (cut6_3_z_us r 4 2 h18)
    (cut6_4_z_us r 4 3 h15)

theorem seed23051 (r : Model) : Yes (asgn r) (seeds 23051) :=
  moveClause r 23051 (sparseMask 0x47018f0353037503bd045b047d04c50563057f05c707cb07f30807081b0a5d0a6d0adf0b633089308b308f309130bf30c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6540 r) rfl
  let h6 := neg h (eq6539 r) rfl
  let h7 := neg h (eq6516 r) rfl
  let h8 := neg h (eq6515 r) rfl
  let h9 := neg h (eq6513 r) rfl
  let h10 := neg h (eq6512 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h10)
    (cut0_3_7_us r 2 h9)
    (cut0_4_7_us r 3 h6)
    (cut0_7_z_us r 7 4 h14)
    (cut2_0_z_7s r 0 h8)
    (cut2_3_z_us r 0 2 h20)
    (cut2_4_z_us r 0 3 h17)
    (cut2_7_z_us r 0 4 h13)
    (cut3_0_z_7s r 2 h7)
    (cut3_2_z_us r 2 0 h23)
    (cut3_4_z_us r 2 3 h16)
    (cut3_7_z_us r 2 4 h12)
    (cut4_0_z_7s r 3 h5)
    (cut4_2_z_us r 3 0 h22)
    (cut4_3_z_us r 3 2 h19)
    (cut4_7_z_us r 3 4 h11)
    (cut7_0_z_us r 4 7 h24)
    (cut7_2_z_us r 4 0 h21)
    (cut7_3_z_us r 4 2 h18)
    (cut7_4_z_us r 4 3 h15)

theorem seed23052 (r : Model) : Yes (asgn r) (seeds 23052) :=
  moveClause r 23052 (sparseMask 0x5101ab0353037503d1045b047d04d90563057f05db087d08a108b308c50a5d0a6d0adf0b6b30953097309b309d30c330c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6542 r) rfl
  let h6 := neg h (eq6541 r) rfl
  let h7 := neg h (eq6522 r) rfl
  let h8 := neg h (eq6521 r) rfl
  let h9 := neg h (eq6519 r) rfl
  let h10 := neg h (eq6518 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h10)
    (cut0_3_8_us r 2 h9)
    (cut0_4_8_us r 3 h6)
    (cut0_8_z_us r 8 4 h14)
    (cut2_0_z_8s r 0 h8)
    (cut2_3_z_us r 0 2 h20)
    (cut2_4_z_us r 0 3 h17)
    (cut2_8_z_us r 0 4 h13)
    (cut3_0_z_8s r 2 h7)
    (cut3_2_z_us r 2 0 h23)
    (cut3_4_z_us r 2 3 h16)
    (cut3_8_z_us r 2 4 h12)
    (cut4_0_z_8s r 3 h5)
    (cut4_2_z_us r 3 0 h22)
    (cut4_3_z_us r 3 2 h19)
    (cut4_8_z_us r 3 4 h11)
    (cut8_0_z_us r 4 8 h24)
    (cut8_2_z_us r 4 0 h21)
    (cut8_3_z_us r 4 2 h18)
    (cut8_4_z_us r 4 3 h15)

theorem seed23053 (r : Model) : Yes (asgn r) (seeds 23053) :=
  moveClause r 23053 (sparseMask 0x5b01c00353037503e2045b047d04ea0563057f05ec0913092f093d094b0a5d0a6d0adf0b7130a130a330a730a930c730c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6544 r) rfl
  let h6 := neg h (eq6543 r) rfl
  let h7 := neg h (eq6528 r) rfl
  let h8 := neg h (eq6527 r) rfl
  let h9 := neg h (eq6525 r) rfl
  let h10 := neg h (eq6524 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 2 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h10)
    (cut0_3_9_us r 2 h9)
    (cut0_4_9_us r 3 h6)
    (cut0_9_z_us r 9 4 h14)
    (cut2_0_z_9s r 0 h8)
    (cut2_3_z_us r 0 2 h18)
    (cut2_4_z_us r 0 3 h16)
    (cut2_9_z_us r 0 4 h13)
    (cut3_0_z_9s r 2 h7)
    (cut3_2_z_us r 2 0 h20)
    (cut3_4_z_us r 2 3 h15)
    (cut3_9_z_us r 2 4 h12)
    (cut4_0_z_9s r 3 h5)
    (cut4_2_z_us r 3 0 h19)
    (cut4_3_z_us r 3 2 h17)
    (cut4_9_z_us r 3 4 h11)
    (cut9_0_z_up r 4 9 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_3_z_up r 4 2 h23)
    (cut9_4_z_up r 4 3 h24)

theorem seed23054 (r : Model) : Yes (asgn r) (seeds 23054) :=
  moveClause r 23054 (sparseMask 0x6503530375045b047d0563057f0985099d09a909b50a5d0a6d0adf0b7530ad30af30b330b530cb30cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6546 r) rfl
  let h6 := neg h (eq6545 r) rfl
  let h7 := neg h (eq6534 r) rfl
  let h8 := neg h (eq6533 r) rfl
  let h9 := neg h (eq6531 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h10)
    (cut0_3_10_us r 2 h9)
    (cut0_4_10_us r 3 h6)
    (cut0_10_z_us r 10 4 h14)
    (cut2_0_z_10s r 0 h8)
    (cut2_3_z_us r 0 2 h18)
    (cut2_4_z_us r 0 3 h16)
    (cut2_10_z_us r 0 4 h13)
    (cut3_0_z_10s r 2 h7)
    (cut3_2_z_us r 2 0 h20)
    (cut3_4_z_us r 2 3 h15)
    (cut3_10_z_us r 2 4 h12)
    (cut4_0_z_10s r 3 h5)
    (cut4_2_z_us r 3 0 h19)
    (cut4_3_z_us r 3 2 h17)
    (cut4_10_z_us r 3 4 h11)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_3_z_up r 4 2)
    (cut10_4_z_up r 4 3)

theorem seed23055 (r : Model) : Yes (asgn r) (seeds 23055) :=
  moveClause r 23055 (sparseMask 0x3d016d0353038f03a7045b049704af0655066d069b06e7076f0a5d0a6d0aed307d307f3083308530df30e130e530e73233) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6725 r) rfl
  let h6 := neg h (eq6559 r) rfl
  let h7 := neg h (eq6558 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6510 r) rfl
  let h11 := neg h (eq6509 r) rfl
  let h12 := neg h (eq6507 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h13)
    (cut0_3_6_us r 2 h12)
    (cut0_5_6_us r 3 h9)
    (cut0_6_z_5s r 6 h8)
    (cut2_0_z_6s r 0 h11)
    (cut2_3_z_us r 0 2 h20)
    (cut2_5_z_us r 0 3 h17)
    (cut2_6_z_5s r 0 h7)
    (cut3_0_z_6s r 2 h10)
    (cut3_2_z_us r 2 0 h23)
    (cut3_5_z_us r 2 3 h16)
    (cut3_6_z_5s r 2 h5)
    (cut5_0_z_6s r 3 h6)
    (cut5_2_z_us r 3 0 h22)
    (cut5_3_z_us r 3 2 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_2_z_us r 5 0 h21)
    (cut6_3_z_us r 5 2 h18)
    (cut6_5_z_us r 5 3 h15)

theorem seed23056 (r : Model) : Yes (asgn r) (seeds 23056) :=
  moveClause r 23056 (sparseMask 0x47018f0353038f03bd045b049704c50655066d06af07b1082d0a5d0a6d0aed3089308b308f309130e930eb30ef30f13235) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6726 r) rfl
  let h6 := neg h (eq6564 r) rfl
  let h7 := neg h (eq6563 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6515 r) rfl
  let h12 := neg h (eq6513 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_3_7_us r 2 h12)
    (cut0_5_7_us r 3 h9)
    (cut0_7_z_5s r 7 h8)
    (cut2_0_z_7s r 0 h11)
    (cut2_3_z_us r 0 2 h20)
    (cut2_5_z_us r 0 3 h17)
    (cut2_7_z_5s r 0 h7)
    (cut3_0_z_7s r 2 h10)
    (cut3_2_z_us r 2 0 h23)
    (cut3_5_z_us r 2 3 h16)
    (cut3_7_z_5s r 2 h5)
    (cut5_0_z_7s r 3 h6)
    (cut5_2_z_us r 3 0 h22)
    (cut5_3_z_us r 3 2 h19)
    (cut5_7_z_us r 3 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_2_z_us r 5 0 h21)
    (cut7_3_z_us r 5 2 h18)
    (cut7_5_z_us r 5 3 h15)

theorem seed23057 (r : Model) : Yes (asgn r) (seeds 23057) :=
  moveClause r 23057 (sparseMask 0x5101ab0353038f03d1045b049704d90655066d06c1086508d50a5d0a6d0aed30953097309b309d30f330f530f930fb3237) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6727 r) rfl
  let h6 := neg h (eq6569 r) rfl
  let h7 := neg h (eq6568 r) rfl
  let h8 := neg h (eq6566 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_3_8_us r 2 h12)
    (cut0_5_8_us r 3 h9)
    (cut0_8_z_5s r 8 h8)
    (cut2_0_z_8s r 0 h11)
    (cut2_3_z_us r 0 2 h20)
    (cut2_5_z_us r 0 3 h17)
    (cut2_8_z_5s r 0 h7)
    (cut3_0_z_8s r 2 h10)
    (cut3_2_z_us r 2 0 h23)
    (cut3_5_z_us r 2 3 h16)
    (cut3_8_z_5s r 2 h5)
    (cut5_0_z_8s r 3 h6)
    (cut5_2_z_us r 3 0 h22)
    (cut5_3_z_us r 3 2 h19)
    (cut5_8_z_us r 3 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_2_z_us r 5 0 h21)
    (cut8_3_z_us r 5 2 h18)
    (cut8_5_z_us r 5 3 h15)

theorem seed23058 (r : Model) : Yes (asgn r) (seeds 23058) :=
  moveClause r 23058 (sparseMask 0x5b01c00353038f03e2045b049704ea0655066d06d008fd09570a5d0a6d0aed30a130a330a730a930fd30ff310331053239) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6728 r) rfl
  let h6 := neg h (eq6574 r) rfl
  let h7 := neg h (eq6573 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_3_9_us r 2 h12)
    (cut0_5_9_us r 3 h9)
    (cut0_9_z_5s r 9 h8)
    (cut2_0_z_9s r 0 h11)
    (cut2_3_z_us r 0 2 h18)
    (cut2_5_z_us r 0 3 h16)
    (cut2_9_z_5s r 0 h7)
    (cut3_0_z_9s r 2 h10)
    (cut3_2_z_us r 2 0 h20)
    (cut3_5_z_us r 2 3 h15)
    (cut3_9_z_5s r 2 h5)
    (cut5_0_z_9s r 3 h6)
    (cut5_2_z_us r 3 0 h19)
    (cut5_3_z_us r 3 2 h17)
    (cut5_9_z_us r 3 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_3_z_up r 5 2 h23)
    (cut9_5_z_up r 5 3 h24)

theorem seed23059 (r : Model) : Yes (asgn r) (seeds 23059) :=
  moveClause r 23059 (sparseMask 0x650353038f045b04970655066d097109bf0a5d0a6d0aed30ad30af30b330b531073109310d310f323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6579 r) rfl
  let h7 := neg h (eq6578 r) rfl
  let h8 := neg h (eq6576 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_3_10_us r 2 h12)
    (cut0_5_10_us r 3 h9)
    (cut0_10_z_5s r 10 h8)
    (cut2_0_z_10s r 0 h11)
    (cut2_3_z_us r 0 2 h18)
    (cut2_5_z_us r 0 3 h16)
    (cut2_10_z_5s r 0 h7)
    (cut3_0_z_10s r 2 h10)
    (cut3_2_z_us r 2 0 h20)
    (cut3_5_z_us r 2 3 h15)
    (cut3_10_z_5s r 2 h5)
    (cut5_0_z_10s r 3 h6)
    (cut5_2_z_us r 3 0 h19)
    (cut5_3_z_us r 3 2 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)

theorem seed23060 (r : Model) : Yes (asgn r) (seeds 23060) :=
  moveClause r 23060 (sparseMask 0xa300dd016d0315035303a70423045b04af050f05b10703072f0745075b09fd0a5d0a6d0af930bb30bd311b311f32413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6587 r) rfl
  let h8 := neg h (eq6585 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_3_z_us r 4 2 h18)
    (cut0_6_z_us r 4 3 h14)
    (cut0_4_z_6s r 4 h10)
    (cut2_0_z_us r 0 4 h24)
    (cut2_3_z_us r 0 2 h17)
    (cut2_6_z_us r 0 3 h13)
    (cut2_4_z_6s r 0 h8)
    (cut3_0_z_us r 2 4 h23)
    (cut3_2_z_us r 2 0 h20)
    (cut3_6_z_us r 2 3 h12)
    (cut3_4_z_6s r 2 h6)
    (cut6_0_z_us r 3 4 h22)
    (cut6_2_z_us r 3 0 h19)
    (cut6_3_z_us r 3 2 h16)
    (cut6_4_z_us r 3 6 h15)
    (cut4_0_6_us r 4 h9)
    (cut4_2_6_us r 0 h7)
    (cut4_3_6_us r 2 h5)
    (cut4_6_z_us r 6 3 h11)

theorem seed23061 (r : Model) : Yes (asgn r) (seeds 23061) :=
  moveClause r 23061 (sparseMask 0x47018f035303a703bd045b04af04c5072f0745078107b5083d0a5d0a6d0af93089308b308f30913129312b312f31313249) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6736 r) rfl
  let h6 := neg h (eq6596 r) rfl
  let h7 := neg h (eq6595 r) rfl
  let h8 := neg h (eq6593 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6515 r) rfl
  let h12 := neg h (eq6513 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 3 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_3_7_us r 2 h12)
    (cut0_6_7_us r 3 h9)
    (cut0_7_z_6s r 7 h8)
    (cut2_0_z_7s r 0 h11)
    (cut2_3_z_us r 0 2 h20)
    (cut2_6_z_us r 0 3 h17)
    (cut2_7_z_6s r 0 h7)
    (cut3_0_z_7s r 2 h10)
    (cut3_2_z_us r 2 0 h23)
    (cut3_6_z_us r 2 3 h16)
    (cut3_7_z_6s r 2 h5)
    (cut6_0_z_7s r 3 h6)
    (cut6_2_z_us r 3 0 h22)
    (cut6_3_z_us r 3 2 h19)
    (cut6_7_z_us r 3 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_2_z_us r 6 0 h21)
    (cut7_3_z_us r 6 2 h18)
    (cut7_6_z_us r 6 3 h15)

theorem seed23062 (r : Model) : Yes (asgn r) (seeds 23062) :=
  moveClause r 23062 (sparseMask 0x5b01c0035303a703e2045b04af04ea072f0745079e090109610a5d0a6d0af930a130a330a730a9313d313f31433145324d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6738 r) rfl
  let h6 := neg h (eq6606 r) rfl
  let h7 := neg h (eq6605 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 3 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_3_9_us r 2 h12)
    (cut0_6_9_us r 3 h9)
    (cut0_9_z_6s r 9 h8)
    (cut2_0_z_9s r 0 h11)
    (cut2_3_z_us r 0 2 h18)
    (cut2_6_z_us r 0 3 h16)
    (cut2_9_z_6s r 0 h7)
    (cut3_0_z_9s r 2 h10)
    (cut3_2_z_us r 2 0 h20)
    (cut3_6_z_us r 2 3 h15)
    (cut3_9_z_6s r 2 h5)
    (cut6_0_z_9s r 3 h6)
    (cut6_2_z_us r 3 0 h19)
    (cut6_3_z_us r 3 2 h17)
    (cut6_9_z_us r 3 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_3_z_up r 6 2 h23)
    (cut9_6_z_up r 6 3 h24)

theorem seed23063 (r : Model) : Yes (asgn r) (seeds 23063) :=
  moveClause r 23063 (sparseMask 0x65035303a7045b04af072f0745097509c70a5d0a6d0af930ad30af30b330b531473149314d314f324f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6739 r) rfl
  let h6 := neg h (eq6611 r) rfl
  let h7 := neg h (eq6610 r) rfl
  let h8 := neg h (eq6608 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_3_10_us r 2 h12)
    (cut0_6_10_us r 3 h9)
    (cut0_10_z_6s r 10 h8)
    (cut2_0_z_10s r 0 h11)
    (cut2_3_z_us r 0 2 h18)
    (cut2_6_z_us r 0 3 h16)
    (cut2_10_z_6s r 0 h7)
    (cut3_0_z_10s r 2 h10)
    (cut3_2_z_us r 2 0 h20)
    (cut3_6_z_us r 2 3 h15)
    (cut3_10_z_6s r 2 h5)
    (cut6_0_z_10s r 3 h6)
    (cut6_2_z_us r 3 0 h19)
    (cut6_3_z_us r 3 2 h17)
    (cut6_10_z_us r 3 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_3_z_up r 6 2)
    (cut10_6_z_up r 6 3)

theorem seed23064 (r : Model) : Yes (asgn r) (seeds 23064) :=
  moveClause r 23064 (sparseMask 0x33018f035303bd045b04c5060f06af07f30807082d0a5d0a6d0b03307130733077307930e930eb30f1316331673259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6503 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 3 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_3_5_us r 2 h14)
    (cut0_7_5_us r 3 h10)
    (cut0_5_z_7s r 5 h11)
    (cut2_0_z_5s r 0 h13)
    (cut2_3_z_us r 0 2 h21)
    (cut2_7_z_us r 0 3 h18)
    (cut2_5_z_7s r 0 h8)
    (cut3_0_z_5s r 2 h12)
    (cut3_2_z_us r 2 0 h23)
    (cut3_7_z_us r 2 3 h17)
    (cut3_5_z_7s r 2 h6)
    (cut7_0_z_us r 3 5 h24)
    (cut7_2_z_us r 3 0 h22)
    (cut7_3_z_us r 3 2 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_2_7_us r 0 h7)
    (cut5_3_7_us r 2 h5)
    (cut5_7_z_us r 7 3 h16)

theorem seed23065 (r : Model) : Yes (asgn r) (seeds 23065) :=
  moveClause r 23065 (sparseMask 0x5b01c0035303bd03e2045b04c504ea07f308070856090509690a5d0a6d0b0330a130a330a730a9317b317d318131833263) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6749 r) rfl
  let h6 := neg h (eq6637 r) rfl
  let h7 := neg h (eq6636 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_3_9_us r 2 h12)
    (cut0_7_9_us r 3 h9)
    (cut0_9_z_7s r 9 h8)
    (cut2_0_z_9s r 0 h11)
    (cut2_3_z_us r 0 2 h18)
    (cut2_7_z_us r 0 3 h16)
    (cut2_9_z_7s r 0 h7)
    (cut3_0_z_9s r 2 h10)
    (cut3_2_z_us r 2 0 h20)
    (cut3_7_z_us r 2 3 h15)
    (cut3_9_z_7s r 2 h5)
    (cut7_0_z_9s r 3 h6)
    (cut7_2_z_us r 3 0 h19)
    (cut7_3_z_us r 3 2 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_2_z_up r 7 0 h22)
    (cut9_3_z_up r 7 2 h23)
    (cut9_7_z_up r 7 3 h24)

theorem seed23066 (r : Model) : Yes (asgn r) (seeds 23066) :=
  moveClause r 23066 (sparseMask 0x3301ab035303d1045b04d9061506c108a108b308d50a5d0a6d0b0b307130733077307930f330f530fb31a131a5326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6503 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 3 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_3_5_us r 2 h14)
    (cut0_8_5_us r 3 h10)
    (cut0_5_z_8s r 5 h11)
    (cut2_0_z_5s r 0 h13)
    (cut2_3_z_us r 0 2 h21)
    (cut2_8_z_us r 0 3 h18)
    (cut2_5_z_8s r 0 h8)
    (cut3_0_z_5s r 2 h12)
    (cut3_2_z_us r 2 0 h23)
    (cut3_8_z_us r 2 3 h17)
    (cut3_5_z_8s r 2 h6)
    (cut8_0_z_us r 3 5 h24)
    (cut8_2_z_us r 3 0 h22)
    (cut8_3_z_us r 3 2 h20)
    (cut8_5_z_us r 3 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_2_8_us r 0 h7)
    (cut5_3_8_us r 2 h5)
    (cut5_8_z_us r 8 3 h16)

theorem seed23067 (r : Model) : Yes (asgn r) (seeds 23067) :=
  moveClause r 23067 (sparseMask 0x6501a6035303d1045b04d908a108b3097d09d00a5d0a6d0b0b30ad30af30b330b531bf31c131c5327d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6762 r) rfl
  let h6 := neg h (eq6670 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq427 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_3_10_us r 2 h11)
    (cut0_8_10_us r 3 h8)
    (cut0_10_z_8s r 10 h7)
    (cut2_0_z_10s r 0 h10)
    (cut2_3_z_us r 0 2 h16)
    (cut2_8_z_us r 0 3 h14)
    (cut2_10_z_8s r 0 h6)
    (cut3_0_z_10s r 2 h9)
    (cut3_2_z_us r 2 0 h18)
    (cut3_8_z_us r 2 3 h13)
    (cut3_10_z_8s r 2 h5)
    (cut8_0_z_10p r 3 h19)
    (cut8_2_z_us r 3 0 h17)
    (cut8_3_z_us r 3 2 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)

theorem seed23068 (r : Model) : Yes (asgn r) (seeds 23068) :=
  moveClause r 23068 (sparseMask 0x3301c0035303e2045b04ea061b06d0092f093d09570a5d0a6d0b11307130733077307930fd30ff310531d931dd32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6503 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_3_5_us r 2 h14)
    (cut0_9_5_us r 3 h10)
    (cut0_5_z_9s r 5 h11)
    (cut2_0_z_5s r 0 h13)
    (cut2_3_z_us r 0 2 h19)
    (cut2_9_z_us r 0 3 h18)
    (cut2_5_z_9s r 0 h8)
    (cut3_0_z_5s r 2 h12)
    (cut3_2_z_us r 2 0 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_5_z_9s r 2 h6)
    (cut9_0_z_up r 3 5 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_3_z_up r 3 2 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_2_9_us r 0 h7)
    (cut5_3_9_us r 2 h5)
    (cut5_9_z_us r 9 3 h16)

theorem seed23069 (r : Model) : Yes (asgn r) (seeds 23069) :=
  moveClause r 23069 (sparseMask 0x3d01c0035303e2045b04ea06f9079e092f093d09610a5d0a6d0b11307d307f30833085313d313f314531e131e5328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6686 r) rfl
  let h8 := neg h (eq6684 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6509 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 3 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_3_6_us r 2 h14)
    (cut0_9_6_us r 3 h10)
    (cut0_6_z_9s r 6 h11)
    (cut2_0_z_6s r 0 h13)
    (cut2_3_z_us r 0 2 h19)
    (cut2_9_z_us r 0 3 h18)
    (cut2_6_z_9s r 0 h8)
    (cut3_0_z_6s r 2 h12)
    (cut3_2_z_us r 2 0 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_6_z_9s r 2 h6)
    (cut9_0_z_up r 3 6 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_3_z_up r 3 2 h23)
    (cut9_6_z_up r 3 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_2_9_us r 0 h7)
    (cut6_3_9_us r 2 h5)
    (cut6_9_z_us r 9 3 h16)

theorem seed23070 (r : Model) : Yes (asgn r) (seeds 23070) :=
  moveClause r 23070 (sparseMask 0x4701c0035303e2045b04ea07c10856092f093d09690a5d0a6d0b113089308b308f3091317b317d318331e931ed328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6515 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_3_7_us r 2 h14)
    (cut0_9_7_us r 3 h10)
    (cut0_7_z_9s r 7 h11)
    (cut2_0_z_7s r 0 h13)
    (cut2_3_z_us r 0 2 h19)
    (cut2_9_z_us r 0 3 h18)
    (cut2_7_z_9s r 0 h8)
    (cut3_0_z_7s r 2 h12)
    (cut3_2_z_us r 2 0 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_7_z_9s r 2 h6)
    (cut9_0_z_up r 3 7 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_3_z_up r 3 2 h23)
    (cut9_7_z_up r 3 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_2_9_us r 0 h7)
    (cut7_3_9_us r 2 h5)
    (cut7_9_z_us r 9 3 h16)

theorem seed23071 (r : Model) : Yes (asgn r) (seeds 23071) :=
  moveClause r 23071 (sparseMask 0xa300dd031503530423045b05270985099d09a909b509fd0a5d0a6d0b1530cb30cd32053209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h18)
    (cut0_3_z_us r 4 2 h16)
    (cut0_10_z_us r 4 3 h14)
    (cut0_4_z_10s r 4 h10)
    (cut2_0_z_us r 0 4 h20)
    (cut2_3_z_us r 0 2 h15)
    (cut2_10_z_us r 0 3 h13)
    (cut2_4_z_10s r 0 h8)
    (cut3_0_z_us r 2 4 h19)
    (cut3_2_z_us r 2 0 h17)
    (cut3_10_z_us r 2 3 h12)
    (cut3_4_z_10s r 2 h6)
    (cut10_0_z_up r 3 4)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut4_0_10_us r 4 h9)
    (cut4_2_10_us r 0 h7)
    (cut4_3_10_us r 2 h5)
    (cut4_10_z_us r 10 3 h11)

theorem seed23072 (r : Model) : Yes (asgn r) (seeds 23072) :=
  moveClause r 23072 (sparseMask 0x330353045b0621099d09a909bf0a5d0a6d0b15307130733077307931073109310f320d3211329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6503 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_3_5_us r 2 h14)
    (cut0_10_5_us r 3 h10)
    (cut0_5_z_10s r 5 h11)
    (cut2_0_z_5s r 0 h13)
    (cut2_3_z_us r 0 2 h19)
    (cut2_10_z_us r 0 3 h18)
    (cut2_5_z_10s r 0 h8)
    (cut3_0_z_5s r 2 h12)
    (cut3_2_z_us r 2 0 h20)
    (cut3_10_z_us r 2 3 h17)
    (cut3_5_z_10s r 2 h6)
    (cut10_0_z_up r 3 5)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut5_0_10_us r 5 h9)
    (cut5_2_10_us r 0 h7)
    (cut5_3_10_us r 2 h5)
    (cut5_10_z_us r 10 3 h16)

theorem seed23073 (r : Model) : Yes (asgn r) (seeds 23073) :=
  moveClause r 23073 (sparseMask 0x3d0353045b06ff099d09a909c70a5d0a6d0b15307d307f3083308531473149314f3215321932a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6509 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_3_6_us r 2 h14)
    (cut0_10_6_us r 3 h10)
    (cut0_6_z_10s r 6 h11)
    (cut2_0_z_6s r 0 h13)
    (cut2_3_z_us r 0 2 h19)
    (cut2_10_z_us r 0 3 h18)
    (cut2_6_z_10s r 0 h8)
    (cut3_0_z_6s r 2 h12)
    (cut3_2_z_us r 2 0 h20)
    (cut3_10_z_us r 2 3 h17)
    (cut3_6_z_10s r 2 h6)
    (cut10_0_z_up r 3 6)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut6_0_10_us r 6 h9)
    (cut6_2_10_us r 0 h7)
    (cut6_3_10_us r 2 h5)
    (cut6_10_z_us r 10 3 h16)

theorem seed23074 (r : Model) : Yes (asgn r) (seeds 23074) :=
  moveClause r 23074 (sparseMask 0x5b0353045b090f099d09a90a5d0a6d0b1530a130a330a730a931f331f5322932ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_3_9_us r 2 h11)
    (cut0_10_9_us r 3 h7)
    (cut0_9_z_10s r 9 h8)
    (cut2_0_z_9s r 0 h10)
    (cut2_3_z_us r 0 2 h15)
    (cut2_10_z_us r 0 3 h14)
    (cut2_9_z_10s r 0 h6)
    (cut3_0_z_9s r 2 h9)
    (cut3_2_z_us r 2 0 h16)
    (cut3_10_z_us r 2 3 h13)
    (cut3_9_z_10s r 2 h5)
    (cut10_0_z_up r 3 9)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)

theorem seed23075 (r : Model) : Yes (asgn r) (seeds 23075) :=
  moveClause r 23075 (sparseMask 0x6900a300dd0117020102230245026703150331035303750423043f045b047d052b05470563057f0a4f0a5d0a7d0ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq705 r) rfl
  let h6 := neg h (eq691 r) rfl
  let h7 := neg h (eq677 r) rfl
  let h8 := neg h (eq663 r) rfl
  let h9 := neg h (eq576 r) rfl
  let h10 := neg h (eq559 r) rfl
  let h11 := neg h (eq545 r) rfl
  let h12 := neg h (eq531 r) rfl
  let h13 := neg h (eq444 r) rfl
  let h14 := neg h (eq427 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := neg h (eq275 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq141 r) rfl
  let h22 := neg h (eq112 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_4_z_us r 1 2 h8)
    (cut0_3_z_us r 1 4 h12)
    (cut0_1_z_us r 1 3 h20)
    (cut2_0_z_us r 0 1 h23)
    (cut2_4_z_us r 0 2 h6)
    (cut2_3_z_us r 0 4 h10)
    (cut2_1_z_us r 0 3 h19)
    (cut4_0_z_us r 2 1 h21)
    (cut4_2_z_us r 2 0 h13)
    (cut4_3_z_us r 2 4 h9)
    (cut4_1_z_us r 2 3 h17)
    (cut3_0_z_us r 4 1 h22)
    (cut3_2_z_us r 4 0 h14)
    (cut3_4_z_us r 4 2 h5)
    (cut3_1_z_us r 4 3 h18)
    (cut1_0_z_us r 3 1 h24)
    (cut1_2_z_us r 3 0 h15)
    (cut1_4_z_us r 3 2 h7)
    (cut1_3_z_us r 3 4 h11)

theorem seed23076 (r : Model) : Yes (asgn r) (seeds 23076) :=
  moveClause r 23076 (sparseMask 0x33014503530375038f045b047d04970563057f059906250655066d06850a5d0a7d0aed0b41307130733077307930b730b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6536 r) rfl
  let h6 := neg h (eq6535 r) rfl
  let h7 := neg h (eq6504 r) rfl
  let h8 := neg h (eq6503 r) rfl
  let h9 := neg h (eq6501 r) rfl
  let h10 := neg h (eq6500 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 2 4 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_5_us r 0 h10)
    (cut0_4_5_us r 2 h6)
    (cut0_3_5_us r 4 h9)
    (cut0_5_z_us r 5 3 h14)
    (cut2_0_z_5s r 0 h8)
    (cut2_4_z_us r 0 2 h17)
    (cut2_3_z_us r 0 4 h20)
    (cut2_5_z_us r 0 3 h13)
    (cut4_0_z_5s r 2 h5)
    (cut4_2_z_us r 2 0 h22)
    (cut4_3_z_us r 2 4 h19)
    (cut4_5_z_us r 2 3 h11)
    (cut3_0_z_5s r 4 h7)
    (cut3_2_z_us r 4 0 h23)
    (cut3_4_z_us r 4 2 h16)
    (cut3_5_z_us r 4 3 h12)
    (cut5_0_z_us r 3 5 h24)
    (cut5_2_z_us r 3 0 h21)
    (cut5_4_z_us r 3 2 h15)
    (cut5_3_z_us r 3 4 h18)

theorem seed23077 (r : Model) : Yes (asgn r) (seeds 23077) :=
  moveClause r 23077 (sparseMask 0x3d016d0353037503a7045b047d04af0563057f05b10703072f0745075b0a5d0a7d0af90b41307d307f3083308530bb30bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6538 r) rfl
  let h6 := neg h (eq6537 r) rfl
  let h7 := neg h (eq6510 r) rfl
  let h8 := neg h (eq6509 r) rfl
  let h9 := neg h (eq6507 r) rfl
  let h10 := neg h (eq6506 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 4 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h10)
    (cut0_4_6_us r 2 h6)
    (cut0_3_6_us r 4 h9)
    (cut0_6_z_us r 6 3 h14)
    (cut2_0_z_6s r 0 h8)
    (cut2_4_z_us r 0 2 h17)
    (cut2_3_z_us r 0 4 h20)
    (cut2_6_z_us r 0 3 h13)
    (cut4_0_z_6s r 2 h5)
    (cut4_2_z_us r 2 0 h22)
    (cut4_3_z_us r 2 4 h19)
    (cut4_6_z_us r 2 3 h11)
    (cut3_0_z_6s r 4 h7)
    (cut3_2_z_us r 4 0 h23)
    (cut3_4_z_us r 4 2 h16)
    (cut3_6_z_us r 4 3 h12)
    (cut6_0_z_us r 3 6 h24)
    (cut6_2_z_us r 3 0 h21)
    (cut6_4_z_us r 3 2 h15)
    (cut6_3_z_us r 3 4 h18)

theorem seed23078 (r : Model) : Yes (asgn r) (seeds 23078) :=
  moveClause r 23078 (sparseMask 0x47018f0353037503bd045b047d04c50563057f05c707cb07f30807081b0a5d0a7d0b030b413089308b308f309130bf30c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6540 r) rfl
  let h6 := neg h (eq6539 r) rfl
  let h7 := neg h (eq6516 r) rfl
  let h8 := neg h (eq6515 r) rfl
  let h9 := neg h (eq6513 r) rfl
  let h10 := neg h (eq6512 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 4 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h10)
    (cut0_4_7_us r 2 h6)
    (cut0_3_7_us r 4 h9)
    (cut0_7_z_us r 7 3 h14)
    (cut2_0_z_7s r 0 h8)
    (cut2_4_z_us r 0 2 h17)
    (cut2_3_z_us r 0 4 h20)
    (cut2_7_z_us r 0 3 h13)
    (cut4_0_z_7s r 2 h5)
    (cut4_2_z_us r 2 0 h22)
    (cut4_3_z_us r 2 4 h19)
    (cut4_7_z_us r 2 3 h11)
    (cut3_0_z_7s r 4 h7)
    (cut3_2_z_us r 4 0 h23)
    (cut3_4_z_us r 4 2 h16)
    (cut3_7_z_us r 4 3 h12)
    (cut7_0_z_us r 3 7 h24)
    (cut7_2_z_us r 3 0 h21)
    (cut7_4_z_us r 3 2 h15)
    (cut7_3_z_us r 3 4 h18)

theorem seed23079 (r : Model) : Yes (asgn r) (seeds 23079) :=
  moveClause r 23079 (sparseMask 0x5101ab0353037503d1045b047d04d90563057f05db087d08a108b308c50a5d0a7d0b0b0b4130953097309b309d30c330c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6542 r) rfl
  let h6 := neg h (eq6541 r) rfl
  let h7 := neg h (eq6522 r) rfl
  let h8 := neg h (eq6521 r) rfl
  let h9 := neg h (eq6519 r) rfl
  let h10 := neg h (eq6518 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 4 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h10)
    (cut0_4_8_us r 2 h6)
    (cut0_3_8_us r 4 h9)
    (cut0_8_z_us r 8 3 h14)
    (cut2_0_z_8s r 0 h8)
    (cut2_4_z_us r 0 2 h17)
    (cut2_3_z_us r 0 4 h20)
    (cut2_8_z_us r 0 3 h13)
    (cut4_0_z_8s r 2 h5)
    (cut4_2_z_us r 2 0 h22)
    (cut4_3_z_us r 2 4 h19)
    (cut4_8_z_us r 2 3 h11)
    (cut3_0_z_8s r 4 h7)
    (cut3_2_z_us r 4 0 h23)
    (cut3_4_z_us r 4 2 h16)
    (cut3_8_z_us r 4 3 h12)
    (cut8_0_z_us r 3 8 h24)
    (cut8_2_z_us r 3 0 h21)
    (cut8_4_z_us r 3 2 h15)
    (cut8_3_z_us r 3 4 h18)

theorem seed23080 (r : Model) : Yes (asgn r) (seeds 23080) :=
  moveClause r 23080 (sparseMask 0x5b01c00353037503e2045b047d04ea0563057f05ec0913092f093d094b0a5d0a7d0b110b4130a130a330a730a930c730c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6544 r) rfl
  let h6 := neg h (eq6543 r) rfl
  let h7 := neg h (eq6528 r) rfl
  let h8 := neg h (eq6527 r) rfl
  let h9 := neg h (eq6525 r) rfl
  let h10 := neg h (eq6524 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 2 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h10)
    (cut0_4_9_us r 2 h6)
    (cut0_3_9_us r 4 h9)
    (cut0_9_z_us r 9 3 h14)
    (cut2_0_z_9s r 0 h8)
    (cut2_4_z_us r 0 2 h16)
    (cut2_3_z_us r 0 4 h18)
    (cut2_9_z_us r 0 3 h13)
    (cut4_0_z_9s r 2 h5)
    (cut4_2_z_us r 2 0 h19)
    (cut4_3_z_us r 2 4 h17)
    (cut4_9_z_us r 2 3 h11)
    (cut3_0_z_9s r 4 h7)
    (cut3_2_z_us r 4 0 h20)
    (cut3_4_z_us r 4 2 h15)
    (cut3_9_z_us r 4 3 h12)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_4_z_up r 3 2 h24)
    (cut9_3_z_up r 3 4 h23)

theorem seed23081 (r : Model) : Yes (asgn r) (seeds 23081) :=
  moveClause r 23081 (sparseMask 0x6503530375045b047d0563057f0985099d09a909b50a5d0a7d0b150b4130ad30af30b330b530cb30cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6546 r) rfl
  let h6 := neg h (eq6545 r) rfl
  let h7 := neg h (eq6534 r) rfl
  let h8 := neg h (eq6533 r) rfl
  let h9 := neg h (eq6531 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 2 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h10)
    (cut0_4_10_us r 2 h6)
    (cut0_3_10_us r 4 h9)
    (cut0_10_z_us r 10 3 h14)
    (cut2_0_z_10s r 0 h8)
    (cut2_4_z_us r 0 2 h16)
    (cut2_3_z_us r 0 4 h18)
    (cut2_10_z_us r 0 3 h13)
    (cut4_0_z_10s r 2 h5)
    (cut4_2_z_us r 2 0 h19)
    (cut4_3_z_us r 2 4 h17)
    (cut4_10_z_us r 2 3 h11)
    (cut3_0_z_10s r 4 h7)
    (cut3_2_z_us r 4 0 h20)
    (cut3_4_z_us r 4 2 h15)
    (cut3_10_z_us r 4 3 h12)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_4_z_up r 3 2)
    (cut10_3_z_up r 3 4)

theorem seed23082 (r : Model) : Yes (asgn r) (seeds 23082) :=
  moveClause r 23082 (sparseMask 0xa30117014501df028103150375038f052b056305990625063d065506850a4f0a5d0a7d0b4d306f307530d730db322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6553 r) rfl
  let h8 := neg h (eq6551 r) rfl
  let h9 := neg h (eq6502 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_4_z_us r 1 2 h17)
    (cut0_5_z_us r 1 4 h14)
    (cut0_1_z_5s r 1 h10)
    (cut2_0_z_us r 0 1 h24)
    (cut2_4_z_us r 0 2 h16)
    (cut2_5_z_us r 0 4 h12)
    (cut2_1_z_5s r 0 h5)
    (cut4_0_z_us r 2 1 h23)
    (cut4_2_z_us r 2 0 h19)
    (cut4_5_z_us r 2 4 h11)
    (cut4_1_z_5s r 2 h7)
    (cut5_0_z_us r 4 1 h22)
    (cut5_2_z_us r 4 0 h18)
    (cut5_4_z_us r 4 2 h15)
    (cut5_1_z_us r 4 5 h21)
    (cut1_0_5_us r 1 h9)
    (cut1_2_5_us r 0 h6)
    (cut1_4_5_us r 2 h8)
    (cut1_5_z_us r 5 4 h13)

theorem seed23083 (r : Model) : Yes (asgn r) (seeds 23083) :=
  moveClause r 23083 (sparseMask 0xa30117014503150375038f04010497052b0563059906250655066d068509e90a5d0a7d0b4d3073307930d130d5322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6550 r) rfl
  let h8 := neg h (eq6548 r) rfl
  let h9 := neg h (eq6504 r) rfl
  let h10 := neg h (eq6501 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_4_z_us r 3 2 h17)
    (cut0_5_z_us r 3 4 h14)
    (cut0_3_z_5s r 3 h10)
    (cut2_0_z_us r 0 3 h24)
    (cut2_4_z_us r 0 2 h16)
    (cut2_5_z_us r 0 4 h13)
    (cut2_3_z_5s r 0 h8)
    (cut4_0_z_us r 2 3 h23)
    (cut4_2_z_us r 2 0 h20)
    (cut4_5_z_us r 2 4 h11)
    (cut4_3_z_5s r 2 h5)
    (cut5_0_z_us r 4 3 h22)
    (cut5_2_z_us r 4 0 h19)
    (cut5_4_z_us r 4 2 h15)
    (cut5_3_z_us r 4 5 h18)
    (cut3_0_5_us r 3 h9)
    (cut3_2_5_us r 0 h7)
    (cut3_4_5_us r 2 h6)
    (cut3_5_z_us r 5 4 h12)

theorem seed23084 (r : Model) : Yes (asgn r) (seeds 23084) :=
  moveClause r 23084 (sparseMask 0x47018f0375038f03bd0563059905c70655068506af07b1082d0a5d0a7d0b4d3089308f30bf30c130e930eb30ef30f132b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6564 r) rfl
  let h7 := neg h (eq6563 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_4_7_us r 2 h11)
    (cut0_5_7_us r 4 h9)
    (cut0_7_z_5s r 7 h8)
    (cut2_0_z_7s r 0 h12)
    (cut2_4_z_us r 0 2 h20)
    (cut2_5_z_us r 0 4 h17)
    (cut2_7_z_5s r 0 h7)
    (cut4_0_z_7s r 2 h10)
    (cut4_2_z_us r 2 0 h23)
    (cut4_5_z_us r 2 4 h16)
    (cut4_7_z_5s r 2 h5)
    (cut5_0_z_7s r 4 h6)
    (cut5_2_z_us r 4 0 h22)
    (cut5_4_z_us r 4 2 h19)
    (cut5_7_z_us r 4 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_2_z_us r 5 0 h21)
    (cut7_4_z_us r 5 2 h18)
    (cut7_5_z_us r 5 4 h15)

theorem seed23085 (r : Model) : Yes (asgn r) (seeds 23085) :=
  moveClause r 23085 (sparseMask 0xa30117016d01e502990315037503a7052b056305b107030719072f075b0a4f0a5d0a7d0b59307b30813119311d323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6586 r) rfl
  let h8 := neg h (eq6584 r) rfl
  let h9 := neg h (eq6508 r) rfl
  let h10 := neg h (eq6505 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_4_z_us r 1 2 h17)
    (cut0_6_z_us r 1 4 h14)
    (cut0_1_z_6s r 1 h10)
    (cut2_0_z_us r 0 1 h24)
    (cut2_4_z_us r 0 2 h16)
    (cut2_6_z_us r 0 4 h12)
    (cut2_1_z_6s r 0 h5)
    (cut4_0_z_us r 2 1 h23)
    (cut4_2_z_us r 2 0 h19)
    (cut4_6_z_us r 2 4 h11)
    (cut4_1_z_6s r 2 h7)
    (cut6_0_z_us r 4 1 h22)
    (cut6_2_z_us r 4 0 h18)
    (cut6_4_z_us r 4 2 h15)
    (cut6_1_z_us r 4 6 h21)
    (cut1_0_6_us r 1 h9)
    (cut1_2_6_us r 0 h6)
    (cut1_4_6_us r 2 h8)
    (cut1_6_z_us r 6 4 h13)

theorem seed23086 (r : Model) : Yes (asgn r) (seeds 23086) :=
  moveClause r 23086 (sparseMask 0x33016d037503a7056305b10609069b072f075b076f0a5d0a7d0b593071307730b730b930df30e130e73123312732b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_4_5_us r 2 h13)
    (cut0_6_5_us r 4 h10)
    (cut0_5_z_6s r 5 h11)
    (cut2_0_z_5s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_6_z_us r 0 4 h18)
    (cut2_5_z_6s r 0 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_6_z_us r 2 4 h17)
    (cut4_5_z_6s r 2 h6)
    (cut6_0_z_us r 4 5 h24)
    (cut6_2_z_us r 4 0 h22)
    (cut6_4_z_us r 4 2 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_2_6_us r 0 h7)
    (cut5_4_6_us r 2 h5)
    (cut5_6_z_us r 6 4 h16)

theorem seed23087 (r : Model) : Yes (asgn r) (seeds 23087) :=
  moveClause r 23087 (sparseMask 0x47018f037503a703bd056305b105c7072f075b078107b5083d0a5d0a7d0b593089308f30bf30c13129312b312f313132bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6596 r) rfl
  let h7 := neg h (eq6595 r) rfl
  let h8 := neg h (eq6593 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_4_7_us r 2 h11)
    (cut0_6_7_us r 4 h9)
    (cut0_7_z_6s r 7 h8)
    (cut2_0_z_7s r 0 h12)
    (cut2_4_z_us r 0 2 h20)
    (cut2_6_z_us r 0 4 h17)
    (cut2_7_z_6s r 0 h7)
    (cut4_0_z_7s r 2 h10)
    (cut4_2_z_us r 2 0 h23)
    (cut4_6_z_us r 2 4 h16)
    (cut4_7_z_6s r 2 h5)
    (cut6_0_z_7s r 4 h6)
    (cut6_2_z_us r 4 0 h22)
    (cut6_4_z_us r 4 2 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_2_z_us r 6 0 h21)
    (cut7_4_z_us r 6 2 h18)
    (cut7_6_z_us r 6 4 h15)

theorem seed23088 (r : Model) : Yes (asgn r) (seeds 23088) :=
  moveClause r 23088 (sparseMask 0x5101ab037503a703d1056305b105db072f075b0791086908e30a5d0a7d0b593095309b30c330c5313331353139313b32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6601 r) rfl
  let h7 := neg h (eq6600 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_4_8_us r 2 h11)
    (cut0_6_8_us r 4 h9)
    (cut0_8_z_6s r 8 h8)
    (cut2_0_z_8s r 0 h12)
    (cut2_4_z_us r 0 2 h20)
    (cut2_6_z_us r 0 4 h17)
    (cut2_8_z_6s r 0 h7)
    (cut4_0_z_8s r 2 h10)
    (cut4_2_z_us r 2 0 h23)
    (cut4_6_z_us r 2 4 h16)
    (cut4_8_z_6s r 2 h5)
    (cut6_0_z_8s r 4 h6)
    (cut6_2_z_us r 4 0 h22)
    (cut6_4_z_us r 4 2 h19)
    (cut6_8_z_us r 4 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_2_z_us r 6 0 h21)
    (cut8_4_z_us r 6 2 h18)
    (cut8_6_z_us r 6 4 h15)

theorem seed23089 (r : Model) : Yes (asgn r) (seeds 23089) :=
  moveClause r 23089 (sparseMask 0x5b01c0037503a703e2056305b105ec072f075b079e090109610a5d0a7d0b5930a130a730c730c9313d313f3143314532c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6796 r) rfl
  let h6 := neg h (eq6606 r) rfl
  let h7 := neg h (eq6605 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_4_9_us r 2 h11)
    (cut0_6_9_us r 4 h9)
    (cut0_9_z_6s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_4_z_us r 0 2 h18)
    (cut2_6_z_us r 0 4 h16)
    (cut2_9_z_6s r 0 h7)
    (cut4_0_z_9s r 2 h10)
    (cut4_2_z_us r 2 0 h20)
    (cut4_6_z_us r 2 4 h15)
    (cut4_9_z_6s r 2 h5)
    (cut6_0_z_9s r 4 h6)
    (cut6_2_z_us r 4 0 h19)
    (cut6_4_z_us r 4 2 h17)
    (cut6_9_z_us r 4 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_4_z_up r 6 2 h23)
    (cut9_6_z_up r 6 4 h24)

theorem seed23090 (r : Model) : Yes (asgn r) (seeds 23090) :=
  moveClause r 23090 (sparseMask 0x65037503a7056305b1072f075b097509c70a5d0a7d0b5930ad30b330cb30cd31473149314d314f32c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6797 r) rfl
  let h6 := neg h (eq6611 r) rfl
  let h7 := neg h (eq6610 r) rfl
  let h8 := neg h (eq6608 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 0 2 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_4_10_us r 2 h11)
    (cut0_6_10_us r 4 h9)
    (cut0_10_z_6s r 10 h8)
    (cut2_0_z_10s r 0 h12)
    (cut2_4_z_us r 0 2 h18)
    (cut2_6_z_us r 0 4 h16)
    (cut2_10_z_6s r 0 h7)
    (cut4_0_z_10s r 2 h10)
    (cut4_2_z_us r 2 0 h20)
    (cut4_6_z_us r 2 4 h15)
    (cut4_10_z_6s r 2 h5)
    (cut6_0_z_10s r 4 h6)
    (cut6_2_z_us r 4 0 h19)
    (cut6_4_z_us r 4 2 h17)
    (cut6_10_z_us r 4 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)

theorem seed23091 (r : Model) : Yes (asgn r) (seeds 23091) :=
  moveClause r 23091 (sparseMask 0xa30117018f01eb02af0315037503bd052b056305c707cb07df07f3081b0a4f0a5d0a7d0b633087308d3159315d32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6618 r) rfl
  let h8 := neg h (eq6616 r) rfl
  let h9 := neg h (eq6514 r) rfl
  let h10 := neg h (eq6511 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1019 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_4_z_us r 1 2 h17)
    (cut0_7_z_us r 1 4 h14)
    (cut0_1_z_7s r 1 h10)
    (cut2_0_z_us r 0 1 h24)
    (cut2_4_z_us r 0 2 h16)
    (cut2_7_z_us r 0 4 h12)
    (cut2_1_z_7s r 0 h5)
    (cut4_0_z_us r 2 1 h23)
    (cut4_2_z_us r 2 0 h19)
    (cut4_7_z_us r 2 4 h11)
    (cut4_1_z_7s r 2 h7)
    (cut7_0_z_us r 4 1 h22)
    (cut7_2_z_us r 4 0 h18)
    (cut7_4_z_us r 4 2 h15)
    (cut7_1_z_us r 4 7 h21)
    (cut1_0_7_us r 1 h9)
    (cut1_2_7_us r 0 h6)
    (cut1_4_7_us r 2 h8)
    (cut1_7_z_us r 7 4 h13)

theorem seed23092 (r : Model) : Yes (asgn r) (seeds 23092) :=
  moveClause r 23092 (sparseMask 0x33018f037503bd056305c7060f06af07f3081b082d0a5d0a7d0b633071307730b730b930e930eb30f13163316732c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_4_5_us r 2 h13)
    (cut0_7_5_us r 4 h10)
    (cut0_5_z_7s r 5 h11)
    (cut2_0_z_5s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_7_z_us r 0 4 h18)
    (cut2_5_z_7s r 0 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_7_z_us r 2 4 h17)
    (cut4_5_z_7s r 2 h6)
    (cut7_0_z_us r 4 5 h24)
    (cut7_2_z_us r 4 0 h22)
    (cut7_4_z_us r 4 2 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_2_7_us r 0 h7)
    (cut5_4_7_us r 2 h5)
    (cut5_7_z_us r 7 4 h16)

theorem seed23093 (r : Model) : Yes (asgn r) (seeds 23093) :=
  moveClause r 23093 (sparseMask 0x3d018f037503bd056305c706ed078107f3081b083d0a5d0a7d0b63307d308330bb30bd3129312b3131316b316f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_4_6_us r 2 h13)
    (cut0_7_6_us r 4 h10)
    (cut0_6_z_7s r 6 h11)
    (cut2_0_z_6s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_7_z_us r 0 4 h18)
    (cut2_6_z_7s r 0 h8)
    (cut4_0_z_6s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_7_z_us r 2 4 h17)
    (cut4_6_z_7s r 2 h6)
    (cut7_0_z_us r 4 6 h24)
    (cut7_2_z_us r 4 0 h22)
    (cut7_4_z_us r 4 2 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_2_7_us r 0 h7)
    (cut6_4_7_us r 2 h5)
    (cut6_7_z_us r 7 4 h16)

theorem seed23094 (r : Model) : Yes (asgn r) (seeds 23094) :=
  moveClause r 23094 (sparseMask 0x5b01c0037503bd03e2056305c705ec07f3081b0856090509690a5d0a7d0b6330a130a730c730c9317b317d3181318332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6637 r) rfl
  let h7 := neg h (eq6636 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_4_9_us r 2 h11)
    (cut0_7_9_us r 4 h9)
    (cut0_9_z_7s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_4_z_us r 0 2 h18)
    (cut2_7_z_us r 0 4 h16)
    (cut2_9_z_7s r 0 h7)
    (cut4_0_z_9s r 2 h10)
    (cut4_2_z_us r 2 0 h20)
    (cut4_7_z_us r 2 4 h15)
    (cut4_9_z_7s r 2 h5)
    (cut7_0_z_9s r 4 h6)
    (cut7_2_z_us r 4 0 h19)
    (cut7_4_z_us r 4 2 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_2_z_up r 7 0 h22)
    (cut9_4_z_up r 7 2 h23)
    (cut9_7_z_up r 7 4 h24)

theorem seed23095 (r : Model) : Yes (asgn r) (seeds 23095) :=
  moveClause r 23095 (sparseMask 0xa3011701ab01f102c30315037503d1052b056305db087d088f08a108c50a4f0a5d0a7d0b6b309330993197319b32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6649 r) rfl
  let h8 := neg h (eq6647 r) rfl
  let h9 := neg h (eq6520 r) rfl
  let h10 := neg h (eq6517 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_4_z_us r 1 2 h17)
    (cut0_8_z_us r 1 4 h14)
    (cut0_1_z_8s r 1 h10)
    (cut2_0_z_us r 0 1 h24)
    (cut2_4_z_us r 0 2 h16)
    (cut2_8_z_us r 0 4 h12)
    (cut2_1_z_8s r 0 h5)
    (cut4_0_z_us r 2 1 h23)
    (cut4_2_z_us r 2 0 h19)
    (cut4_8_z_us r 2 4 h11)
    (cut4_1_z_8s r 2 h7)
    (cut8_0_z_us r 4 1 h22)
    (cut8_2_z_us r 4 0 h18)
    (cut8_4_z_us r 4 2 h15)
    (cut8_1_z_us r 4 8 h21)
    (cut1_0_8_us r 1 h9)
    (cut1_2_8_us r 0 h6)
    (cut1_4_8_us r 2 h8)
    (cut1_8_z_us r 8 4 h13)

theorem seed23096 (r : Model) : Yes (asgn r) (seeds 23096) :=
  moveClause r 23096 (sparseMask 0x3301ab037503d1056305db061506c108a108c508d50a5d0a7d0b6b3071307730b730b930f330f530fb31a131a532d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_4_5_us r 2 h13)
    (cut0_8_5_us r 4 h10)
    (cut0_5_z_8s r 5 h11)
    (cut2_0_z_5s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_8_z_us r 0 4 h18)
    (cut2_5_z_8s r 0 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_8_z_us r 2 4 h17)
    (cut4_5_z_8s r 2 h6)
    (cut8_0_z_us r 4 5 h24)
    (cut8_2_z_us r 4 0 h22)
    (cut8_4_z_us r 4 2 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_2_8_us r 0 h7)
    (cut5_4_8_us r 2 h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed23097 (r : Model) : Yes (asgn r) (seeds 23097) :=
  moveClause r 23097 (sparseMask 0x3d01ab037503d1056305db06f3079108a108c508e30a5d0a7d0b6b307d308330bb30bd31333135313b31a931ad32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6656 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_4_6_us r 2 h13)
    (cut0_8_6_us r 4 h10)
    (cut0_6_z_8s r 6 h11)
    (cut2_0_z_6s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_8_z_us r 0 4 h18)
    (cut2_6_z_8s r 0 h8)
    (cut4_0_z_6s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_8_z_us r 2 4 h17)
    (cut4_6_z_8s r 2 h6)
    (cut8_0_z_us r 4 6 h24)
    (cut8_2_z_us r 4 0 h22)
    (cut8_4_z_us r 4 2 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_2_8_us r 0 h7)
    (cut6_4_8_us r 2 h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed23098 (r : Model) : Yes (asgn r) (seeds 23098) :=
  moveClause r 23098 (sparseMask 0x4701ab037503d1056305db07bb084b08a108c508ef0a5d0a7d0b6b3089308f30bf30c131713173317931b131b532db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_4_7_us r 2 h13)
    (cut0_8_7_us r 4 h10)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h14)
    (cut2_4_z_us r 0 2 h21)
    (cut2_8_z_us r 0 4 h18)
    (cut2_7_z_8s r 0 h8)
    (cut4_0_z_7s r 2 h12)
    (cut4_2_z_us r 2 0 h23)
    (cut4_8_z_us r 2 4 h17)
    (cut4_7_z_8s r 2 h6)
    (cut8_0_z_us r 4 7 h24)
    (cut8_2_z_us r 4 0 h22)
    (cut8_4_z_us r 4 2 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_2_8_us r 0 h7)
    (cut7_4_8_us r 2 h5)
    (cut7_8_z_us r 8 4 h16)

theorem seed23099 (r : Model) : Yes (asgn r) (seeds 23099) :=
  moveClause r 23099 (sparseMask 0x6501a6037503d1056305db08a108c5097d09d00a5d0a7d0b6b30ad30b330cb30cd31bf31c131c532e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6670 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_4_10_us r 2 h10)
    (cut0_8_10_us r 4 h8)
    (cut0_10_z_8s r 10 h7)
    (cut2_0_z_10s r 0 h11)
    (cut2_4_z_us r 0 2 h16)
    (cut2_8_z_us r 0 4 h14)
    (cut2_10_z_8s r 0 h6)
    (cut4_0_z_10s r 2 h9)
    (cut4_2_z_us r 2 0 h18)
    (cut4_8_z_us r 2 4 h13)
    (cut4_10_z_8s r 2 h5)
    (cut8_0_z_10p r 4 h19)
    (cut8_2_z_us r 4 0 h17)
    (cut8_4_z_us r 4 2 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)

theorem seed23100 (r : Model) : Yes (asgn r) (seeds 23100) :=
  moveClause r 23100 (sparseMask 0xa3011701c001f702d40315037503e2052b056305ec09130921092f094b0a4f0a5d0a7d0b71309f30a531cf31d3327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6526 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 2 4 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_4_z_us r 1 2 h16)
    (cut0_9_z_us r 1 4 h14)
    (cut0_1_z_9s r 1 h10)
    (cut2_0_z_us r 0 1 h20)
    (cut2_4_z_us r 0 2 h15)
    (cut2_9_z_us r 0 4 h12)
    (cut2_1_z_9s r 0 h5)
    (cut4_0_z_us r 2 1 h19)
    (cut4_2_z_us r 2 0 h17)
    (cut4_9_z_us r 2 4 h11)
    (cut4_1_z_9s r 2 h7)
    (cut9_0_z_up r 4 1 h21)
    (cut9_2_z_up r 4 0 h23)
    (cut9_4_z_up r 4 2 h24)
    (cut9_1_z_up r 4 9 h22)
    (cut1_0_9_us r 1 h9)
    (cut1_2_9_us r 0 h6)
    (cut1_4_9_us r 2 h8)
    (cut1_9_z_us r 9 4 h13)

theorem seed23101 (r : Model) : Yes (asgn r) (seeds 23101) :=
  moveClause r 23101 (sparseMask 0x3301c0037503e2056305ec061b06d0092f094b09570a5d0a7d0b713071307730b730b930fd30ff310531d931dd32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_4_5_us r 2 h13)
    (cut0_9_5_us r 4 h10)
    (cut0_5_z_9s r 5 h11)
    (cut2_0_z_5s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_9_z_us r 0 4 h18)
    (cut2_5_z_9s r 0 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_5_z_9s r 2 h6)
    (cut9_0_z_up r 4 5 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_4_z_up r 4 2 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_2_9_us r 0 h7)
    (cut5_4_9_us r 2 h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed23102 (r : Model) : Yes (asgn r) (seeds 23102) :=
  moveClause r 23102 (sparseMask 0x3d01c0037503e2056305ec06f9079e092f094b09610a5d0a7d0b71307d308330bb30bd313d313f314531e131e532e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6686 r) rfl
  let h8 := neg h (eq6684 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_4_6_us r 2 h13)
    (cut0_9_6_us r 4 h10)
    (cut0_6_z_9s r 6 h11)
    (cut2_0_z_6s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_9_z_us r 0 4 h18)
    (cut2_6_z_9s r 0 h8)
    (cut4_0_z_6s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_6_z_9s r 2 h6)
    (cut9_0_z_up r 4 6 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_4_z_up r 4 2 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_2_9_us r 0 h7)
    (cut6_4_9_us r 2 h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed23103 (r : Model) : Yes (asgn r) (seeds 23103) :=
  moveClause r 23103 (sparseMask 0x4701c0037503e2056305ec07c10856092f094b09690a5d0a7d0b713089308f30bf30c1317b317d318331e931ed32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_4_7_us r 2 h13)
    (cut0_9_7_us r 4 h10)
    (cut0_7_z_9s r 7 h11)
    (cut2_0_z_7s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_9_z_us r 0 4 h18)
    (cut2_7_z_9s r 0 h8)
    (cut4_0_z_7s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_7_z_9s r 2 h6)
    (cut9_0_z_up r 4 7 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_4_z_up r 4 2 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_2_9_us r 0 h7)
    (cut7_4_9_us r 2 h5)
    (cut7_9_z_us r 9 4 h16)

theorem seed23104 (r : Model) : Yes (asgn r) (seeds 23104) :=
  moveClause r 23104 (sparseMask 0x5101aa01c0037503d003e2056305da05ec087308f6092f094b096e0a5d0a7d0b713095309b30c330c531b731b931f132ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTest r.q 0 2 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_4_8_us r 2 h10)
    (cut0_9_8_us r 4 h7)
    (cut0_8_z_9s r 8 h8)
    (cut2_0_z_8s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_9_z_us r 0 4 h14)
    (cut2_8_z_9s r 0 h6)
    (cut4_0_z_8s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut4_8_z_9s r 2 h5)
    (cut9_0_z_up r 4 8 h18)
    (cut9_2_z_up r 4 0 h20)
    (cut9_4_z_up r 4 2 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_2_9_up r 0 h19)
    (cut8_4_9_up r 2 h21)
    (cut8_9_z_up r 9 4 h24)

theorem seed23105 (r : Model) : Yes (asgn r) (seeds 23105) :=
  moveClause r 23105 (sparseMask 0x65037503e2056305ec092f094b09810a5d0a7d0b7130ad30b330cb30cd31f331f531f932f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6696 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 2 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_4_10_us r 2 h10)
    (cut0_9_10_us r 4 h8)
    (cut0_10_z_9s r 10 h7)
    (cut2_0_z_10s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_9_z_us r 0 4 h14)
    (cut2_10_z_9s r 0 h6)
    (cut4_0_z_10s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut4_10_z_9s r 2 h5)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h17)
    (cut9_4_z_up r 4 2 h18)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_4_z_up r 9 2)
    (cut10_9_z_up r 9 4)

theorem seed23106 (r : Model) : Yes (asgn r) (seeds 23106) :=
  moveClause r 23106 (sparseMask 0xa3011701fd03150375052b056309850991099d09b50a4f0a5d0a7d0b7530ab30b13203320732973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 4 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_4_z_us r 1 2 h16)
    (cut0_10_z_us r 1 4 h14)
    (cut0_1_z_10s r 1 h10)
    (cut2_0_z_us r 0 1 h20)
    (cut2_4_z_us r 0 2 h15)
    (cut2_10_z_us r 0 4 h12)
    (cut2_1_z_10s r 0 h5)
    (cut4_0_z_us r 2 1 h19)
    (cut4_2_z_us r 2 0 h17)
    (cut4_10_z_us r 2 4 h11)
    (cut4_1_z_10s r 2 h7)
    (cut10_0_z_up r 4 1)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_1_z_up r 4 10)
    (cut1_0_10_us r 1 h9)
    (cut1_2_10_us r 0 h6)
    (cut1_4_10_us r 2 h8)
    (cut1_10_z_us r 10 4 h13)

theorem seed23107 (r : Model) : Yes (asgn r) (seeds 23107) :=
  moveClause r 23107 (sparseMask 0x33037505630621099d09b509bf0a5d0a7d0b753071307730b730b931073109310f320d321132f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 0 2 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h15)
    (cut0_4_5_us r 2 h13)
    (cut0_10_5_us r 4 h10)
    (cut0_5_z_10s r 5 h11)
    (cut2_0_z_5s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_10_z_us r 0 4 h18)
    (cut2_5_z_10s r 0 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_5_z_10s r 2 h6)
    (cut10_0_z_up r 4 5)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut5_0_10_us r 5 h9)
    (cut5_2_10_us r 0 h7)
    (cut5_4_10_us r 2 h5)
    (cut5_10_z_us r 10 4 h16)

theorem seed23108 (r : Model) : Yes (asgn r) (seeds 23108) :=
  moveClause r 23108 (sparseMask 0x3d0375056306ff099d09b509c70a5d0a7d0b75307d308330bb30bd31473149314f3215321932f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 0 2 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_4_6_us r 2 h13)
    (cut0_10_6_us r 4 h10)
    (cut0_6_z_10s r 6 h11)
    (cut2_0_z_6s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_10_z_us r 0 4 h18)
    (cut2_6_z_10s r 0 h8)
    (cut4_0_z_6s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_6_z_10s r 2 h6)
    (cut10_0_z_up r 4 6)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut6_0_10_us r 6 h9)
    (cut6_2_10_us r 0 h7)
    (cut6_4_10_us r 2 h5)
    (cut6_10_z_us r 10 4 h16)

theorem seed23109 (r : Model) : Yes (asgn r) (seeds 23109) :=
  moveClause r 23109 (sparseMask 0x470375056307c7099d09b509cd0a5d0a7d0b753089308f30bf30c131853187318d321d322132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 0 2 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_4_7_us r 2 h13)
    (cut0_10_7_us r 4 h10)
    (cut0_7_z_10s r 7 h11)
    (cut2_0_z_7s r 0 h14)
    (cut2_4_z_us r 0 2 h19)
    (cut2_10_z_us r 0 4 h18)
    (cut2_7_z_10s r 0 h8)
    (cut4_0_z_7s r 2 h12)
    (cut4_2_z_us r 2 0 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_7_z_10s r 2 h6)
    (cut10_0_z_up r 4 7)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut7_0_10_us r 7 h9)
    (cut7_2_10_us r 0 h7)
    (cut7_4_10_us r 2 h5)
    (cut7_10_z_us r 10 4 h16)

theorem seed23110 (r : Model) : Yes (asgn r) (seeds 23110) :=
  moveClause r 23110 (sparseMask 0x5101a6037503ce056305d80879099d09b509d00a5d0a7d0b753095309b30c330c531bf31c1322532ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_4_8_us r 2 h10)
    (cut0_10_8_us r 4 h7)
    (cut0_8_z_10s r 8 h8)
    (cut2_0_z_8s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_10_z_us r 0 4 h14)
    (cut2_8_z_10s r 0 h6)
    (cut4_0_z_8s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_8_z_10s r 2 h5)
    (cut10_0_z_up r 4 8)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut8_0_10_up r 8 h17)
    (cut8_2_10_up r 0 h18)
    (cut8_4_10_up r 2 h19)
    (cut8_10_z_up r 10 4 h20)

theorem seed23111 (r : Model) : Yes (asgn r) (seeds 23111) :=
  moveClause r 23111 (sparseMask 0x5b03750563090f099d09b50a5d0a7d0b7530a130a730c730c931f331f532293301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTest r.q 0 2 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_4_9_us r 2 h10)
    (cut0_10_9_us r 4 h7)
    (cut0_9_z_10s r 9 h8)
    (cut2_0_z_9s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_10_z_us r 0 4 h14)
    (cut2_9_z_10s r 0 h6)
    (cut4_0_z_9s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_9_z_10s r 2 h5)
    (cut10_0_z_up r 4 9)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)

theorem seed23122 (r : Model) : Yes (asgn r) (seeds 23122) :=
  moveClause r 23122 (sparseMask 0x6900a3014502010223028103150331038f040104970625063d0655066d0a4f0a5d0a8b0ac33073307930cf30d130d330d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6550 r) rfl
  let h6 := neg h (eq6549 r) rfl
  let h7 := neg h (eq6548 r) rfl
  let h8 := neg h (eq6547 r) rfl
  let h9 := neg h (eq6504 r) rfl
  let h10 := neg h (eq6501 r) rfl
  let h11 := neg h (eq824 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq589 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 5 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_5_z_us r 1 2 h14)
    (cut0_3_z_5s r 1 h10)
    (cut0_1_z_us r 1 3 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_5_z_us r 0 2 h12)
    (cut2_3_z_5s r 0 h7)
    (cut2_1_z_us r 0 3 h20)
    (cut5_0_z_us r 2 1 h22)
    (cut5_2_z_us r 2 0 h16)
    (cut5_3_z_us r 2 5 h15)
    (cut5_1_z_us r 2 3 h19)
    (cut3_0_5_us r 1 h9)
    (cut3_2_5_us r 0 h5)
    (cut3_5_z_us r 5 2 h11)
    (cut3_1_5_us r 3 h6)
    (cut1_0_z_us r 3 1 h24)
    (cut1_2_z_us r 3 0 h17)
    (cut1_5_z_us r 3 2 h13)
    (cut1_3_z_5s r 3 h8)

theorem seed23123 (r : Model) : Yes (asgn r) (seeds 23123) :=
  moveClause r 23123 (sparseMask 0x5101ab038f03d10401049704d90655066d06c1087d08a108d50a5d0a8b0b0b3095309b30d130d530f330fb3237331f3321) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6844 r) rfl
  let h6 := neg h (eq6843 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6569 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 5 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_5_8_us r 2 h9)
    (cut0_3_8_5s r h6)
    (cut0_8_z_us r 8 3 h16)
    (cut2_0_z_8s r 0 h12)
    (cut2_5_z_us r 0 2 h19)
    (cut2_3_z_5s r 0 h11)
    (cut2_8_z_us r 0 3 h15)
    (cut5_0_z_8s r 2 h8)
    (cut5_2_z_us r 2 0 h23)
    (cut5_3_z_us r 2 5 h21)
    (cut5_8_z_us r 2 3 h14)
    (cut3_0_5_8s r h5)
    (cut3_2_5_us r 0 h10)
    (cut3_5_z_us r 5 2 h18)
    (cut3_8_5_us r 3 h7)
    (cut8_0_z_us r 3 8 h24)
    (cut8_2_z_us r 3 0 h22)
    (cut8_5_z_us r 3 2 h17)
    (cut8_3_z_us r 3 5 h20)

theorem seed23124 (r : Model) : Yes (asgn r) (seeds 23124) :=
  moveClause r 23124 (sparseMask 0x5b01c0038f03e20401049704ea0655066d06d00913092f09570a5d0a8b0b1130a130a730d130d530fd3105323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 5 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h9)
    (cut0_3_9_5s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut2_3_z_5s r 0 h11)
    (cut2_9_z_us r 0 3 h15)
    (cut5_0_z_9s r 2 h8)
    (cut5_2_z_us r 2 0 h20)
    (cut5_3_z_us r 2 5 h19)
    (cut5_9_z_us r 2 3 h14)
    (cut3_0_5_9s r h5)
    (cut3_2_5_us r 0 h10)
    (cut3_5_z_us r 5 2 h17)
    (cut3_9_5_us r 3 h7)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_5_z_up r 3 2 h24)
    (cut9_3_z_up r 3 5 h23)

theorem seed23125 (r : Model) : Yes (asgn r) (seeds 23125) :=
  moveClause r 23125 (sparseMask 0x65038f040104970655066d0985099d09bf0a5d0a8b0b1530ad30b330d130d53107310f323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_5_10_us r 2 h9)
    (cut0_3_10_5s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut2_0_z_10s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut2_3_z_5s r 0 h11)
    (cut2_10_z_us r 0 3 h15)
    (cut5_0_z_10s r 2 h8)
    (cut5_2_z_us r 2 0 h20)
    (cut5_3_z_us r 2 5 h19)
    (cut5_10_z_us r 2 3 h14)
    (cut3_0_5_10s r h5)
    (cut3_2_5_us r 0 h10)
    (cut3_5_z_us r 5 2 h17)
    (cut3_10_5_us r 3 h7)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)

theorem seed23126 (r : Model) : Yes (asgn r) (seeds 23126) :=
  moveClause r 23126 (sparseMask 0x6900a3014502010223028103150331038f050905990625063d065506850a4f0a5d0a8b0b2530b730b930d730d930db30dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6554 r) rfl
  let h6 := neg h (eq6553 r) rfl
  let h7 := neg h (eq6552 r) rfl
  let h8 := neg h (eq6551 r) rfl
  let h9 := neg h (eq6536 r) rfl
  let h10 := neg h (eq6535 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 5 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_5_z_us r 1 2 h14)
    (cut0_4_z_5s r 1 h10)
    (cut0_1_z_us r 1 4 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_5_z_us r 0 2 h12)
    (cut2_4_z_5s r 0 h7)
    (cut2_1_z_us r 0 4 h20)
    (cut5_0_z_us r 2 1 h22)
    (cut5_2_z_us r 2 0 h16)
    (cut5_4_z_us r 2 5 h15)
    (cut5_1_z_us r 2 4 h19)
    (cut4_0_5_us r 1 h9)
    (cut4_2_5_us r 0 h5)
    (cut4_5_z_us r 5 2 h11)
    (cut4_1_5_us r 4 h6)
    (cut1_0_z_us r 4 1 h24)
    (cut1_2_z_us r 4 0 h17)
    (cut1_5_z_us r 4 2 h13)
    (cut1_4_z_5s r 4 h8)

theorem seed23127 (r : Model) : Yes (asgn r) (seeds 23127) :=
  moveClause r 23127 (sparseMask 0xa300dd014503150353038f0423045b04970509059906250655066d068509e90a5d0a8b0b4130b730b930d930dd322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6552 r) rfl
  let h9 := neg h (eq6536 r) rfl
  let h10 := neg h (eq6535 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_5_z_us r 3 2 h14)
    (cut0_4_z_5s r 3 h10)
    (cut0_3_z_us r 3 4 h18)
    (cut2_0_z_us r 0 3 h24)
    (cut2_5_z_us r 0 2 h13)
    (cut2_4_z_5s r 0 h8)
    (cut2_3_z_us r 0 4 h17)
    (cut5_0_z_us r 2 3 h22)
    (cut5_2_z_us r 2 0 h19)
    (cut5_4_z_us r 2 5 h15)
    (cut5_3_z_us r 2 4 h16)
    (cut4_0_5_us r 3 h9)
    (cut4_2_5_us r 0 h7)
    (cut4_5_z_us r 5 2 h11)
    (cut4_3_5_us r 4 h5)
    (cut3_0_z_us r 4 3 h23)
    (cut3_2_z_us r 4 0 h20)
    (cut3_5_z_us r 4 2 h12)
    (cut3_4_z_5s r 4 h6)

theorem seed23128 (r : Model) : Yes (asgn r) (seeds 23128) :=
  moveClause r 23128 (sparseMask 0x47018f038f03bd0509059905c70655068506af07cb07f3082d0a5d0a8b0b633089308f30d930dd30e930f132b1332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6564 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_5_7_us r 2 h9)
    (cut0_4_7_5s r h6)
    (cut0_7_z_us r 7 4 h16)
    (cut2_0_z_7s r 0 h12)
    (cut2_5_z_us r 0 2 h19)
    (cut2_4_z_5s r 0 h11)
    (cut2_7_z_us r 0 4 h15)
    (cut5_0_z_7s r 2 h8)
    (cut5_2_z_us r 2 0 h23)
    (cut5_4_z_us r 2 5 h21)
    (cut5_7_z_us r 2 4 h14)
    (cut4_0_5_7s r h5)
    (cut4_2_5_us r 0 h10)
    (cut4_5_z_us r 5 2 h18)
    (cut4_7_5_us r 4 h7)
    (cut7_0_z_us r 4 7 h24)
    (cut7_2_z_us r 4 0 h22)
    (cut7_5_z_us r 4 2 h17)
    (cut7_4_z_us r 4 5 h20)

theorem seed23129 (r : Model) : Yes (asgn r) (seeds 23129) :=
  moveClause r 23129 (sparseMask 0x5b01c0038f03e20509059905ec0655068506d00913092f09570a5d0a8b0b7130a130a730d930dd30fd310532b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 5 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h9)
    (cut0_4_9_5s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut2_4_z_5s r 0 h11)
    (cut2_9_z_us r 0 4 h15)
    (cut5_0_z_9s r 2 h8)
    (cut5_2_z_us r 2 0 h20)
    (cut5_4_z_us r 2 5 h19)
    (cut5_9_z_us r 2 4 h14)
    (cut4_0_5_9s r h5)
    (cut4_2_5_us r 0 h10)
    (cut4_5_z_us r 5 2 h17)
    (cut4_9_5_us r 4 h7)
    (cut9_0_z_up r 4 9 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_5_z_up r 4 2 h24)
    (cut9_4_z_up r 4 5 h23)

theorem seed23130 (r : Model) : Yes (asgn r) (seeds 23130) :=
  moveClause r 23130 (sparseMask 0xa30145016d01e502990315038f03a706250655069b06e7076f0a4f0a5d0a8b307b308130e130e330e531213125323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_5_z_us r 1 2 h17)
    (cut0_6_z_5s r 1 h11)
    (cut0_1_z_6s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_6_z_5s r 0 h9)
    (cut2_1_z_6s r 0 h5)
    (cut5_0_z_us r 2 1 h23)
    (cut5_2_z_us r 2 0 h19)
    (cut5_6_z_us r 2 5 h14)
    (cut5_1_z_6s r 2 h7)
    (cut6_0_z_us r 5 1 h22)
    (cut6_2_z_us r 5 0 h18)
    (cut6_5_z_us r 5 2 h15)
    (cut6_1_z_us r 5 6 h21)
    (cut1_0_6_us r 1 h12)
    (cut1_2_6_us r 0 h6)
    (cut1_5_6_us r 2 h8)
    (cut1_6_z_5s r 6 h10)

theorem seed23131 (r : Model) : Yes (asgn r) (seeds 23131) :=
  moveClause r 23131 (sparseMask 0xa30145016d0315038f03a7040704af06250655069b06e7076f09e90a5d0a8b307f308530e130e531133117323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6583 r) rfl
  let h9 := neg h (eq6581 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_5_z_us r 3 2 h17)
    (cut0_6_z_5s r 3 h11)
    (cut0_3_z_6s r 3 h13)
    (cut2_0_z_us r 0 3 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_6_z_5s r 0 h10)
    (cut2_3_z_6s r 0 h9)
    (cut5_0_z_us r 2 3 h23)
    (cut5_2_z_us r 2 0 h20)
    (cut5_6_z_us r 2 5 h14)
    (cut5_3_z_6s r 2 h5)
    (cut6_0_z_us r 5 3 h22)
    (cut6_2_z_us r 5 0 h19)
    (cut6_5_z_us r 5 2 h15)
    (cut6_3_z_us r 5 6 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_2_6_us r 0 h8)
    (cut3_5_6_us r 2 h6)
    (cut3_6_z_5s r 6 h7)

theorem seed23132 (r : Model) : Yes (asgn r) (seeds 23132) :=
  moveClause r 23132 (sparseMask 0xa30145016d0315038f03a7050f05b106250655069b06e7076f09fd0a5d0a8b30bb30bd30e130e5311b311f32af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6587 r) rfl
  let h9 := neg h (eq6585 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_5_z_us r 4 2 h17)
    (cut0_6_z_5s r 4 h11)
    (cut0_4_z_6s r 4 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_6_z_5s r 0 h10)
    (cut2_4_z_6s r 0 h9)
    (cut5_0_z_us r 2 4 h23)
    (cut5_2_z_us r 2 0 h20)
    (cut5_6_z_us r 2 5 h14)
    (cut5_4_z_6s r 2 h5)
    (cut6_0_z_us r 5 4 h22)
    (cut6_2_z_us r 5 0 h19)
    (cut6_5_z_us r 5 2 h15)
    (cut6_4_z_us r 5 6 h18)
    (cut4_0_6_us r 4 h12)
    (cut4_2_6_us r 0 h8)
    (cut4_5_6_us r 2 h6)
    (cut4_6_z_5s r 6 h7)

theorem seed23133 (r : Model) : Yes (asgn r) (seeds 23133) :=
  moveClause r 23133 (sparseMask 0x47018f038f03a703bd0655069b06af06e7076f078107b5083d0a5d0a8b3089308f30e530e930f1312b312f3131333f3341) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6860 r) rfl
  let h6 := neg h (eq6859 r) rfl
  let h7 := neg h (eq6596 r) rfl
  let h8 := neg h (eq6595 r) rfl
  let h9 := neg h (eq6593 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6515 r) rfl
  let h14 := neg h (eq6512 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h14)
    (cut0_5_7_us r 2 h11)
    (cut0_6_7_5s r h6)
    (cut0_7_z_6s r 7 h9)
    (cut2_0_z_7s r 0 h13)
    (cut2_5_z_us r 0 2 h20)
    (cut2_6_z_5s r 0 h12)
    (cut2_7_z_6s r 0 h8)
    (cut5_0_z_7s r 2 h10)
    (cut5_2_z_us r 2 0 h23)
    (cut5_6_z_us r 2 5 h17)
    (cut5_7_z_6s r 2 h5)
    (cut6_0_z_7s r 5 h7)
    (cut6_2_z_us r 5 0 h22)
    (cut6_5_z_us r 5 2 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut7_0_z_us r 6 7 h24)
    (cut7_2_z_us r 6 0 h21)
    (cut7_5_z_us r 6 2 h18)
    (cut7_6_z_us r 6 5 h16)

theorem seed23134 (r : Model) : Yes (asgn r) (seeds 23134) :=
  moveClause r 23134 (sparseMask 0x5101ab038f03a703d10655069b06c106e7076f0791086908e30a5d0a8b3095309b30e530f330fb31353139313b33433345) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6862 r) rfl
  let h6 := neg h (eq6861 r) rfl
  let h7 := neg h (eq6601 r) rfl
  let h8 := neg h (eq6600 r) rfl
  let h9 := neg h (eq6598 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h14)
    (cut0_5_8_us r 2 h11)
    (cut0_6_8_5s r h6)
    (cut0_8_z_6s r 8 h9)
    (cut2_0_z_8s r 0 h13)
    (cut2_5_z_us r 0 2 h20)
    (cut2_6_z_5s r 0 h12)
    (cut2_8_z_6s r 0 h8)
    (cut5_0_z_8s r 2 h10)
    (cut5_2_z_us r 2 0 h23)
    (cut5_6_z_us r 2 5 h17)
    (cut5_8_z_6s r 2 h5)
    (cut6_0_z_8s r 5 h7)
    (cut6_2_z_us r 5 0 h22)
    (cut6_5_z_us r 5 2 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut8_0_z_us r 6 8 h24)
    (cut8_2_z_us r 6 0 h21)
    (cut8_5_z_us r 6 2 h18)
    (cut8_6_z_us r 6 5 h16)

theorem seed23135 (r : Model) : Yes (asgn r) (seeds 23135) :=
  moveClause r 23135 (sparseMask 0x5b01c0038f03a703e20655069b06d006e7076f079e090109610a5d0a8b30a130a730e530fd3105313f3143314533473349) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6864 r) rfl
  let h6 := neg h (eq6863 r) rfl
  let h7 := neg h (eq6606 r) rfl
  let h8 := neg h (eq6605 r) rfl
  let h9 := neg h (eq6603 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_5_9_us r 2 h11)
    (cut0_6_9_5s r h6)
    (cut0_9_z_6s r 9 h9)
    (cut2_0_z_9s r 0 h13)
    (cut2_5_z_us r 0 2 h18)
    (cut2_6_z_5s r 0 h12)
    (cut2_9_z_6s r 0 h8)
    (cut5_0_z_9s r 2 h10)
    (cut5_2_z_us r 2 0 h20)
    (cut5_6_z_us r 2 5 h16)
    (cut5_9_z_6s r 2 h5)
    (cut6_0_z_9s r 5 h7)
    (cut6_2_z_us r 5 0 h19)
    (cut6_5_z_us r 5 2 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut9_0_z_up r 6 9 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_5_z_up r 6 2 h23)
    (cut9_6_z_up r 6 5 h24)

theorem seed23136 (r : Model) : Yes (asgn r) (seeds 23136) :=
  moveClause r 23136 (sparseMask 0x65038f03a70655069b06e7076f097509c70a5d0a8b30ad30b330e53107310f3149314d314f334b334d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6866 r) rfl
  let h6 := neg h (eq6865 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6610 r) rfl
  let h9 := neg h (eq6608 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h14)
    (cut0_5_10_us r 2 h11)
    (cut0_6_10_5s r h6)
    (cut0_10_z_6s r 10 h9)
    (cut2_0_z_10s r 0 h13)
    (cut2_5_z_us r 0 2 h18)
    (cut2_6_z_5s r 0 h12)
    (cut2_10_z_6s r 0 h8)
    (cut5_0_z_10s r 2 h10)
    (cut5_2_z_us r 2 0 h20)
    (cut5_6_z_us r 2 5 h16)
    (cut5_10_z_6s r 2 h5)
    (cut6_0_z_10s r 5 h7)
    (cut6_2_z_us r 5 0 h19)
    (cut6_5_z_us r 5 2 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)

theorem seed23137 (r : Model) : Yes (asgn r) (seeds 23137) :=
  moveClause r 23137 (sparseMask 0xa30145018f01eb02af0315038f03bd0625065506af07b1082d0a4f0a5d0a8b3087308d30eb30ed30ef3161316532513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_5_z_us r 1 2 h17)
    (cut0_7_z_5s r 1 h11)
    (cut0_1_z_7s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_7_z_5s r 0 h9)
    (cut2_1_z_7s r 0 h5)
    (cut5_0_z_us r 2 1 h23)
    (cut5_2_z_us r 2 0 h19)
    (cut5_7_z_us r 2 5 h14)
    (cut5_1_z_7s r 2 h7)
    (cut7_0_z_us r 5 1 h22)
    (cut7_2_z_us r 5 0 h18)
    (cut7_5_z_us r 5 2 h15)
    (cut7_1_z_us r 5 7 h21)
    (cut1_0_7_us r 1 h12)
    (cut1_2_7_us r 0 h6)
    (cut1_5_7_us r 2 h8)
    (cut1_7_z_5s r 7 h10)

theorem seed23138 (r : Model) : Yes (asgn r) (seeds 23138) :=
  moveClause r 23138 (sparseMask 0xa30145018f0315038f03bd040d04c50625065506af07b1082d09e90a5d0a8b308b309130eb30ef3153315732353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6613 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_5_z_us r 3 2 h17)
    (cut0_7_z_5s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut2_0_z_us r 0 3 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_7_z_5s r 0 h10)
    (cut2_3_z_7s r 0 h9)
    (cut5_0_z_us r 2 3 h23)
    (cut5_2_z_us r 2 0 h20)
    (cut5_7_z_us r 2 5 h14)
    (cut5_3_z_7s r 2 h5)
    (cut7_0_z_us r 5 3 h22)
    (cut7_2_z_us r 5 0 h19)
    (cut7_5_z_us r 5 2 h15)
    (cut7_3_z_us r 5 7 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_2_7_us r 0 h8)
    (cut3_5_7_us r 2 h6)
    (cut3_7_z_5s r 7 h7)

theorem seed23139 (r : Model) : Yes (asgn r) (seeds 23139) :=
  moveClause r 23139 (sparseMask 0xa30145018f0315038f03bd051505c70625065506af07b1082d09fd0a5d0a8b30bf30c130eb30ef315b315f32b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6619 r) rfl
  let h9 := neg h (eq6617 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_5_z_us r 4 2 h17)
    (cut0_7_z_5s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_7_z_5s r 0 h10)
    (cut2_4_z_7s r 0 h9)
    (cut5_0_z_us r 2 4 h23)
    (cut5_2_z_us r 2 0 h20)
    (cut5_7_z_us r 2 5 h14)
    (cut5_4_z_7s r 2 h5)
    (cut7_0_z_us r 5 4 h22)
    (cut7_2_z_us r 5 0 h19)
    (cut7_5_z_us r 5 2 h15)
    (cut7_4_z_us r 5 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_2_7_us r 0 h8)
    (cut4_5_7_us r 2 h6)
    (cut4_7_z_5s r 7 h7)

theorem seed23140 (r : Model) : Yes (asgn r) (seeds 23140) :=
  moveClause r 23140 (sparseMask 0x3d018f038f03bd065506af06ed078107b1082d083d0a5d0a8b307d308330df30e730ef31293131316b316f334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_5_6_us r 2 h14)
    (cut0_7_6_5s r h7)
    (cut0_6_z_7s r 6 h11)
    (cut2_0_z_6s r 0 h15)
    (cut2_5_z_us r 0 2 h21)
    (cut2_7_z_5s r 0 h12)
    (cut2_6_z_7s r 0 h9)
    (cut5_0_z_6s r 2 h13)
    (cut5_2_z_us r 2 0 h23)
    (cut5_7_z_us r 2 5 h18)
    (cut5_6_z_7s r 2 h6)
    (cut7_0_z_us r 5 6 h24)
    (cut7_2_z_us r 5 0 h22)
    (cut7_5_z_us r 5 2 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut6_0_7_us r 6 h10)
    (cut6_2_7_us r 0 h8)
    (cut6_5_7_us r 2 h5)
    (cut6_7_z_us r 7 5 h17)

theorem seed23141 (r : Model) : Yes (asgn r) (seeds 23141) :=
  moveClause r 23141 (sparseMask 0x5101ab038f03bd03d1065506af06c107b1082d084b086d08ef0a5d0a8b3095309b30ef30f330fb31733177317933553357) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6871 r) rfl
  let h6 := neg h (eq6870 r) rfl
  let h7 := neg h (eq6632 r) rfl
  let h8 := neg h (eq6631 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h14)
    (cut0_5_8_us r 2 h11)
    (cut0_7_8_5s r h6)
    (cut0_8_z_7s r 8 h9)
    (cut2_0_z_8s r 0 h13)
    (cut2_5_z_us r 0 2 h20)
    (cut2_7_z_5s r 0 h12)
    (cut2_8_z_7s r 0 h8)
    (cut5_0_z_8s r 2 h10)
    (cut5_2_z_us r 2 0 h23)
    (cut5_7_z_us r 2 5 h17)
    (cut5_8_z_7s r 2 h5)
    (cut7_0_z_8s r 5 h7)
    (cut7_2_z_us r 5 0 h22)
    (cut7_5_z_us r 5 2 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_2_z_us r 7 0 h21)
    (cut8_5_z_us r 7 2 h18)
    (cut8_7_z_us r 7 5 h16)

theorem seed23142 (r : Model) : Yes (asgn r) (seeds 23142) :=
  moveClause r 23142 (sparseMask 0x5b01c0038f03bd03e2065506af06d007b1082d0856090509690a5d0a8b30a130a730ef30fd3105317d318131833359335b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6873 r) rfl
  let h6 := neg h (eq6872 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_5_9_us r 2 h11)
    (cut0_7_9_5s r h6)
    (cut0_9_z_7s r 9 h9)
    (cut2_0_z_9s r 0 h13)
    (cut2_5_z_us r 0 2 h18)
    (cut2_7_z_5s r 0 h12)
    (cut2_9_z_7s r 0 h8)
    (cut5_0_z_9s r 2 h10)
    (cut5_2_z_us r 2 0 h20)
    (cut5_7_z_us r 2 5 h16)
    (cut5_9_z_7s r 2 h5)
    (cut7_0_z_9s r 5 h7)
    (cut7_2_z_us r 5 0 h19)
    (cut7_5_z_us r 5 2 h17)
    (cut7_9_z_us r 5 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_2_z_up r 7 0 h22)
    (cut9_5_z_up r 7 2 h23)
    (cut9_7_z_up r 7 5 h24)

theorem seed23143 (r : Model) : Yes (asgn r) (seeds 23143) :=
  moveClause r 23143 (sparseMask 0x65038f03bd065506af07b1082d097909cd0a5d0a8b30ad30b330ef3107310f3187318b318d335d335f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6875 r) rfl
  let h6 := neg h (eq6874 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h14)
    (cut0_5_10_us r 2 h11)
    (cut0_7_10_5s r h6)
    (cut0_10_z_7s r 10 h9)
    (cut2_0_z_10s r 0 h13)
    (cut2_5_z_us r 0 2 h18)
    (cut2_7_z_5s r 0 h12)
    (cut2_10_z_7s r 0 h8)
    (cut5_0_z_10s r 2 h10)
    (cut5_2_z_us r 2 0 h20)
    (cut5_7_z_us r 2 5 h16)
    (cut5_10_z_7s r 2 h5)
    (cut7_0_z_10s r 5 h7)
    (cut7_2_z_us r 5 0 h19)
    (cut7_5_z_us r 5 2 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_5_z_up r 7 2)
    (cut10_7_z_up r 7 5)

theorem seed23144 (r : Model) : Yes (asgn r) (seeds 23144) :=
  moveClause r 23144 (sparseMask 0xa3014501ab01f102c30315038f03d10625065506c1086508d50a4f0a5d0a8b3093309930f530f730f9319f31a332673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_5_z_us r 1 2 h17)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_8_z_5s r 0 h9)
    (cut2_1_z_8s r 0 h5)
    (cut5_0_z_us r 2 1 h23)
    (cut5_2_z_us r 2 0 h19)
    (cut5_8_z_us r 2 5 h14)
    (cut5_1_z_8s r 2 h7)
    (cut8_0_z_us r 5 1 h22)
    (cut8_2_z_us r 5 0 h18)
    (cut8_5_z_us r 5 2 h15)
    (cut8_1_z_us r 5 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_2_8_us r 0 h6)
    (cut1_5_8_us r 2 h8)
    (cut1_8_z_5s r 8 h10)

theorem seed23145 (r : Model) : Yes (asgn r) (seeds 23145) :=
  moveClause r 23145 (sparseMask 0xa3014501ab0315038f03d1051b05db0625065506c1086508d509fd0a5d0a8b30c330c530f530f93199319d32b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6650 r) rfl
  let h9 := neg h (eq6648 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_5_z_us r 4 2 h17)
    (cut0_8_z_5s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_5_z_us r 0 2 h16)
    (cut2_8_z_5s r 0 h10)
    (cut2_4_z_8s r 0 h9)
    (cut5_0_z_us r 2 4 h23)
    (cut5_2_z_us r 2 0 h20)
    (cut5_8_z_us r 2 5 h14)
    (cut5_4_z_8s r 2 h5)
    (cut8_0_z_us r 5 4 h22)
    (cut8_2_z_us r 5 0 h19)
    (cut8_5_z_us r 5 2 h15)
    (cut8_4_z_us r 5 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_2_8_us r 0 h8)
    (cut4_5_8_us r 2 h6)
    (cut4_8_z_5s r 8 h7)

theorem seed23146 (r : Model) : Yes (asgn r) (seeds 23146) :=
  moveClause r 23146 (sparseMask 0x3d01ab038f03d1065506c106f30791086508d508e30a5d0a8b307d308330df30e730f93133313b31a931ad336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_5_6_us r 2 h14)
    (cut0_8_6_5s r h7)
    (cut0_6_z_8s r 6 h11)
    (cut2_0_z_6s r 0 h15)
    (cut2_5_z_us r 0 2 h21)
    (cut2_8_z_5s r 0 h12)
    (cut2_6_z_8s r 0 h9)
    (cut5_0_z_6s r 2 h13)
    (cut5_2_z_us r 2 0 h23)
    (cut5_8_z_us r 2 5 h18)
    (cut5_6_z_8s r 2 h6)
    (cut8_0_z_us r 5 6 h24)
    (cut8_2_z_us r 5 0 h22)
    (cut8_5_z_us r 5 2 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_0_8_us r 6 h10)
    (cut6_2_8_us r 0 h8)
    (cut6_5_8_us r 2 h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed23147 (r : Model) : Yes (asgn r) (seeds 23147) :=
  moveClause r 23147 (sparseMask 0x4701ab038f03d1065506c107bb084b086508d508ef0a5d0a8b3089308f30e930f130f93171317931b131b533673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_5_7_us r 2 h14)
    (cut0_8_7_5s r h7)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_5_z_us r 0 2 h21)
    (cut2_8_z_5s r 0 h12)
    (cut2_7_z_8s r 0 h9)
    (cut5_0_z_7s r 2 h13)
    (cut5_2_z_us r 2 0 h23)
    (cut5_8_z_us r 2 5 h18)
    (cut5_7_z_8s r 2 h6)
    (cut8_0_z_us r 5 7 h24)
    (cut8_2_z_us r 5 0 h22)
    (cut8_5_z_us r 5 2 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_2_8_us r 0 h8)
    (cut7_5_8_us r 2 h5)
    (cut7_8_z_us r 8 5 h17)

theorem seed23148 (r : Model) : Yes (asgn r) (seeds 23148) :=
  moveClause r 23148 (sparseMask 0x5b01aa01c0038f03d103e2065506c106d0086508d508f60909096e0a5d0a8b30a130a730f930fd310531b931bd336d336f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6883 r) rfl
  let h6 := neg h (eq6882 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6570 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h10)
    (cut0_8_9_5s r h6)
    (cut0_9_z_8s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h16)
    (cut2_8_z_5s r 0 h11)
    (cut2_9_z_8s r 0 h7)
    (cut5_0_z_9s r 2 h9)
    (cut5_2_z_us r 2 0 h18)
    (cut5_8_z_us r 2 5 h14)
    (cut5_9_z_8s r 2 h5)
    (cut8_0_z_9p r 5 h19)
    (cut8_2_z_us r 5 0 h17)
    (cut8_5_z_us r 5 2 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_2_z_up r 8 0 h21)
    (cut9_5_z_up r 8 2 h22)
    (cut9_8_z_up r 8 5 h23)

theorem seed23149 (r : Model) : Yes (asgn r) (seeds 23149) :=
  moveClause r 23149 (sparseMask 0xa3014501c001f702d40315038f03e20625065506d008fd09570a4f0a5d0a8b309f30a530ff3101310331d731db327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6573 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 5 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_5_z_us r 1 2 h16)
    (cut0_9_z_5s r 1 h11)
    (cut0_1_z_9s r 1 h13)
    (cut2_0_z_us r 0 1 h20)
    (cut2_5_z_us r 0 2 h15)
    (cut2_9_z_5s r 0 h9)
    (cut2_1_z_9s r 0 h5)
    (cut5_0_z_us r 2 1 h19)
    (cut5_2_z_us r 2 0 h17)
    (cut5_9_z_us r 2 5 h14)
    (cut5_1_z_9s r 2 h7)
    (cut9_0_z_up r 5 1 h21)
    (cut9_2_z_up r 5 0 h23)
    (cut9_5_z_up r 5 2 h24)
    (cut9_1_z_up r 5 9 h22)
    (cut1_0_9_us r 1 h12)
    (cut1_2_9_us r 0 h6)
    (cut1_5_9_us r 2 h8)
    (cut1_9_z_5s r 9 h10)

theorem seed23150 (r : Model) : Yes (asgn r) (seeds 23150) :=
  moveClause r 23150 (sparseMask 0xa3014501c00315038f03e2052105ec0625065506d008fd095709fd0a5d0a8b30c730c930ff310331d131d532b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h18)
    (cut0_5_z_us r 4 2 h16)
    (cut0_9_z_5s r 4 h11)
    (cut0_4_z_9s r 4 h13)
    (cut2_0_z_us r 0 4 h20)
    (cut2_5_z_us r 0 2 h15)
    (cut2_9_z_5s r 0 h10)
    (cut2_4_z_9s r 0 h9)
    (cut5_0_z_us r 2 4 h19)
    (cut5_2_z_us r 2 0 h17)
    (cut5_9_z_us r 2 5 h14)
    (cut5_4_z_9s r 2 h5)
    (cut9_0_z_up r 5 4 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_5_z_up r 5 2 h24)
    (cut9_4_z_up r 5 9 h23)
    (cut4_0_9_us r 4 h12)
    (cut4_2_9_us r 0 h8)
    (cut4_5_9_us r 2 h6)
    (cut4_9_z_5s r 9 h7)

theorem seed23151 (r : Model) : Yes (asgn r) (seeds 23151) :=
  moveClause r 23151 (sparseMask 0x3d01c0038f03e2065506d006f9079e08fd095709610a5d0a8b307d308330df30e73103313d314531e131e5337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_5_6_us r 2 h14)
    (cut0_9_6_5s r h7)
    (cut0_6_z_9s r 6 h11)
    (cut2_0_z_6s r 0 h15)
    (cut2_5_z_us r 0 2 h19)
    (cut2_9_z_5s r 0 h12)
    (cut2_6_z_9s r 0 h9)
    (cut5_0_z_6s r 2 h13)
    (cut5_2_z_us r 2 0 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut5_6_z_9s r 2 h6)
    (cut9_0_z_up r 5 6 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_5_z_up r 5 2 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_0_9_us r 6 h10)
    (cut6_2_9_us r 0 h8)
    (cut6_5_9_us r 2 h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed23152 (r : Model) : Yes (asgn r) (seeds 23152) :=
  moveClause r 23152 (sparseMask 0x4701c0038f03e2065506d007c1085608fd095709690a5d0a8b3089308f30e930f13103317b318331e931ed337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_5_7_us r 2 h14)
    (cut0_9_7_5s r h7)
    (cut0_7_z_9s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_5_z_us r 0 2 h19)
    (cut2_9_z_5s r 0 h12)
    (cut2_7_z_9s r 0 h9)
    (cut5_0_z_7s r 2 h13)
    (cut5_2_z_us r 2 0 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut5_7_z_9s r 2 h6)
    (cut9_0_z_up r 5 7 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_5_z_up r 5 2 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut7_0_9_us r 7 h10)
    (cut7_2_9_us r 0 h8)
    (cut7_5_9_us r 2 h5)
    (cut7_9_z_us r 9 5 h17)

theorem seed23153 (r : Model) : Yes (asgn r) (seeds 23153) :=
  moveClause r 23153 (sparseMask 0xa301450315038f041f06250655097109bf09e90a5d0a8b30af30b53109310d31fd3201323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h18)
    (cut0_5_z_us r 3 2 h16)
    (cut0_10_z_5s r 3 h11)
    (cut0_3_z_10s r 3 h13)
    (cut2_0_z_us r 0 3 h20)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h10)
    (cut2_3_z_10s r 0 h9)
    (cut5_0_z_us r 2 3 h19)
    (cut5_2_z_us r 2 0 h17)
    (cut5_10_z_us r 2 5 h14)
    (cut5_3_z_10s r 2 h5)
    (cut10_0_z_up r 5 3)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut3_0_10_us r 3 h12)
    (cut3_2_10_us r 0 h8)
    (cut3_5_10_us r 2 h6)
    (cut3_10_z_5s r 10 h7)

theorem seed23154 (r : Model) : Yes (asgn r) (seeds 23154) :=
  moveClause r 23154 (sparseMask 0xa301450315038f052706250655097109bf09fd0a5d0a8b30cb30cd3109310d3205320932b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h18)
    (cut0_5_z_us r 4 2 h16)
    (cut0_10_z_5s r 4 h11)
    (cut0_4_z_10s r 4 h13)
    (cut2_0_z_us r 0 4 h20)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h10)
    (cut2_4_z_10s r 0 h9)
    (cut5_0_z_us r 2 4 h19)
    (cut5_2_z_us r 2 0 h17)
    (cut5_10_z_us r 2 5 h14)
    (cut5_4_z_10s r 2 h5)
    (cut10_0_z_up r 5 4)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut4_0_10_us r 4 h12)
    (cut4_2_10_us r 0 h8)
    (cut4_5_10_us r 2 h6)
    (cut4_10_z_5s r 10 h7)

theorem seed23155 (r : Model) : Yes (asgn r) (seeds 23155) :=
  moveClause r 23155 (sparseMask 0x3d038f065506ff097109bf09c70a5d0a8b307d308330df30e7310d3147314f321532193389338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_5_6_us r 2 h14)
    (cut0_10_6_5s r h7)
    (cut0_6_z_10s r 6 h11)
    (cut2_0_z_6s r 0 h15)
    (cut2_5_z_us r 0 2 h19)
    (cut2_10_z_5s r 0 h12)
    (cut2_6_z_10s r 0 h9)
    (cut5_0_z_6s r 2 h13)
    (cut5_2_z_us r 2 0 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut5_6_z_10s r 2 h6)
    (cut10_0_z_up r 5 6)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h10)
    (cut6_2_10_us r 0 h8)
    (cut6_5_10_us r 2 h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed23156 (r : Model) : Yes (asgn r) (seeds 23156) :=
  moveClause r 23156 (sparseMask 0x47038f065507c7097109bf09cd0a5d0a8b3089308f30e930f1310d3185318d321d3221338f33913393) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6901 r) rfl
  let h6 := neg h (eq6900 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_5_7_us r 2 h14)
    (cut0_10_7_5s r h7)
    (cut0_7_z_10s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_5_z_us r 0 2 h19)
    (cut2_10_z_5s r 0 h12)
    (cut2_7_z_10s r 0 h9)
    (cut5_0_z_7s r 2 h13)
    (cut5_2_z_us r 2 0 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut5_7_z_10s r 2 h6)
    (cut10_0_z_up r 5 7)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut7_0_10_us r 7 h10)
    (cut7_2_10_us r 0 h8)
    (cut7_5_10_us r 2 h5)
    (cut7_10_z_us r 10 5 h17)

theorem seed23157 (r : Model) : Yes (asgn r) (seeds 23157) :=
  moveClause r 23157 (sparseMask 0x5101a6038f03ce065506be0879097109bf09d00a5d0a8b3095309b30f330fb310d31bf322533953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTest r.q 0 2 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_5_8_us r 2 h11)
    (cut0_10_8_5s r h6)
    (cut0_8_z_10s r 8 h8)
    (cut2_0_z_8s r 0 h12)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h9)
    (cut2_8_z_10s r 0 h7)
    (cut5_0_z_8s r 2 h10)
    (cut5_2_z_us r 2 0 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut5_8_z_10s r 2 h5)
    (cut10_0_z_up r 5 8)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h17)
    (cut8_2_10_up r 0 h18)
    (cut8_5_10_up r 2 h19)
    (cut8_10_z_up r 10 5 h20)

theorem seed23158 (r : Model) : Yes (asgn r) (seeds 23158) :=
  moveClause r 23158 (sparseMask 0x5b038f0655090f097109bf0a5d0a8b30a130a730fd3105310d31f332293399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTest r.q 0 2 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h11)
    (cut0_10_9_5s r h6)
    (cut0_9_z_10s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h9)
    (cut2_9_z_10s r 0 h7)
    (cut5_0_z_9s r 2 h10)
    (cut5_2_z_us r 2 0 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut5_9_z_10s r 2 h5)
    (cut10_0_z_up r 5 9)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)

theorem seed23167 (r : Model) : Yes (asgn r) (seeds 23167) :=
  moveClause r 23167 (sparseMask 0x6900a3016d0201022302990315033103a7040704af07030719072f07450a4f0a5d0a970ac3307f30853111311331153117) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6583 r) rfl
  let h6 := neg h (eq6582 r) rfl
  let h7 := neg h (eq6581 r) rfl
  let h8 := neg h (eq6580 r) rfl
  let h9 := neg h (eq6510 r) rfl
  let h10 := neg h (eq6507 r) rfl
  let h11 := neg h (eq932 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq601 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 6 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_6_z_us r 1 2 h14)
    (cut0_3_z_6s r 1 h10)
    (cut0_1_z_us r 1 3 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_6_z_us r 0 2 h12)
    (cut2_3_z_6s r 0 h7)
    (cut2_1_z_us r 0 3 h20)
    (cut6_0_z_us r 2 1 h22)
    (cut6_2_z_us r 2 0 h16)
    (cut6_3_z_us r 2 6 h15)
    (cut6_1_z_us r 2 3 h19)
    (cut3_0_6_us r 1 h9)
    (cut3_2_6_us r 0 h5)
    (cut3_6_z_us r 6 2 h11)
    (cut3_1_6_us r 3 h6)
    (cut1_0_z_us r 3 1 h24)
    (cut1_2_z_us r 3 0 h17)
    (cut1_6_z_us r 3 2 h13)
    (cut1_3_z_6s r 3 h8)

theorem seed23168 (r : Model) : Yes (asgn r) (seeds 23168) :=
  moveClause r 23168 (sparseMask 0x5b01c003a703e2040704af04ea072f0745079e0913092f09610a5d0a970b1130a130a731133117313d3145324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6919 r) rfl
  let h6 := neg h (eq6918 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h9)
    (cut0_3_9_6s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut2_3_z_6s r 0 h11)
    (cut2_9_z_us r 0 3 h15)
    (cut6_0_z_9s r 2 h8)
    (cut6_2_z_us r 2 0 h20)
    (cut6_3_z_us r 2 6 h19)
    (cut6_9_z_us r 2 3 h14)
    (cut3_0_6_9s r h5)
    (cut3_2_6_us r 0 h10)
    (cut3_6_z_us r 6 2 h17)
    (cut3_9_6_us r 3 h7)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_6_z_up r 3 2 h24)
    (cut9_3_z_up r 3 6 h23)

theorem seed23169 (r : Model) : Yes (asgn r) (seeds 23169) :=
  moveClause r 23169 (sparseMask 0x6503a7040704af072f07450985099d09c70a5d0a970b1530ad30b3311331173147314f324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 0 2 6 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_6_10_us r 2 h9)
    (cut0_3_10_6s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut2_0_z_10s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut2_3_z_6s r 0 h11)
    (cut2_10_z_us r 0 3 h15)
    (cut6_0_z_10s r 2 h8)
    (cut6_2_z_us r 2 0 h20)
    (cut6_3_z_us r 2 6 h19)
    (cut6_10_z_us r 2 3 h14)
    (cut3_0_6_10s r h5)
    (cut3_2_6_us r 0 h10)
    (cut3_6_z_us r 6 2 h17)
    (cut3_10_6_us r 3 h7)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_6_z_up r 3 2)
    (cut10_3_z_up r 3 6)

theorem seed23170 (r : Model) : Yes (asgn r) (seeds 23170) :=
  moveClause r 23170 (sparseMask 0x6900a3016d0201022302990315033103a7050f05b107030719072f075b0a4f0a5d0a970b2530bb30bd3119311b311d311f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6587 r) rfl
  let h6 := neg h (eq6586 r) rfl
  let h7 := neg h (eq6585 r) rfl
  let h8 := neg h (eq6584 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 6 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_6_z_us r 1 2 h14)
    (cut0_4_z_6s r 1 h10)
    (cut0_1_z_us r 1 4 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_6_z_us r 0 2 h12)
    (cut2_4_z_6s r 0 h7)
    (cut2_1_z_us r 0 4 h20)
    (cut6_0_z_us r 2 1 h22)
    (cut6_2_z_us r 2 0 h16)
    (cut6_4_z_us r 2 6 h15)
    (cut6_1_z_us r 2 4 h19)
    (cut4_0_6_us r 1 h9)
    (cut4_2_6_us r 0 h5)
    (cut4_6_z_us r 6 2 h11)
    (cut4_1_6_us r 4 h6)
    (cut1_0_z_us r 4 1 h24)
    (cut1_2_z_us r 4 0 h17)
    (cut1_6_z_us r 4 2 h13)
    (cut1_4_z_6s r 4 h8)

theorem seed23171 (r : Model) : Yes (asgn r) (seeds 23171) :=
  moveClause r 23171 (sparseMask 0xa300dd016d0315035303a70423045b04af050f05b10703072f0745075b09e90a5d0a970b4130bb30bd311b311f32413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6587 r) rfl
  let h8 := neg h (eq6585 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_6_z_us r 3 2 h14)
    (cut0_4_z_6s r 3 h10)
    (cut0_3_z_us r 3 4 h18)
    (cut2_0_z_us r 0 3 h24)
    (cut2_6_z_us r 0 2 h13)
    (cut2_4_z_6s r 0 h8)
    (cut2_3_z_us r 0 4 h17)
    (cut6_0_z_us r 2 3 h22)
    (cut6_2_z_us r 2 0 h19)
    (cut6_4_z_us r 2 6 h15)
    (cut6_3_z_us r 2 4 h16)
    (cut4_0_6_us r 3 h9)
    (cut4_2_6_us r 0 h7)
    (cut4_6_z_us r 6 2 h11)
    (cut4_3_6_us r 4 h5)
    (cut3_0_z_us r 4 3 h23)
    (cut3_2_z_us r 4 0 h20)
    (cut3_6_z_us r 4 2 h12)
    (cut3_4_z_6s r 4 h6)

theorem seed23172 (r : Model) : Yes (asgn r) (seeds 23172) :=
  moveClause r 23172 (sparseMask 0x330145016d038f03a7050f05b106250655069b072f075b076f0a5d0a970b4d3071307730e1311b311f32b932bb332b332d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6850 r) rfl
  let h6 := neg h (eq6849 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6587 r) rfl
  let h10 := neg h (eq6585 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 2 6 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_5_us r 0 h13)
    (cut0_6_5_us r 2 h11)
    (cut0_4_5_6s r h6)
    (cut0_5_z_us r 5 4 h19)
    (cut2_0_z_5s r 0 h12)
    (cut2_6_z_us r 0 2 h16)
    (cut2_4_z_6s r 0 h10)
    (cut2_5_z_us r 0 4 h18)
    (cut6_0_z_us r 2 5 h23)
    (cut6_2_z_us r 2 0 h21)
    (cut6_4_z_us r 2 6 h20)
    (cut6_5_z_us r 2 4 h17)
    (cut4_0_6_5s r h5)
    (cut4_2_6_us r 0 h9)
    (cut4_6_z_us r 6 2 h15)
    (cut4_5_6_us r 4 h8)
    (cut5_0_z_us r 4 5 h24)
    (cut5_2_z_us r 4 0 h22)
    (cut5_6_z_us r 4 2 h14)
    (cut5_4_z_6s r 4 h7)

theorem seed23173 (r : Model) : Yes (asgn r) (seeds 23173) :=
  moveClause r 23173 (sparseMask 0x47018f03a703bd050f05b105c7072f075b078107cb07f3083d0a5d0a970b633089308f311b311f3129313132bd33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 6 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_6_7_us r 2 h9)
    (cut0_4_7_6s r h6)
    (cut0_7_z_us r 7 4 h16)
    (cut2_0_z_7s r 0 h12)
    (cut2_6_z_us r 0 2 h19)
    (cut2_4_z_6s r 0 h11)
    (cut2_7_z_us r 0 4 h15)
    (cut6_0_z_7s r 2 h8)
    (cut6_2_z_us r 2 0 h23)
    (cut6_4_z_us r 2 6 h21)
    (cut6_7_z_us r 2 4 h14)
    (cut4_0_6_7s r h5)
    (cut4_2_6_us r 0 h10)
    (cut4_6_z_us r 6 2 h18)
    (cut4_7_6_us r 4 h7)
    (cut7_0_z_us r 4 7 h24)
    (cut7_2_z_us r 4 0 h22)
    (cut7_6_z_us r 4 2 h17)
    (cut7_4_z_us r 4 6 h20)

theorem seed23174 (r : Model) : Yes (asgn r) (seeds 23174) :=
  moveClause r 23174 (sparseMask 0x5101ab03a703d1050f05b105db072f075b0791087d08a108e30a5d0a970b6b3095309b311b311f3133313b32bf33c133c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6925 r) rfl
  let h6 := neg h (eq6924 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 6 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_6_8_us r 2 h9)
    (cut0_4_8_6s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut2_0_z_8s r 0 h12)
    (cut2_6_z_us r 0 2 h19)
    (cut2_4_z_6s r 0 h11)
    (cut2_8_z_us r 0 4 h15)
    (cut6_0_z_8s r 2 h8)
    (cut6_2_z_us r 2 0 h23)
    (cut6_4_z_us r 2 6 h21)
    (cut6_8_z_us r 2 4 h14)
    (cut4_0_6_8s r h5)
    (cut4_2_6_us r 0 h10)
    (cut4_6_z_us r 6 2 h18)
    (cut4_8_6_us r 4 h7)
    (cut8_0_z_us r 4 8 h24)
    (cut8_2_z_us r 4 0 h22)
    (cut8_6_z_us r 4 2 h17)
    (cut8_4_z_us r 4 6 h20)

theorem seed23175 (r : Model) : Yes (asgn r) (seeds 23175) :=
  moveClause r 23175 (sparseMask 0x5b01c003a703e2050f05b105ec072f075b079e0913092f09610a5d0a970b7130a130a7311b311f313d314532c133c533c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6927 r) rfl
  let h6 := neg h (eq6926 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h9)
    (cut0_4_9_6s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut2_4_z_6s r 0 h11)
    (cut2_9_z_us r 0 4 h15)
    (cut6_0_z_9s r 2 h8)
    (cut6_2_z_us r 2 0 h20)
    (cut6_4_z_us r 2 6 h19)
    (cut6_9_z_us r 2 4 h14)
    (cut4_0_6_9s r h5)
    (cut4_2_6_us r 0 h10)
    (cut4_6_z_us r 6 2 h17)
    (cut4_9_6_us r 4 h7)
    (cut9_0_z_up r 4 9 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_6_z_up r 4 2 h24)
    (cut9_4_z_up r 4 6 h23)

theorem seed23176 (r : Model) : Yes (asgn r) (seeds 23176) :=
  moveClause r 23176 (sparseMask 0xa3016d01df0299031503a70609069b0703072f076f0a4f0a5d0a97306f307530df30e330e73121312331253127322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6588 r) rfl
  let h11 := neg h (eq6559 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h21)
    (cut0_6_z_us r 1 2 h18)
    (cut0_5_z_6s r 1 h13)
    (cut0_1_z_5s r 1 h15)
    (cut2_0_z_us r 0 1 h24)
    (cut2_6_z_us r 0 2 h17)
    (cut2_5_z_6s r 0 h9)
    (cut2_1_z_5s r 0 h5)
    (cut6_0_z_us r 2 1 h23)
    (cut6_2_z_us r 2 0 h20)
    (cut6_5_z_us r 2 6 h19)
    (cut6_1_z_us r 2 5 h22)
    (cut5_0_6_us r 1 h11)
    (cut5_2_6_us r 0 h7)
    (cut5_6_z_us r 6 2 h16)
    (cut5_1_6_us r 5 h8)
    (cut1_0_5_us r 1 h14)
    (cut1_2_5_us r 0 h6)
    (cut1_6_5_us r 2 h12)
    (cut1_5_z_6s r 5 h10)

theorem seed23177 (r : Model) : Yes (asgn r) (seeds 23177) :=
  moveClause r 23177 (sparseMask 0xa3016d031503a7040104af0609069b0703072f076f09e90a5d0a973073307930d130d530df30e731233127323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_6_z_us r 3 2 h18)
    (cut0_5_z_6s r 3 h11)
    (cut0_3_z_5s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_6_z_us r 0 2 h17)
    (cut2_5_z_6s r 0 h9)
    (cut2_3_z_5s r 0 h13)
    (cut6_0_z_us r 2 3 h23)
    (cut6_2_z_us r 2 0 h21)
    (cut6_5_z_us r 2 6 h19)
    (cut6_3_z_us r 2 5 h20)
    (cut5_0_6_us r 3 h10)
    (cut5_2_6_us r 0 h8)
    (cut5_6_z_us r 6 2 h16)
    (cut5_3_6_us r 5 h5)
    (cut3_0_5_us r 3 h14)
    (cut3_2_5_us r 0 h12)
    (cut3_6_5_us r 2 h7)
    (cut3_5_z_6s r 5 h6)

theorem seed23178 (r : Model) : Yes (asgn r) (seeds 23178) :=
  moveClause r 23178 (sparseMask 0x47018f03a703bd0609069b06af072f076f078107b1083d0a5d0a973089308f30eb30ef3123312731293131334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_6_7_us r 2 h9)
    (cut0_5_7_6s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut2_0_z_7s r 0 h14)
    (cut2_6_z_us r 0 2 h19)
    (cut2_5_z_6s r 0 h11)
    (cut2_7_z_5s r 0 h12)
    (cut6_0_z_7s r 2 h8)
    (cut6_2_z_us r 2 0 h23)
    (cut6_5_z_us r 2 6 h21)
    (cut6_7_z_us r 2 5 h16)
    (cut5_0_6_7s r h5)
    (cut5_2_6_us r 0 h10)
    (cut5_6_z_us r 6 2 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_0_z_us r 5 7 h24)
    (cut7_2_z_us r 5 0 h22)
    (cut7_6_z_us r 5 2 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed23179 (r : Model) : Yes (asgn r) (seeds 23179) :=
  moveClause r 23179 (sparseMask 0x5b01c003a703e20609069b06d0072f076f079e08fd09610a5d0a9730a130a730ff310331233127313d3145334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h15)
    (cut0_6_9_us r 2 h9)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut2_0_z_9s r 0 h14)
    (cut2_6_z_us r 0 2 h18)
    (cut2_5_z_6s r 0 h11)
    (cut2_9_z_5s r 0 h12)
    (cut6_0_z_9s r 2 h8)
    (cut6_2_z_us r 2 0 h20)
    (cut6_5_z_us r 2 6 h19)
    (cut6_9_z_us r 2 5 h16)
    (cut5_0_6_9s r h5)
    (cut5_2_6_us r 0 h10)
    (cut5_6_z_us r 6 2 h17)
    (cut5_9_6_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_6_z_up r 5 2 h24)
    (cut9_5_z_up r 5 6 h23)

theorem seed23180 (r : Model) : Yes (asgn r) (seeds 23180) :=
  moveClause r 23180 (sparseMask 0x6503a70609069b072f076f097109c70a5d0a9730ad30b33109310d312331273147314f334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 0 2 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h15)
    (cut0_6_10_us r 2 h9)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut2_0_z_10s r 0 h14)
    (cut2_6_z_us r 0 2 h18)
    (cut2_5_z_6s r 0 h11)
    (cut2_10_z_5s r 0 h12)
    (cut6_0_z_10s r 2 h8)
    (cut6_2_z_us r 2 0 h20)
    (cut6_5_z_us r 2 6 h19)
    (cut6_10_z_us r 2 5 h16)
    (cut5_0_6_10s r h5)
    (cut5_2_6_us r 0 h10)
    (cut5_6_z_us r 6 2 h17)
    (cut5_10_6_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)

theorem seed23181 (r : Model) : Yes (asgn r) (seeds 23181) :=
  moveClause r 23181 (sparseMask 0xa3016d018f01eb02af031503a703bd0703072f078107b5083d0a4f0a5d0a973087308d312b312d312f3169316d32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_6_z_us r 1 2 h17)
    (cut0_7_z_6s r 1 h11)
    (cut0_1_z_7s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_7_z_6s r 0 h9)
    (cut2_1_z_7s r 0 h5)
    (cut6_0_z_us r 2 1 h23)
    (cut6_2_z_us r 2 0 h19)
    (cut6_7_z_us r 2 6 h14)
    (cut6_1_z_7s r 2 h7)
    (cut7_0_z_us r 6 1 h22)
    (cut7_2_z_us r 6 0 h18)
    (cut7_6_z_us r 6 2 h15)
    (cut7_1_z_us r 6 7 h21)
    (cut1_0_7_us r 1 h12)
    (cut1_2_7_us r 0 h6)
    (cut1_6_7_us r 2 h8)
    (cut1_7_z_6s r 7 h10)

theorem seed23182 (r : Model) : Yes (asgn r) (seeds 23182) :=
  moveClause r 23182 (sparseMask 0xa3016d018f031503a703bd040d04c50703072f078107b5083d09e90a5d0a97308b3091312b312f315331573249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6613 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_6_z_us r 3 2 h17)
    (cut0_7_z_6s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut2_0_z_us r 0 3 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_7_z_6s r 0 h10)
    (cut2_3_z_7s r 0 h9)
    (cut6_0_z_us r 2 3 h23)
    (cut6_2_z_us r 2 0 h20)
    (cut6_7_z_us r 2 6 h14)
    (cut6_3_z_7s r 2 h5)
    (cut7_0_z_us r 6 3 h22)
    (cut7_2_z_us r 6 0 h19)
    (cut7_6_z_us r 6 2 h15)
    (cut7_3_z_us r 6 7 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_2_7_us r 0 h8)
    (cut3_6_7_us r 2 h6)
    (cut3_7_z_6s r 7 h7)

theorem seed23183 (r : Model) : Yes (asgn r) (seeds 23183) :=
  moveClause r 23183 (sparseMask 0xa3016d018f031503a703bd051505c70703072f078107b5083d09fd0a5d0a9730bf30c1312b312f315b315f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6619 r) rfl
  let h9 := neg h (eq6617 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_6_z_us r 4 2 h17)
    (cut0_7_z_6s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_7_z_6s r 0 h10)
    (cut2_4_z_7s r 0 h9)
    (cut6_0_z_us r 2 4 h23)
    (cut6_2_z_us r 2 0 h20)
    (cut6_7_z_us r 2 6 h14)
    (cut6_4_z_7s r 2 h5)
    (cut7_0_z_us r 6 4 h22)
    (cut7_2_z_us r 6 0 h19)
    (cut7_6_z_us r 6 2 h15)
    (cut7_4_z_us r 6 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_2_7_us r 0 h8)
    (cut4_6_7_us r 2 h6)
    (cut4_7_z_6s r 7 h7)

theorem seed23184 (r : Model) : Yes (asgn r) (seeds 23184) :=
  moveClause r 23184 (sparseMask 0x33016d018f03a703bd060f06af072f078107b5083d0a5d0a973071307730e130e930f1312f316331673341334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6621 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h16)
    (cut0_6_5_us r 2 h14)
    (cut0_7_5_6s r h7)
    (cut0_5_z_7s r 5 h13)
    (cut2_0_z_5s r 0 h15)
    (cut2_6_z_us r 0 2 h19)
    (cut2_7_z_6s r 0 h11)
    (cut2_5_z_7s r 0 h10)
    (cut6_0_z_us r 2 5 h24)
    (cut6_2_z_us r 2 0 h22)
    (cut6_7_z_us r 2 6 h17)
    (cut6_5_z_7s r 2 h5)
    (cut7_0_z_us r 6 5 h23)
    (cut7_2_z_us r 6 0 h21)
    (cut7_6_z_us r 6 2 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_2_7_us r 0 h9)
    (cut5_6_7_us r 2 h6)
    (cut5_7_z_6s r 7 h8)

theorem seed23185 (r : Model) : Yes (asgn r) (seeds 23185) :=
  moveClause r 23185 (sparseMask 0x5101ab03a703bd03d1072f0781079107b5083d084b086d08ef0a5d0a973095309b312f3133313b31733177317933dd33df) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6939 r) rfl
  let h6 := neg h (eq6938 r) rfl
  let h7 := neg h (eq6632 r) rfl
  let h8 := neg h (eq6631 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq921 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h14)
    (cut0_6_8_us r 2 h11)
    (cut0_7_8_6s r h6)
    (cut0_8_z_7s r 8 h9)
    (cut2_0_z_8s r 0 h13)
    (cut2_6_z_us r 0 2 h20)
    (cut2_7_z_6s r 0 h12)
    (cut2_8_z_7s r 0 h8)
    (cut6_0_z_8s r 2 h10)
    (cut6_2_z_us r 2 0 h23)
    (cut6_7_z_us r 2 6 h17)
    (cut6_8_z_7s r 2 h5)
    (cut7_0_z_8s r 6 h7)
    (cut7_2_z_us r 6 0 h22)
    (cut7_6_z_us r 6 2 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_2_z_us r 7 0 h21)
    (cut8_6_z_us r 7 2 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed23186 (r : Model) : Yes (asgn r) (seeds 23186) :=
  moveClause r 23186 (sparseMask 0x5b01c003a703bd03e2072f0781079e07b5083d0856090509690a5d0a9730a130a7312f313d3145317d3181318333e133e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6941 r) rfl
  let h6 := neg h (eq6940 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_6_9_us r 2 h11)
    (cut0_7_9_6s r h6)
    (cut0_9_z_7s r 9 h9)
    (cut2_0_z_9s r 0 h13)
    (cut2_6_z_us r 0 2 h18)
    (cut2_7_z_6s r 0 h12)
    (cut2_9_z_7s r 0 h8)
    (cut6_0_z_9s r 2 h10)
    (cut6_2_z_us r 2 0 h20)
    (cut6_7_z_us r 2 6 h16)
    (cut6_9_z_7s r 2 h5)
    (cut7_0_z_9s r 6 h7)
    (cut7_2_z_us r 6 0 h19)
    (cut7_6_z_us r 6 2 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_2_z_up r 7 0 h22)
    (cut9_6_z_up r 7 2 h23)
    (cut9_7_z_up r 7 6 h24)

theorem seed23187 (r : Model) : Yes (asgn r) (seeds 23187) :=
  moveClause r 23187 (sparseMask 0xa3016d01ab01f102c3031503a703d10703072f0791086908e30a4f0a5d0a973093309931353137313931a731ab32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_6_z_us r 1 2 h17)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_8_z_6s r 0 h9)
    (cut2_1_z_8s r 0 h5)
    (cut6_0_z_us r 2 1 h23)
    (cut6_2_z_us r 2 0 h19)
    (cut6_8_z_us r 2 6 h14)
    (cut6_1_z_8s r 2 h7)
    (cut8_0_z_us r 6 1 h22)
    (cut8_2_z_us r 6 0 h18)
    (cut8_6_z_us r 6 2 h15)
    (cut8_1_z_us r 6 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_2_8_us r 0 h6)
    (cut1_6_8_us r 2 h8)
    (cut1_8_z_6s r 8 h10)

theorem seed23188 (r : Model) : Yes (asgn r) (seeds 23188) :=
  moveClause r 23188 (sparseMask 0xa3016d01ab031503a703d1041304d90703072f0791086908e309e90a5d0a973097309d3135313931913195324b32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_6_z_us r 3 2 h17)
    (cut0_8_z_6s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut2_0_z_us r 0 3 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_8_z_6s r 0 h10)
    (cut2_3_z_8s r 0 h9)
    (cut6_0_z_us r 2 3 h23)
    (cut6_2_z_us r 2 0 h20)
    (cut6_8_z_us r 2 6 h14)
    (cut6_3_z_8s r 2 h5)
    (cut8_0_z_us r 6 3 h22)
    (cut8_2_z_us r 6 0 h19)
    (cut8_6_z_us r 6 2 h15)
    (cut8_3_z_us r 6 8 h18)
    (cut3_0_8_us r 3 h12)
    (cut3_2_8_us r 0 h8)
    (cut3_6_8_us r 2 h6)
    (cut3_8_z_6s r 8 h7)

theorem seed23189 (r : Model) : Yes (asgn r) (seeds 23189) :=
  moveClause r 23189 (sparseMask 0xa3016d01ab031503a703d1051b05db0703072f0791086908e309fd0a5d0a9730c330c5313531393199319d32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6650 r) rfl
  let h9 := neg h (eq6648 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h21)
    (cut0_6_z_us r 4 2 h17)
    (cut0_8_z_6s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_6_z_us r 0 2 h16)
    (cut2_8_z_6s r 0 h10)
    (cut2_4_z_8s r 0 h9)
    (cut6_0_z_us r 2 4 h23)
    (cut6_2_z_us r 2 0 h20)
    (cut6_8_z_us r 2 6 h14)
    (cut6_4_z_8s r 2 h5)
    (cut8_0_z_us r 6 4 h22)
    (cut8_2_z_us r 6 0 h19)
    (cut8_6_z_us r 6 2 h15)
    (cut8_4_z_us r 6 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_2_8_us r 0 h8)
    (cut4_6_8_us r 2 h6)
    (cut4_8_z_6s r 8 h7)

theorem seed23190 (r : Model) : Yes (asgn r) (seeds 23190) :=
  moveClause r 23190 (sparseMask 0x33016d01ab03a703d1061506c1072f0791086908e30a5d0a973071307730e130f330fb313931a131a53345336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h16)
    (cut0_6_5_us r 2 h14)
    (cut0_8_5_6s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut2_0_z_5s r 0 h15)
    (cut2_6_z_us r 0 2 h19)
    (cut2_8_z_6s r 0 h11)
    (cut2_5_z_8s r 0 h10)
    (cut6_0_z_us r 2 5 h24)
    (cut6_2_z_us r 2 0 h22)
    (cut6_8_z_us r 2 6 h17)
    (cut6_5_z_8s r 2 h5)
    (cut8_0_z_us r 6 5 h23)
    (cut8_2_z_us r 6 0 h21)
    (cut8_6_z_us r 6 2 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_2_8_us r 0 h9)
    (cut5_6_8_us r 2 h6)
    (cut5_8_z_6s r 8 h8)

theorem seed23191 (r : Model) : Yes (asgn r) (seeds 23191) :=
  moveClause r 23191 (sparseMask 0x4701ab03a703d1072f079107bb084b086908e308ef0a5d0a973089308f3129313131393171317931b131b533e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq921 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_6_7_us r 2 h14)
    (cut0_8_7_6s r h7)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_6_z_us r 0 2 h21)
    (cut2_8_z_6s r 0 h12)
    (cut2_7_z_8s r 0 h9)
    (cut6_0_z_7s r 2 h13)
    (cut6_2_z_us r 2 0 h23)
    (cut6_8_z_us r 2 6 h18)
    (cut6_7_z_8s r 2 h6)
    (cut8_0_z_us r 6 7 h24)
    (cut8_2_z_us r 6 0 h22)
    (cut8_6_z_us r 6 2 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_2_8_us r 0 h8)
    (cut7_6_8_us r 2 h5)
    (cut7_8_z_us r 8 6 h17)

theorem seed23192 (r : Model) : Yes (asgn r) (seeds 23192) :=
  moveClause r 23192 (sparseMask 0x5b01aa01c003a703d103e2072f0791079e086908e308f60909096e0a5d0a9730a130a73139313d314531b931bd33ef33f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6948 r) rfl
  let h6 := neg h (eq6947 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6602 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h10)
    (cut0_8_9_6s r h6)
    (cut0_9_z_8s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h16)
    (cut2_8_z_6s r 0 h11)
    (cut2_9_z_8s r 0 h7)
    (cut6_0_z_9s r 2 h9)
    (cut6_2_z_us r 2 0 h18)
    (cut6_8_z_us r 2 6 h14)
    (cut6_9_z_8s r 2 h5)
    (cut8_0_z_9p r 6 h19)
    (cut8_2_z_us r 6 0 h17)
    (cut8_6_z_us r 6 2 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_2_z_up r 8 0 h21)
    (cut9_6_z_up r 8 2 h22)
    (cut9_8_z_up r 8 6 h23)

theorem seed23193 (r : Model) : Yes (asgn r) (seeds 23193) :=
  moveClause r 23193 (sparseMask 0x6501a603a703d1072f0791086908e3097d09d00a5d0a9730ad30b331393147314f31c131c533f333f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6950 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6607 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_6_10_us r 2 h10)
    (cut0_8_10_6s r h6)
    (cut0_10_z_8s r 10 h8)
    (cut2_0_z_10s r 0 h12)
    (cut2_6_z_us r 0 2 h16)
    (cut2_8_z_6s r 0 h11)
    (cut2_10_z_8s r 0 h7)
    (cut6_0_z_10s r 2 h9)
    (cut6_2_z_us r 2 0 h18)
    (cut6_8_z_us r 2 6 h14)
    (cut6_10_z_8s r 2 h5)
    (cut8_0_z_10p r 6 h19)
    (cut8_2_z_us r 6 0 h17)
    (cut8_6_z_us r 6 2 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)

theorem seed23194 (r : Model) : Yes (asgn r) (seeds 23194) :=
  moveClause r 23194 (sparseMask 0xa3016d01c001f702d4031503a703e20703072f079e090109610a4f0a5d0a97309f30a5313f3141314331df31e3327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_6_z_us r 1 2 h16)
    (cut0_9_z_6s r 1 h11)
    (cut0_1_z_9s r 1 h13)
    (cut2_0_z_us r 0 1 h20)
    (cut2_6_z_us r 0 2 h15)
    (cut2_9_z_6s r 0 h9)
    (cut2_1_z_9s r 0 h5)
    (cut6_0_z_us r 2 1 h19)
    (cut6_2_z_us r 2 0 h17)
    (cut6_9_z_us r 2 6 h14)
    (cut6_1_z_9s r 2 h7)
    (cut9_0_z_up r 6 1 h21)
    (cut9_2_z_up r 6 0 h23)
    (cut9_6_z_up r 6 2 h24)
    (cut9_1_z_up r 6 9 h22)
    (cut1_0_9_us r 1 h12)
    (cut1_2_9_us r 0 h6)
    (cut1_6_9_us r 2 h8)
    (cut1_9_z_6s r 9 h10)

theorem seed23195 (r : Model) : Yes (asgn r) (seeds 23195) :=
  moveClause r 23195 (sparseMask 0xa3016d01c0031503a703e2052105ec0703072f079e0901096109fd0a5d0a9730c730c9313f314331d131d532c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h18)
    (cut0_6_z_us r 4 2 h16)
    (cut0_9_z_6s r 4 h11)
    (cut0_4_z_9s r 4 h13)
    (cut2_0_z_us r 0 4 h20)
    (cut2_6_z_us r 0 2 h15)
    (cut2_9_z_6s r 0 h10)
    (cut2_4_z_9s r 0 h9)
    (cut6_0_z_us r 2 4 h19)
    (cut6_2_z_us r 2 0 h17)
    (cut6_9_z_us r 2 6 h14)
    (cut6_4_z_9s r 2 h5)
    (cut9_0_z_up r 6 4 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_6_z_up r 6 2 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut4_0_9_us r 4 h12)
    (cut4_2_9_us r 0 h8)
    (cut4_6_9_us r 2 h6)
    (cut4_9_z_6s r 9 h7)

theorem seed23196 (r : Model) : Yes (asgn r) (seeds 23196) :=
  moveClause r 23196 (sparseMask 0x33016d01c003a703e2061b06d0072f079e090109610a5d0a973071307730e130fd3105314331d931dd3349337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h16)
    (cut0_6_5_us r 2 h14)
    (cut0_9_5_6s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut2_0_z_5s r 0 h15)
    (cut2_6_z_us r 0 2 h18)
    (cut2_9_z_6s r 0 h11)
    (cut2_5_z_9s r 0 h10)
    (cut6_0_z_us r 2 5 h20)
    (cut6_2_z_us r 2 0 h19)
    (cut6_9_z_us r 2 6 h17)
    (cut6_5_z_9s r 2 h5)
    (cut9_0_z_up r 6 5 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_6_z_up r 6 2 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut5_0_9_us r 5 h12)
    (cut5_2_9_us r 0 h9)
    (cut5_6_9_us r 2 h6)
    (cut5_9_z_6s r 9 h8)

theorem seed23197 (r : Model) : Yes (asgn r) (seeds 23197) :=
  moveClause r 23197 (sparseMask 0x4701c003a703e2072f079e07c108560901096109690a5d0a973089308f312931313143317b318331e931ed33f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_6_7_us r 2 h14)
    (cut0_9_7_6s r h7)
    (cut0_7_z_9s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_6_z_us r 0 2 h19)
    (cut2_9_z_6s r 0 h12)
    (cut2_7_z_9s r 0 h9)
    (cut6_0_z_7s r 2 h13)
    (cut6_2_z_us r 2 0 h20)
    (cut6_9_z_us r 2 6 h18)
    (cut6_7_z_9s r 2 h6)
    (cut9_0_z_up r 6 7 h21)
    (cut9_2_z_up r 6 0 h22)
    (cut9_6_z_up r 6 2 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_0_9_us r 7 h10)
    (cut7_2_9_us r 0 h8)
    (cut7_6_9_us r 2 h5)
    (cut7_9_z_us r 9 6 h17)

theorem seed23198 (r : Model) : Yes (asgn r) (seeds 23198) :=
  moveClause r 23198 (sparseMask 0x5101aa01c003a703d003e2072f0790079e087308f609010961096e0a5d0a973095309b3133313b314331b731f133fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_6_8_us r 2 h11)
    (cut0_9_8_6s r h6)
    (cut0_8_z_9s r 8 h8)
    (cut2_0_z_8s r 0 h12)
    (cut2_6_z_us r 0 2 h15)
    (cut2_9_z_6s r 0 h9)
    (cut2_8_z_9s r 0 h7)
    (cut6_0_z_8s r 2 h10)
    (cut6_2_z_us r 2 0 h16)
    (cut6_9_z_us r 2 6 h14)
    (cut6_8_z_9s r 2 h5)
    (cut9_0_z_up r 6 8 h18)
    (cut9_2_z_up r 6 0 h20)
    (cut9_6_z_up r 6 2 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_2_9_up r 0 h19)
    (cut8_6_9_up r 2 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed23199 (r : Model) : Yes (asgn r) (seeds 23199) :=
  moveClause r 23199 (sparseMask 0xa3016d031503a7041f0703072f097509c709e90a5d0a9730af30b53149314d31fd3201324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h18)
    (cut0_6_z_us r 3 2 h16)
    (cut0_10_z_6s r 3 h11)
    (cut0_3_z_10s r 3 h13)
    (cut2_0_z_us r 0 3 h20)
    (cut2_6_z_us r 0 2 h15)
    (cut2_10_z_6s r 0 h10)
    (cut2_3_z_10s r 0 h9)
    (cut6_0_z_us r 2 3 h19)
    (cut6_2_z_us r 2 0 h17)
    (cut6_10_z_us r 2 6 h14)
    (cut6_3_z_10s r 2 h5)
    (cut10_0_z_up r 6 3)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)
    (cut10_3_z_up r 6 10)
    (cut3_0_10_us r 3 h12)
    (cut3_2_10_us r 0 h8)
    (cut3_6_10_us r 2 h6)
    (cut3_10_z_6s r 10 h7)

end ElevenFiveSAT
