import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27200 (r : Model) : Yes (asgn r) (seeds 27200) :=
  moveClause r 27200 (sparseMask 0x2f303d1061b06c0090f097d09d00aa930f931d931dd3383339b357135913895) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h12)
    (cut2_10_5_8s r h7)
    (cut2_9_5_10s r h6)
    (cut2_5_z_9s r 5 h11)
    (cut8_2_z_us r 2 5 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut8_9_z_10p r 2)
    (cut8_5_z_9p r 2 h14)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut9_2_10_up r 5)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut9_5_10_up r 9)
    (cut5_2_9_us r 5 h10)
    (cut5_8_9_us r 2 h9)
    (cut5_10_9_8s r h5)
    (cut5_9_z_10s r 9 h8)

theorem seed27201 (r : Model) : Yes (asgn r) (seeds 27201) :=
  moveClause r 27201 (sparseMask 0x2f903d106f90790090f097d09c209d00aa9313931e131e533ff341136713695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq490 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_10_6_8s r h6)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h10)
    (cut8_2_z_us r 2 6 h12)
    (cut8_10_z_up r 2 8 h15)
    (cut8_9_z_10p r 2)
    (cut8_6_z_9p r 2 h13)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut9_2_10_up r 6)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut9_6_10_up r 9)
    (cut6_2_9_us r 6 h9)
    (cut6_8_9_us r 2 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)

theorem seed27202 (r : Model) : Yes (asgn r) (seeds 27202) :=
  moveClause r 27202 (sparseMask 0x1f008f01c0029902d403a703e20719072f079e09130921096109e10a2b0aaf309f30a5313d31433145323d323f33a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 9 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h10)
    (cut2_0_6_9s r h5)
    (cut2_1_6_us r 0 h7)
    (cut2_6_z_us r 6 1 h17)
    (cut9_2_z_up r 2 6 h23)
    (cut9_0_z_up r 2 9 h21)
    (cut9_1_z_up r 2 0 h22)
    (cut9_6_z_up r 2 1 h24)
    (cut0_2_9_6s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_6_9_us r 1 h11)
    (cut1_2_z_6s r 0 h8)
    (cut1_9_z_us r 0 2 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut6_2_z_us r 1 6 h19)
    (cut6_9_z_us r 1 2 h14)
    (cut6_0_z_9s r 1 h9)
    (cut6_1_z_us r 1 0 h20)

theorem seed27203 (r : Model) : Yes (asgn r) (seeds 27203) :=
  moveClause r 27203 (sparseMask 0x1f009301c002af02d403bd03e207df07f3085609130921096909e10a370aaf309f30a5317b318131833251325334173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h10)
    (cut2_0_7_9s r h5)
    (cut2_1_7_us r 0 h7)
    (cut2_7_z_us r 7 1 h17)
    (cut9_2_z_up r 2 7 h23)
    (cut9_0_z_up r 2 9 h21)
    (cut9_1_z_up r 2 0 h22)
    (cut9_7_z_up r 2 1 h24)
    (cut0_2_9_7s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_7_9_us r 1 h11)
    (cut1_2_z_7s r 0 h8)
    (cut1_9_z_us r 0 2 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut7_2_z_us r 1 7 h19)
    (cut7_9_z_us r 1 2 h14)
    (cut7_0_z_9s r 1 h9)
    (cut7_1_z_us r 1 0 h20)

theorem seed27204 (r : Model) : Yes (asgn r) (seeds 27204) :=
  moveClause r 27204 (sparseMask 0x1f009701aa01c002c302d403d103e2088f08a108f609130921096e09e10a410aaf309f30a531b731bd32673269345b345d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7002 r) rfl
  let h6 := neg h (eq7001 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1170 r) rfl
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
  fiveTestAlt r.q 2 9 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h9)
    (cut2_0_8_9s r h5)
    (cut2_1_8_us r 0 h7)
    (cut2_8_z_us r 8 1 h15)
    (cut9_2_z_up r 2 8 h22)
    (cut9_0_z_up r 2 9 h20)
    (cut9_1_z_up r 2 0 h21)
    (cut9_8_z_up r 2 1 h23)
    (cut0_2_9_8s r h6)
    (cut0_9_z_us r 9 2 h14)
    (cut0_1_9_us r 0 h12)
    (cut0_8_9_us r 1 h10)
    (cut1_2_z_8s r 0 h8)
    (cut1_9_z_us r 0 2 h13)
    (cut1_0_z_9s r 0 h11)
    (cut1_8_z_us r 0 1 h16)
    (cut8_2_z_us r 1 8 h17)
    (cut8_9_z_up r 1 2 h24)
    (cut8_0_z_9p r 1 h19)
    (cut8_1_z_us r 1 0 h18)

theorem seed27205 (r : Model) : Yes (asgn r) (seeds 27205) :=
  moveClause r 27205 (sparseMask 0x1f008f01c003a703e204af04ea072f0745079e0913093d09610aaf0ac10af930a330a931133117313d3143314533a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6606 r) rfl
  let h8 := neg h (eq6605 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 9 0 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h8)
    (cut2_0_6_9s r h5)
    (cut2_3_6_us r 0 h11)
    (cut2_6_z_us r 6 3 h18)
    (cut9_2_z_up r 2 6 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_3_z_up r 2 0 h23)
    (cut9_6_z_up r 2 3 h24)
    (cut0_2_9_6s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_3_9_us r 0 h13)
    (cut0_6_9_us r 3 h9)
    (cut3_2_z_6s r 0 h10)
    (cut3_9_z_us r 0 2 h15)
    (cut3_0_z_9s r 0 h12)
    (cut3_6_z_us r 0 3 h17)
    (cut6_2_z_us r 3 6 h20)
    (cut6_9_z_us r 3 2 h14)
    (cut6_0_z_9s r 3 h7)
    (cut6_3_z_us r 3 0 h19)

theorem seed27206 (r : Model) : Yes (asgn r) (seeds 27206) :=
  moveClause r 27206 (sparseMask 0x1f009301c003bd03e204c504ea07f3080708560913093d09690aaf0ac10b0330a330a931533157317b3181318334173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h8)
    (cut2_0_7_9s r h5)
    (cut2_3_7_us r 0 h11)
    (cut2_7_z_us r 7 3 h18)
    (cut9_2_z_up r 2 7 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_3_z_up r 2 0 h23)
    (cut9_7_z_up r 2 3 h24)
    (cut0_2_9_7s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_3_9_us r 0 h13)
    (cut0_7_9_us r 3 h9)
    (cut3_2_z_7s r 0 h10)
    (cut3_9_z_us r 0 2 h15)
    (cut3_0_z_9s r 0 h12)
    (cut3_7_z_us r 0 3 h17)
    (cut7_2_z_us r 3 7 h20)
    (cut7_9_z_us r 3 2 h14)
    (cut7_0_z_9s r 3 h7)
    (cut7_3_z_us r 3 0 h19)

theorem seed27207 (r : Model) : Yes (asgn r) (seeds 27207) :=
  moveClause r 27207 (sparseMask 0x1f008f01c003a703e205b105ec072f075b079e0913094b09610aaf0b230b5930c730c9311b311f313d3143314533a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6606 r) rfl
  let h8 := neg h (eq6605 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 9 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h8)
    (cut2_0_6_9s r h5)
    (cut2_4_6_us r 0 h11)
    (cut2_6_z_us r 6 4 h18)
    (cut9_2_z_up r 2 6 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_4_z_up r 2 0 h23)
    (cut9_6_z_up r 2 4 h24)
    (cut0_2_9_6s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_6_9_us r 4 h9)
    (cut4_2_z_6s r 0 h10)
    (cut4_9_z_us r 0 2 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_6_z_us r 0 4 h17)
    (cut6_2_z_us r 4 6 h20)
    (cut6_9_z_us r 4 2 h14)
    (cut6_0_z_9s r 4 h7)
    (cut6_4_z_us r 4 0 h19)

theorem seed27208 (r : Model) : Yes (asgn r) (seeds 27208) :=
  moveClause r 27208 (sparseMask 0x1f009301c003bd03e205c705ec07f3081b08560913094b09690aaf0b230b6330c730c9315b315f317b3181318334173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h8)
    (cut2_0_7_9s r h5)
    (cut2_4_7_us r 0 h11)
    (cut2_7_z_us r 7 4 h18)
    (cut9_2_z_up r 2 7 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_4_z_up r 2 0 h23)
    (cut9_7_z_up r 2 4 h24)
    (cut0_2_9_7s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_7_9_us r 4 h9)
    (cut4_2_z_7s r 0 h10)
    (cut4_9_z_us r 0 2 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut7_2_z_us r 4 7 h20)
    (cut7_9_z_us r 4 2 h14)
    (cut7_0_z_9s r 4 h7)
    (cut7_4_z_us r 4 0 h19)

theorem seed27209 (r : Model) : Yes (asgn r) (seeds 27209) :=
  moveClause r 27209 (sparseMask 0x1f009301c003bd03e206af06d007b1082d08560913095709690aaf0b8130ef30fd31053163316731813183335934173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6872 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 0 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h9)
    (cut2_0_7_9s r h5)
    (cut2_5_7_us r 0 h11)
    (cut2_7_z_5s r 7 h14)
    (cut9_2_z_up r 2 7 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_5_z_up r 2 0 h23)
    (cut9_7_z_up r 2 5 h24)
    (cut0_2_9_7s r h6)
    (cut0_9_z_us r 9 2 h17)
    (cut0_5_9_us r 0 h13)
    (cut0_7_9_5s r h7)
    (cut5_2_z_7s r 0 h10)
    (cut5_9_z_us r 0 2 h16)
    (cut5_0_z_9s r 0 h12)
    (cut5_7_z_us r 0 5 h18)
    (cut7_2_z_us r 5 7 h20)
    (cut7_9_z_us r 5 2 h15)
    (cut7_0_z_9s r 5 h8)
    (cut7_5_z_us r 5 0 h19)

theorem seed27210 (r : Model) : Yes (asgn r) (seeds 27210) :=
  moveClause r 27210 (sparseMask 0x1f009701aa01c003d103e206c106d0086508d508f609130957096e0aaf0b8130f930fd310531a131a531bd336d345b345d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7002 r) rfl
  let h6 := neg h (eq7001 r) rfl
  let h7 := neg h (eq6882 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h8)
    (cut2_0_8_9s r h5)
    (cut2_5_8_us r 0 h10)
    (cut2_8_z_5s r 8 h13)
    (cut9_2_z_up r 2 8 h21)
    (cut9_0_z_up r 2 9 h20)
    (cut9_5_z_up r 2 0 h22)
    (cut9_8_z_up r 2 5 h23)
    (cut0_2_9_8s r h6)
    (cut0_9_z_us r 9 2 h15)
    (cut0_5_9_us r 0 h12)
    (cut0_8_9_5s r h7)
    (cut5_2_z_8s r 0 h9)
    (cut5_9_z_us r 0 2 h14)
    (cut5_0_z_9s r 0 h11)
    (cut5_8_z_us r 0 5 h16)
    (cut8_2_z_us r 5 8 h18)
    (cut8_9_z_up r 5 2 h24)
    (cut8_0_z_9p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed27211 (r : Model) : Yes (asgn r) (seeds 27211) :=
  moveClause r 27211 (sparseMask 0x1f009301c003bd03e20781079e07b5083d08560913096109690aaf0bc7312f313d3145316b316f3181318333e134173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 0 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h9)
    (cut2_0_7_9s r h5)
    (cut2_6_7_us r 0 h11)
    (cut2_7_z_6s r 7 h14)
    (cut9_2_z_up r 2 7 h22)
    (cut9_0_z_up r 2 9 h21)
    (cut9_6_z_up r 2 0 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut0_2_9_7s r h6)
    (cut0_9_z_us r 9 2 h17)
    (cut0_6_9_us r 0 h13)
    (cut0_7_9_6s r h7)
    (cut6_2_z_7s r 0 h10)
    (cut6_9_z_us r 0 2 h16)
    (cut6_0_z_9s r 0 h12)
    (cut6_7_z_us r 0 6 h18)
    (cut7_2_z_us r 6 7 h20)
    (cut7_9_z_us r 6 2 h15)
    (cut7_0_z_9s r 6 h8)
    (cut7_6_z_us r 6 0 h19)

theorem seed27212 (r : Model) : Yes (asgn r) (seeds 27212) :=
  moveClause r 27212 (sparseMask 0x1f009701aa01c003d103e2084b0856086d08ef08f609130969096e0aaf0c0b3177317b318331b131b531bd344f345b345d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7002 r) rfl
  let h6 := neg h (eq7001 r) rfl
  let h7 := neg h (eq6995 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h8)
    (cut2_0_8_9s r h5)
    (cut2_7_8_us r 0 h10)
    (cut2_8_z_7s r 8 h13)
    (cut9_2_z_up r 2 8 h21)
    (cut9_0_z_up r 2 9 h20)
    (cut9_7_z_up r 2 0 h22)
    (cut9_8_z_up r 2 7 h23)
    (cut0_2_9_8s r h6)
    (cut0_9_z_us r 9 2 h15)
    (cut0_7_9_us r 0 h12)
    (cut0_8_9_7s r h7)
    (cut7_2_z_8s r 0 h9)
    (cut7_9_z_us r 0 2 h14)
    (cut7_0_z_9s r 0 h11)
    (cut7_8_z_us r 0 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_9_z_up r 7 2 h24)
    (cut8_0_z_9p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed27213 (r : Model) : Yes (asgn r) (seeds 27213) :=
  moveClause r 27213 (sparseMask 0x1f008f01aa01c003d103e206f30791079e08e308f60913096e0aaf0c4d3139314331a931ad31b733a533a733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6911 r) rfl
  let h9 := neg h (eq6910 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h13)
    (cut2_0_6_9s r h8)
    (cut2_8_6_us r 0 h14)
    (cut2_6_z_8s r 6 h12)
    (cut9_2_z_up r 2 6 h21)
    (cut9_0_z_up r 2 9 h20)
    (cut9_8_z_up r 2 0 h23)
    (cut9_6_z_up r 2 8 h22)
    (cut0_2_9_6s r h9)
    (cut0_9_z_us r 9 2 h15)
    (cut0_8_9_us r 0 h10)
    (cut0_6_9_8s r h6)
    (cut8_2_z_us r 0 6 h18)
    (cut8_9_z_up r 0 2 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_2_8_us r 6 h11)
    (cut6_9_8_us r 2 h7)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed27214 (r : Model) : Yes (asgn r) (seeds 27214) :=
  moveClause r 27214 (sparseMask 0x1f0093018e01aa01c003d103e207bb084b085608ef08f609130968096e0aaf0c4d3177318131b131b531b7341734193483) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6968 r) rfl
  let h7 := neg h (eq6967 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1163 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_0_7_9s r h6)
    (cut2_8_7_us r 0 h12)
    (cut2_7_z_8s r 7 h10)
    (cut9_2_z_up r 2 7 h20)
    (cut9_0_z_up r 2 9 h19)
    (cut9_8_z_up r 2 0 h22)
    (cut9_7_z_up r 2 8 h21)
    (cut0_2_9_7s r h7)
    (cut0_9_z_us r 9 2 h13)
    (cut0_8_9_us r 0 h8)
    (cut0_7_9_8s r h5)
    (cut8_2_z_us r 0 7 h16)
    (cut8_9_z_up r 0 2 h24)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_2_8_us r 7 h9)
    (cut7_9_8_up r 2 h23)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed27215 (r : Model) : Yes (asgn r) (seeds 27215) :=
  moveClause r 27215 (sparseMask 0x550093018f01c002d403bd03e207cb07f308560913092109690a4f0aaf0c0b3089308f309f30a5318131e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h9)
    (cut2_1_7_9s r h5)
    (cut2_0_7_us r 1 h12)
    (cut2_7_z_us r 7 0 h17)
    (cut9_2_z_up r 2 7 h23)
    (cut9_1_z_up r 2 9 h22)
    (cut9_0_z_up r 2 1 h21)
    (cut9_7_z_up r 2 0 h24)
    (cut1_2_9_7s r h6)
    (cut1_9_z_us r 9 2 h15)
    (cut1_0_9_us r 1 h10)
    (cut1_7_9_us r 0 h8)
    (cut0_2_z_7s r 1 h13)
    (cut0_9_z_us r 1 2 h16)
    (cut0_1_z_9s r 1 h11)
    (cut0_7_z_us r 1 0 h18)
    (cut7_2_z_us r 0 7 h19)
    (cut7_9_z_us r 0 2 h14)
    (cut7_1_z_9s r 0 h7)
    (cut7_0_z_us r 0 1 h20)

theorem seed27216 (r : Model) : Yes (asgn r) (seeds 27216) :=
  moveClause r 27216 (sparseMask 0x55009701ab01c002c202d403d103e2087d08a108f609130921096e0a4f0aaf0c4d3095309b309f30a531bd31ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6526 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h8)
    (cut2_1_8_9s r h5)
    (cut2_0_8_us r 1 h11)
    (cut2_8_z_us r 8 0 h15)
    (cut9_2_z_up r 2 8 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_0_z_up r 2 1 h19)
    (cut9_8_z_up r 2 0 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h13)
    (cut1_0_9_us r 1 h9)
    (cut1_8_9_us r 0 h7)
    (cut0_2_z_8s r 1 h12)
    (cut0_9_z_us r 1 2 h14)
    (cut0_1_z_9s r 1 h10)
    (cut0_8_z_us r 1 0 h16)
    (cut8_2_z_us r 0 8 h17)
    (cut8_9_z_up r 0 2 h24)
    (cut8_1_z_9p r 0 h20)
    (cut8_0_z_us r 0 1 h18)

theorem seed27217 (r : Model) : Yes (asgn r) (seeds 27217) :=
  moveClause r 27217 (sparseMask 0x55009f01c002d4091309210985099d0a4f0aaf0ccb309f30a530ad30b331f73229389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTestAlt r.q 2 9 1 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h7)
    (cut2_1_10_9s r h5)
    (cut2_0_10_us r 1 h9)
    (cut2_10_z_us r 10 0 h13)
    (cut9_2_z_10p r 2)
    (cut9_1_z_up r 2 9 h18)
    (cut9_0_z_up r 2 1 h17)
    (cut9_10_z_up r 2 0)
    (cut1_2_9_10s r h6)
    (cut1_9_z_us r 9 2 h15)
    (cut1_0_9_us r 1 h11)
    (cut1_10_9_us r 0 h8)
    (cut0_2_z_10s r 1 h10)
    (cut0_9_z_us r 1 2 h16)
    (cut0_1_z_9s r 1 h12)
    (cut0_10_z_us r 1 0 h14)
    (cut10_2_z_up r 0 10)
    (cut10_9_z_up r 0 2)
    (cut10_1_z_up r 0 9)
    (cut10_0_z_up r 0 1)

theorem seed27218 (r : Model) : Yes (asgn r) (seeds 27218) :=
  moveClause r 27218 (sparseMask 0x55009302d403bd03e204c504ea07f3080708560921093d096909f90aaf0b0331533157318131c731cb31e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 1 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_1_7_9s r h5)
    (cut2_3_7_us r 1 h13)
    (cut2_7_z_us r 7 3 h18)
    (cut9_2_z_up r 2 7 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_3_z_up r 2 1 h23)
    (cut9_7_z_up r 2 3 h24)
    (cut1_2_9_7s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut1_3_9_us r 1 h10)
    (cut1_7_9_us r 3 h8)
    (cut3_2_z_7s r 1 h12)
    (cut3_9_z_us r 1 2 h15)
    (cut3_1_z_9s r 1 h9)
    (cut3_7_z_us r 1 3 h17)
    (cut7_2_z_us r 3 7 h20)
    (cut7_9_z_us r 3 2 h14)
    (cut7_1_z_9s r 3 h7)
    (cut7_3_z_us r 3 1 h19)

theorem seed27219 (r : Model) : Yes (asgn r) (seeds 27219) :=
  moveClause r 27219 (sparseMask 0x55009702c202d403d103e204d904ea08a108b308f60921093d096e09f90aaf0b0b3191319531bd31c731cb31ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_1_8_9s r h5)
    (cut2_3_8_us r 1 h12)
    (cut2_8_z_us r 8 3 h16)
    (cut9_2_z_up r 2 8 h21)
    (cut9_1_z_up r 2 9 h20)
    (cut9_3_z_up r 2 1 h22)
    (cut9_8_z_up r 2 3 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h14)
    (cut1_3_9_us r 1 h9)
    (cut1_8_9_us r 3 h7)
    (cut3_2_z_8s r 1 h11)
    (cut3_9_z_us r 1 2 h13)
    (cut3_1_z_9s r 1 h8)
    (cut3_8_z_us r 1 3 h15)
    (cut8_2_z_us r 3 8 h18)
    (cut8_9_z_up r 3 2 h24)
    (cut8_1_z_9p r 3 h19)
    (cut8_3_z_us r 3 1 h17)

theorem seed27220 (r : Model) : Yes (asgn r) (seeds 27220) :=
  moveClause r 27220 (sparseMask 0x55009302d403bd03e205c705ec07f3081b08560921094b09690a0d0aaf0b63315b315f318131cf31d331e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_1_7_9s r h5)
    (cut2_4_7_us r 1 h13)
    (cut2_7_z_us r 7 4 h18)
    (cut9_2_z_up r 2 7 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_4_z_up r 2 1 h23)
    (cut9_7_z_up r 2 4 h24)
    (cut1_2_9_7s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut1_4_9_us r 1 h10)
    (cut1_7_9_us r 4 h8)
    (cut4_2_z_7s r 1 h12)
    (cut4_9_z_us r 1 2 h15)
    (cut4_1_z_9s r 1 h9)
    (cut4_7_z_us r 1 4 h17)
    (cut7_2_z_us r 4 7 h20)
    (cut7_9_z_us r 4 2 h14)
    (cut7_1_z_9s r 4 h7)
    (cut7_4_z_us r 4 1 h19)

theorem seed27221 (r : Model) : Yes (asgn r) (seeds 27221) :=
  moveClause r 27221 (sparseMask 0x55009702c202d403d103e205db05ec08a108c508f60921094b096e0a0d0aaf0b6b3199319d31bd31cf31d331ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_1_8_9s r h5)
    (cut2_4_8_us r 1 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut9_2_z_up r 2 8 h21)
    (cut9_1_z_up r 2 9 h20)
    (cut9_4_z_up r 2 1 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h14)
    (cut1_4_9_us r 1 h9)
    (cut1_8_9_us r 4 h7)
    (cut4_2_z_8s r 1 h11)
    (cut4_9_z_us r 1 2 h13)
    (cut4_1_z_9s r 1 h8)
    (cut4_8_z_us r 1 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_1_z_9p r 4 h19)
    (cut8_4_z_us r 4 1 h17)

theorem seed27222 (r : Model) : Yes (asgn r) (seeds 27222) :=
  moveClause r 27222 (sparseMask 0x55009f02d405ec0921094b099d09b50a0d0aaf0b7531cf31d331f7320532093229389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 2 9 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h7)
    (cut2_1_10_9s r h5)
    (cut2_4_10_us r 1 h9)
    (cut2_10_z_us r 10 4 h14)
    (cut9_2_z_10p r 2)
    (cut9_1_z_up r 2 9 h17)
    (cut9_4_z_up r 2 1 h18)
    (cut9_10_z_up r 2 4)
    (cut1_2_9_10s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut1_4_9_us r 1 h12)
    (cut1_10_9_us r 4 h10)
    (cut4_2_z_10s r 1 h8)
    (cut4_9_z_us r 1 2 h15)
    (cut4_1_z_9s r 1 h11)
    (cut4_10_z_us r 1 4 h13)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed27223 (r : Model) : Yes (asgn r) (seeds 27223) :=
  moveClause r 27223 (sparseMask 0x55009302d403bd03e206af06d007b1082d08560921095709690a1d0aaf30ef31633167318131d731db31eb352937273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq7104 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 1 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_1_7_9s r h5)
    (cut2_5_7_us r 1 h13)
    (cut2_7_z_5s r 7 h14)
    (cut9_2_z_up r 2 7 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_5_z_up r 2 1 h23)
    (cut9_7_z_up r 2 5 h24)
    (cut1_2_9_7s r h6)
    (cut1_9_z_us r 9 2 h17)
    (cut1_5_9_us r 1 h10)
    (cut1_7_9_5s r h7)
    (cut5_2_z_7s r 1 h12)
    (cut5_9_z_us r 1 2 h16)
    (cut5_1_z_9s r 1 h9)
    (cut5_7_z_us r 1 5 h18)
    (cut7_2_z_us r 5 7 h20)
    (cut7_9_z_us r 5 2 h15)
    (cut7_1_z_9s r 5 h8)
    (cut7_5_z_us r 5 1 h19)

theorem seed27224 (r : Model) : Yes (asgn r) (seeds 27224) :=
  moveClause r 27224 (sparseMask 0x55009702c202d403d103e206c106d0086508d508f609210957096e0a1d0aaf30f931a131a531bd31d731db352b37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7105 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_1_8_9s r h5)
    (cut2_5_8_us r 1 h12)
    (cut2_8_z_5s r 8 h13)
    (cut9_2_z_up r 2 8 h21)
    (cut9_1_z_up r 2 9 h20)
    (cut9_5_z_up r 2 1 h22)
    (cut9_8_z_up r 2 5 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h15)
    (cut1_5_9_us r 1 h9)
    (cut1_8_9_5s r h7)
    (cut5_2_z_8s r 1 h11)
    (cut5_9_z_us r 1 2 h14)
    (cut5_1_z_9s r 1 h8)
    (cut5_8_z_us r 1 5 h16)
    (cut8_2_z_us r 5 8 h18)
    (cut8_9_z_up r 5 2 h24)
    (cut8_1_z_9p r 5 h19)
    (cut8_5_z_us r 5 1 h17)

theorem seed27225 (r : Model) : Yes (asgn r) (seeds 27225) :=
  moveClause r 27225 (sparseMask 0x55009302d403bd03e20781079e07b5083d08560921096109690a2b0aaf312f316b316f318131df31e331eb363337273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq7237 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 1 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_1_7_9s r h5)
    (cut2_6_7_us r 1 h13)
    (cut2_7_z_6s r 7 h14)
    (cut9_2_z_up r 2 7 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_6_z_up r 2 1 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut1_2_9_7s r h6)
    (cut1_9_z_us r 9 2 h17)
    (cut1_6_9_us r 1 h10)
    (cut1_7_9_6s r h7)
    (cut6_2_z_7s r 1 h12)
    (cut6_9_z_us r 1 2 h16)
    (cut6_1_z_9s r 1 h9)
    (cut6_7_z_us r 1 6 h18)
    (cut7_2_z_us r 6 7 h20)
    (cut7_9_z_us r 6 2 h15)
    (cut7_1_z_9s r 6 h8)
    (cut7_6_z_us r 6 1 h19)

theorem seed27226 (r : Model) : Yes (asgn r) (seeds 27226) :=
  moveClause r 27226 (sparseMask 0x55009702c202d403d103e20791079e086908e308f609210961096e0a2b0aaf313931a931ad31bd31df31e3363537ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7238 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_1_8_9s r h5)
    (cut2_6_8_us r 1 h12)
    (cut2_8_z_6s r 8 h13)
    (cut9_2_z_up r 2 8 h21)
    (cut9_1_z_up r 2 9 h20)
    (cut9_6_z_up r 2 1 h22)
    (cut9_8_z_up r 2 6 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h15)
    (cut1_6_9_us r 1 h9)
    (cut1_8_9_6s r h7)
    (cut6_2_z_8s r 1 h11)
    (cut6_9_z_us r 1 2 h14)
    (cut6_1_z_9s r 1 h8)
    (cut6_8_z_us r 1 6 h16)
    (cut8_2_z_us r 6 8 h18)
    (cut8_9_z_up r 6 2 h24)
    (cut8_1_z_9p r 6 h19)
    (cut8_6_z_us r 6 1 h17)

theorem seed27227 (r : Model) : Yes (asgn r) (seeds 27227) :=
  moveClause r 27227 (sparseMask 0x55009702c202d403d103e2084b0856086d08ef08f609210969096e0a370aaf317731b131b531bd31e731eb373b37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7369 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 1 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_1_8_9s r h5)
    (cut2_7_8_us r 1 h12)
    (cut2_8_z_7s r 8 h13)
    (cut9_2_z_up r 2 8 h21)
    (cut9_1_z_up r 2 9 h20)
    (cut9_7_z_up r 2 1 h22)
    (cut9_8_z_up r 2 7 h23)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h15)
    (cut1_7_9_us r 1 h9)
    (cut1_8_9_7s r h7)
    (cut7_2_z_8s r 1 h11)
    (cut7_9_z_us r 1 2 h14)
    (cut7_1_z_9s r 1 h8)
    (cut7_8_z_us r 1 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_9_z_up r 7 2 h24)
    (cut8_1_z_9p r 7 h19)
    (cut8_7_z_us r 7 1 h17)

theorem seed27228 (r : Model) : Yes (asgn r) (seeds 27228) :=
  moveClause r 27228 (sparseMask 0x55009302aa02d403e207c70921096609cd0a4d0aaf3181318b31f7321d32213727372938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 9 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_1_7_9s r h6)
    (cut2_10_7_us r 1 h11)
    (cut2_7_z_10s r 7 h9)
    (cut9_2_z_up r 2 7 h17)
    (cut9_1_z_up r 2 9 h16)
    (cut9_10_z_up r 2 1)
    (cut9_7_z_10p r 2)
    (cut1_2_9_7s r h7)
    (cut1_9_z_us r 9 2 h14)
    (cut1_10_9_us r 1 h10)
    (cut1_7_9_10s r h5)
    (cut10_2_z_up r 1 7)
    (cut10_9_z_up r 1 2)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut7_2_10_us r 7 h8)
    (cut7_9_10_up r 2 h18)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)

theorem seed27229 (r : Model) : Yes (asgn r) (seeds 27229) :=
  moveClause r 27229 (sparseMask 0x55009702d403ce03e20879092109d00a4d0aaf31bd31c531f7322537ff380138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7468 r) rfl
  let h7 := neg h (eq7467 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 9 1 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_1_8_9s r h6)
    (cut2_10_8_us r 1 h10)
    (cut2_8_z_10s r 8 h8)
    (cut9_2_z_up r 2 8 h15)
    (cut9_1_z_up r 2 9 h13)
    (cut9_10_z_up r 2 1)
    (cut9_8_z_10p r 2)
    (cut1_2_9_8s r h7)
    (cut1_9_z_us r 9 2 h12)
    (cut1_10_9_us r 1 h9)
    (cut1_8_9_10s r h5)
    (cut10_2_z_up r 1 8)
    (cut10_9_z_up r 1 2)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut8_2_10_up r 8 h14)
    (cut8_9_10_up r 2)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)

theorem seed27230 (r : Model) : Yes (asgn r) (seeds 27230) :=
  moveClause r 27230 (sparseMask 0x9300d503bd03e204ea05c705ec07f3081b0856093d094b09690aaf0adf0b63315b315f318132833285328f3291376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 3 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_3_7_9s r h6)
    (cut2_4_7_us r 3 h13)
    (cut2_7_z_us r 7 4 h18)
    (cut9_2_z_up r 2 7 h21)
    (cut9_3_z_up r 2 9 h22)
    (cut9_4_z_up r 2 3 h23)
    (cut9_7_z_up r 2 4 h24)
    (cut3_2_9_7s r h5)
    (cut3_9_z_us r 9 2 h16)
    (cut3_4_9_us r 3 h10)
    (cut3_7_9_us r 4 h8)
    (cut4_2_z_7s r 3 h12)
    (cut4_9_z_us r 3 2 h15)
    (cut4_3_z_9s r 3 h9)
    (cut4_7_z_us r 3 4 h17)
    (cut7_2_z_us r 4 7 h20)
    (cut7_9_z_us r 4 2 h14)
    (cut7_3_z_9s r 4 h7)
    (cut7_4_z_us r 4 3 h19)

theorem seed27231 (r : Model) : Yes (asgn r) (seeds 27231) :=
  moveClause r 27231 (sparseMask 0x30503d103e2041904d804ea05db05ec08a108c508f6093d094b096e0aaf0adf0b6b3199319d31bd328332853293382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_3_8_9s r h6)
    (cut2_4_8_us r 3 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut9_2_z_up r 2 8 h19)
    (cut9_3_z_up r 2 9 h21)
    (cut9_4_z_up r 2 3 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut3_2_9_8s r h5)
    (cut3_9_z_us r 9 2 h14)
    (cut3_4_9_us r 3 h9)
    (cut3_8_9_us r 4 h7)
    (cut4_2_z_8s r 3 h11)
    (cut4_9_z_us r 3 2 h13)
    (cut4_3_z_9s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_3_z_9p r 4 h20)
    (cut8_4_z_us r 4 3 h17)

theorem seed27232 (r : Model) : Yes (asgn r) (seeds 27232) :=
  moveClause r 27232 (sparseMask 0x9700d503d103e204d804ea05db05ec08a108c508f6093d094b096e0aaf0adf0b6b3199319d31bd328332853293382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_3_8_9s r h6)
    (cut2_4_8_us r 3 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut9_2_z_up r 2 8 h19)
    (cut9_3_z_up r 2 9 h21)
    (cut9_4_z_up r 2 3 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut3_2_9_8s r h5)
    (cut3_9_z_us r 9 2 h14)
    (cut3_4_9_us r 3 h9)
    (cut3_8_9_us r 4 h7)
    (cut4_2_z_8s r 3 h11)
    (cut4_9_z_us r 3 2 h13)
    (cut4_3_z_9s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_3_z_9p r 4 h20)
    (cut8_4_z_us r 4 3 h17)

theorem seed27233 (r : Model) : Yes (asgn r) (seeds 27233) :=
  moveClause r 27233 (sparseMask 0x311041904ea05ec093d094b099d09b50aaf0adf0b7532053209322932833285329538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 3 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_3_10_9s r h6)
    (cut2_4_10_us r 3 h12)
    (cut2_10_z_us r 10 4 h14)
    (cut9_2_z_10p r 2)
    (cut9_3_z_up r 2 9 h17)
    (cut9_4_z_up r 2 3 h18)
    (cut9_10_z_up r 2 4)
    (cut3_2_9_10s r h5)
    (cut3_9_z_us r 9 2 h16)
    (cut3_4_9_us r 3 h9)
    (cut3_10_9_us r 4 h7)
    (cut4_2_z_10s r 3 h11)
    (cut4_9_z_us r 3 2 h15)
    (cut4_3_z_9s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)

theorem seed27234 (r : Model) : Yes (asgn r) (seeds 27234) :=
  moveClause r 27234 (sparseMask 0x9f00d504ea05ec093d094b099d09b50aaf0adf0b7532053209322932833285329538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 2 9 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_3_10_9s r h6)
    (cut2_4_10_us r 3 h12)
    (cut2_10_z_us r 10 4 h14)
    (cut9_2_z_10p r 2)
    (cut9_3_z_up r 2 9 h17)
    (cut9_4_z_up r 2 3 h18)
    (cut9_10_z_up r 2 4)
    (cut3_2_9_10s r h5)
    (cut3_9_z_us r 9 2 h16)
    (cut3_4_9_us r 3 h9)
    (cut3_10_9_us r 4 h7)
    (cut4_2_z_10s r 3 h11)
    (cut4_9_z_us r 3 2 h15)
    (cut4_3_z_9s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)

theorem seed27235 (r : Model) : Yes (asgn r) (seeds 27235) :=
  moveClause r 27235 (sparseMask 0x311041904ea06d0093d0957097109bf0aaf0aed310d320d321132293287328935c138b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7180 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_3_10_9s r h6)
    (cut2_5_10_us r 3 h12)
    (cut2_10_z_5s r 10 h13)
    (cut9_2_z_10p r 2)
    (cut9_3_z_up r 2 9 h17)
    (cut9_5_z_up r 2 3 h18)
    (cut9_10_z_up r 2 5)
    (cut3_2_9_10s r h5)
    (cut3_9_z_us r 9 2 h16)
    (cut3_5_9_us r 3 h9)
    (cut3_10_9_5s r h7)
    (cut5_2_z_10s r 3 h11)
    (cut5_9_z_us r 3 2 h15)
    (cut5_3_z_9s r 3 h8)
    (cut5_10_z_us r 3 5 h14)
    (cut10_2_z_up r 5 10)
    (cut10_9_z_up r 5 2)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)

theorem seed27236 (r : Model) : Yes (asgn r) (seeds 27236) :=
  moveClause r 27236 (sparseMask 0x2f303a703e2041904ea0609069b06d0076f079e093d09610aaf0af930e5310331233127328b328d33493573357536b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7142 r) rfl
  let h8 := neg h (eq7141 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 3 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h14)
    (cut2_3_5_9s r h8)
    (cut2_6_5_us r 3 h15)
    (cut2_5_z_6s r 5 h13)
    (cut9_2_z_up r 2 5 h21)
    (cut9_3_z_up r 2 9 h22)
    (cut9_6_z_up r 2 3 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut3_2_9_5s r h7)
    (cut3_9_z_us r 9 2 h17)
    (cut3_6_9_us r 3 h11)
    (cut3_5_9_6s r h6)
    (cut6_2_z_us r 3 5 h20)
    (cut6_9_z_us r 3 2 h16)
    (cut6_3_z_9s r 3 h10)
    (cut6_5_z_us r 3 6 h19)
    (cut5_2_6_us r 5 h12)
    (cut5_9_6_us r 2 h9)
    (cut5_3_6_9s r h5)
    (cut5_6_z_us r 6 3 h18)

theorem seed27237 (r : Model) : Yes (asgn r) (seeds 27237) :=
  moveClause r 27237 (sparseMask 0x9300d503bd03e204ea0781079e07b5083d0856093d096109690aaf0af9312f316b316f3181328b328d329136bb376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7305 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 3 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_3_7_9s r h6)
    (cut2_6_7_us r 3 h13)
    (cut2_7_z_6s r 7 h14)
    (cut9_2_z_up r 2 7 h21)
    (cut9_3_z_up r 2 9 h22)
    (cut9_6_z_up r 2 3 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut3_2_9_7s r h5)
    (cut3_9_z_us r 9 2 h17)
    (cut3_6_9_us r 3 h10)
    (cut3_7_9_6s r h7)
    (cut6_2_z_7s r 3 h12)
    (cut6_9_z_us r 3 2 h16)
    (cut6_3_z_9s r 3 h9)
    (cut6_7_z_us r 3 6 h18)
    (cut7_2_z_us r 6 7 h20)
    (cut7_9_z_us r 6 2 h15)
    (cut7_3_z_9s r 6 h8)
    (cut7_6_z_us r 6 3 h19)

theorem seed27238 (r : Model) : Yes (asgn r) (seeds 27238) :=
  moveClause r 27238 (sparseMask 0x30503d103e2041904d804ea084b0856086d08ef08f6093d0969096e0aaf0b03317731b131b531bd328f329137af382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7427 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 3 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_3_8_9s r h6)
    (cut2_7_8_us r 3 h12)
    (cut2_8_z_7s r 8 h13)
    (cut9_2_z_up r 2 8 h19)
    (cut9_3_z_up r 2 9 h21)
    (cut9_7_z_up r 2 3 h22)
    (cut9_8_z_up r 2 7 h23)
    (cut3_2_9_8s r h5)
    (cut3_9_z_us r 9 2 h15)
    (cut3_7_9_us r 3 h9)
    (cut3_8_9_7s r h7)
    (cut7_2_z_8s r 3 h11)
    (cut7_9_z_us r 3 2 h14)
    (cut7_3_z_9s r 3 h8)
    (cut7_8_z_us r 3 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_9_z_up r 7 2 h24)
    (cut8_3_z_9p r 7 h20)
    (cut8_7_z_us r 7 3 h17)

theorem seed27239 (r : Model) : Yes (asgn r) (seeds 27239) :=
  moveClause r 27239 (sparseMask 0x3d103e2041904d804ea051b05db05ec08a108c508f6092f093d096e0aaf0b0b0b333199319d31c931cd329332df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h14)
    (cut2_3_z_9s r 4 h10)
    (cut2_8_z_us r 4 3 h16)
    (cut2_4_z_8s r 4 h12)
    (cut9_2_z_up r 2 4 h19)
    (cut9_3_z_up r 2 9 h21)
    (cut9_8_z_up r 2 3 h23)
    (cut9_4_z_up r 2 8 h22)
    (cut3_2_9_us r 4 h9)
    (cut3_9_z_us r 9 2 h13)
    (cut3_8_9_us r 3 h8)
    (cut3_4_9_8s r h6)
    (cut8_2_z_us r 3 4 h18)
    (cut8_9_z_up r 3 2 h24)
    (cut8_3_z_9p r 3 h20)
    (cut8_4_z_us r 3 8 h17)
    (cut4_2_8_us r 4 h11)
    (cut4_9_8_us r 2 h7)
    (cut4_3_8_9s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed27240 (r : Model) : Yes (asgn r) (seeds 27240) :=
  moveClause r 27240 (sparseMask 0x2f303d103e2041904d804ea061506c106d008d508f6093d096e0aaf0b0b30f9310331a131a53293336f35733575385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7142 r) rfl
  let h8 := neg h (eq7141 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 3 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_3_5_9s r h8)
    (cut2_8_5_us r 3 h14)
    (cut2_5_z_8s r 5 h12)
    (cut9_2_z_up r 2 5 h19)
    (cut9_3_z_up r 2 9 h21)
    (cut9_8_z_up r 2 3 h23)
    (cut9_5_z_up r 2 8 h22)
    (cut3_2_9_5s r h7)
    (cut3_9_z_us r 9 2 h15)
    (cut3_8_9_us r 3 h10)
    (cut3_5_9_8s r h6)
    (cut8_2_z_us r 3 5 h18)
    (cut8_9_z_up r 3 2 h24)
    (cut8_3_z_9p r 3 h20)
    (cut8_5_z_us r 3 8 h17)
    (cut5_2_8_us r 5 h11)
    (cut5_9_8_us r 2 h9)
    (cut5_3_8_9s r h5)
    (cut5_8_z_us r 8 3 h16)

theorem seed27241 (r : Model) : Yes (asgn r) (seeds 27241) :=
  moveClause r 27241 (sparseMask 0x31103ce041904d804ea08f6093d096e097d09d00aaf0b0b31c5322532293293386538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7518 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h9)
    (cut2_3_10_9s r h6)
    (cut2_8_10_us r 3 h10)
    (cut2_10_z_8s r 10 h11)
    (cut9_2_z_10p r 2)
    (cut9_3_z_up r 2 9 h15)
    (cut9_8_z_up r 2 3 h16)
    (cut9_10_z_up r 2 8)
    (cut3_2_9_10s r h5)
    (cut3_9_z_us r 9 2 h12)
    (cut3_8_9_us r 3 h8)
    (cut3_10_9_8s r h7)
    (cut8_2_z_10p r 3 h13)
    (cut8_9_z_up r 3 2 h17)
    (cut8_3_z_9p r 3 h14)
    (cut8_10_z_up r 3 8 h18)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)

theorem seed27242 (r : Model) : Yes (asgn r) (seeds 27242) :=
  moveClause r 27242 (sparseMask 0x3e2041904ea0527092f093d099d09b50aaf0b150b3331c931cd320532093295330138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 9 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h16)
    (cut2_3_z_9s r 4 h12)
    (cut2_10_z_us r 4 3 h14)
    (cut2_4_z_10s r 4 h10)
    (cut9_2_z_up r 2 4 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_10_z_up r 2 3)
    (cut9_4_z_10p r 2)
    (cut3_2_9_us r 4 h11)
    (cut3_9_z_us r 9 2 h15)
    (cut3_10_9_us r 3 h8)
    (cut3_4_9_10s r h6)
    (cut10_2_z_up r 3 4)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut4_2_10_us r 4 h9)
    (cut4_9_10_us r 2 h7)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h13)

theorem seed27243 (r : Model) : Yes (asgn r) (seeds 27243) :=
  moveClause r 27243 (sparseMask 0x2f303e2041904ea0621093d09bf0aaf0b153103310d320d32113295339b3573357538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7142 r) rfl
  let h8 := neg h (eq7141 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 9 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h14)
    (cut2_3_5_9s r h8)
    (cut2_10_5_us r 3 h13)
    (cut2_5_z_10s r 5 h12)
    (cut9_2_z_up r 2 5 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_10_z_up r 2 3)
    (cut9_5_z_10p r 2)
    (cut3_2_9_5s r h7)
    (cut3_9_z_us r 9 2 h16)
    (cut3_10_9_us r 3 h10)
    (cut3_5_9_10s r h6)
    (cut10_2_z_up r 3 5)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut5_2_10_us r 5 h11)
    (cut5_9_10_us r 2 h9)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed27244 (r : Model) : Yes (asgn r) (seeds 27244) :=
  moveClause r 27244 (sparseMask 0x2f903e2041904ea06ff093d09c70aaf0b153143314d32153219329534113673367538d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7270 r) rfl
  let h8 := neg h (eq7269 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 9 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h14)
    (cut2_3_6_9s r h8)
    (cut2_10_6_us r 3 h13)
    (cut2_6_z_10s r 6 h12)
    (cut9_2_z_up r 2 6 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_10_z_up r 2 3)
    (cut9_6_z_10p r 2)
    (cut3_2_9_6s r h7)
    (cut3_9_z_us r 9 2 h16)
    (cut3_10_9_us r 3 h10)
    (cut3_6_9_10s r h6)
    (cut10_2_z_up r 3 6)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_6_z_up r 3 10)
    (cut6_2_10_us r 6 h11)
    (cut6_9_10_us r 2 h9)
    (cut6_3_10_9s r h5)
    (cut6_10_z_us r 10 3 h15)

theorem seed27245 (r : Model) : Yes (asgn r) (seeds 27245) :=
  moveClause r 27245 (sparseMask 0x2ff03e2041904c004ea07c7093d096609cd0aaf0b153181318b321d32213295376b376d38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7394 r) rfl
  let h7 := neg h (eq7393 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 9 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_3_7_9s r h7)
    (cut2_10_7_us r 3 h11)
    (cut2_7_z_10s r 7 h10)
    (cut9_2_z_up r 2 7 h15)
    (cut9_3_z_up r 2 9 h17)
    (cut9_10_z_up r 2 3)
    (cut9_7_z_10p r 2)
    (cut3_2_9_7s r h6)
    (cut3_9_z_us r 9 2 h14)
    (cut3_10_9_us r 3 h8)
    (cut3_7_9_10s r h5)
    (cut10_2_z_up r 3 7)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h9)
    (cut7_9_10_up r 2 h18)
    (cut7_3_10_9p r h16)
    (cut7_10_z_us r 10 3 h13)

theorem seed27246 (r : Model) : Yes (asgn r) (seeds 27246) :=
  moveClause r 27246 (sparseMask 0x30503ce03e2041904ea0879093d09d00aaf0b1531bd31c532253295382f383138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_3_8_9s r h7)
    (cut2_10_8_us r 3 h10)
    (cut2_8_z_10s r 8 h9)
    (cut9_2_z_up r 2 8 h14)
    (cut9_3_z_up r 2 9 h15)
    (cut9_10_z_up r 2 3)
    (cut9_8_z_10p r 2)
    (cut3_2_9_8s r h6)
    (cut3_9_z_us r 9 2 h12)
    (cut3_10_9_us r 3 h8)
    (cut3_8_9_10s r h5)
    (cut10_2_z_up r 3 8)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h13)
    (cut8_9_10_up r 2)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)

theorem seed27247 (r : Model) : Yes (asgn r) (seeds 27247) :=
  moveClause r 27247 (sparseMask 0x31104ea052105ec093d094b099d09a90aaf0b150b4131fd320132293283328532f138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_4_10_9s r h6)
    (cut2_3_10_us r 4 h12)
    (cut2_10_z_us r 10 3 h14)
    (cut9_2_z_10p r 2)
    (cut9_4_z_up r 2 9 h18)
    (cut9_3_z_up r 2 4 h17)
    (cut9_10_z_up r 2 3)
    (cut4_2_9_10s r h5)
    (cut4_9_z_us r 9 2 h15)
    (cut4_3_9_us r 4 h8)
    (cut4_10_9_us r 3 h7)
    (cut3_2_z_10s r 4 h11)
    (cut3_9_z_us r 4 2 h16)
    (cut3_4_z_9s r 4 h9)
    (cut3_10_z_us r 4 3 h13)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_4_z_up r 3 9)
    (cut10_3_z_up r 3 4)

theorem seed27248 (r : Model) : Yes (asgn r) (seeds 27248) :=
  moveClause r 27248 (sparseMask 0x3bd03e2040d04c504ea052105ec07f308070856092f094b09690aaf0ad10b633153315731d131d5326332eb32ed37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 4 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_4_z_9s r 3 h11)
    (cut2_7_z_us r 3 4 h18)
    (cut2_3_z_7s r 3 h13)
    (cut9_2_z_up r 2 3 h21)
    (cut9_4_z_up r 2 9 h23)
    (cut9_7_z_up r 2 4 h24)
    (cut9_3_z_up r 2 7 h22)
    (cut4_2_9_us r 3 h10)
    (cut4_9_z_us r 9 2 h15)
    (cut4_7_9_us r 4 h8)
    (cut4_3_9_7s r h5)
    (cut7_2_z_us r 4 3 h20)
    (cut7_9_z_us r 4 2 h14)
    (cut7_4_z_9s r 4 h7)
    (cut7_3_z_us r 4 7 h19)
    (cut3_2_7_us r 3 h12)
    (cut3_9_7_us r 2 h9)
    (cut3_4_7_9s r h6)
    (cut3_7_z_us r 7 4 h17)

theorem seed27249 (r : Model) : Yes (asgn r) (seeds 27249) :=
  moveClause r 27249 (sparseMask 0x311052105ec0856094b0969097909cd0aaf0b63318b321d3221322932eb32ed37d938bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_4_10_9s r h6)
    (cut2_7_10_us r 4 h12)
    (cut2_10_z_7s r 10 h13)
    (cut9_2_z_10p r 2)
    (cut9_4_z_up r 2 9 h17)
    (cut9_7_z_up r 2 4 h18)
    (cut9_10_z_up r 2 7)
    (cut4_2_9_10s r h5)
    (cut4_9_z_us r 9 2 h16)
    (cut4_7_9_us r 4 h9)
    (cut4_10_9_7s r h7)
    (cut7_2_z_10s r 4 h11)
    (cut7_9_z_us r 4 2 h15)
    (cut7_4_z_9s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_2_z_up r 7 10)
    (cut10_9_z_up r 7 2)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed27250 (r : Model) : Yes (asgn r) (seeds 27250) :=
  moveClause r 27250 (sparseMask 0x3d103e2041304d904ea052105da05ec08a108b308f6092f094b096e0aaf0ad10b6b3191319531d131d5327b32ef38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h14)
    (cut2_4_z_9s r 3 h10)
    (cut2_8_z_us r 3 4 h16)
    (cut2_3_z_8s r 3 h12)
    (cut9_2_z_up r 2 3 h19)
    (cut9_4_z_up r 2 9 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut9_3_z_up r 2 8 h20)
    (cut4_2_9_us r 3 h9)
    (cut4_9_z_us r 9 2 h13)
    (cut4_8_9_us r 4 h7)
    (cut4_3_9_8s r h5)
    (cut8_2_z_us r 4 3 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_4_z_9p r 4 h21)
    (cut8_3_z_us r 4 8 h17)
    (cut3_2_8_us r 3 h11)
    (cut3_9_8_us r 2 h8)
    (cut3_4_8_9s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed27251 (r : Model) : Yes (asgn r) (seeds 27251) :=
  moveClause r 27251 (sparseMask 0x2f303d103e2052105da05ec061506c106d008d508f6094b096e0aaf0b6b30f9310331a131a532ef336f3577357938773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_4_5_9s r h8)
    (cut2_8_5_us r 4 h14)
    (cut2_5_z_8s r 5 h12)
    (cut9_2_z_up r 2 5 h19)
    (cut9_4_z_up r 2 9 h21)
    (cut9_8_z_up r 2 4 h23)
    (cut9_5_z_up r 2 8 h22)
    (cut4_2_9_5s r h7)
    (cut4_9_z_us r 9 2 h15)
    (cut4_8_9_us r 4 h10)
    (cut4_5_9_8s r h6)
    (cut8_2_z_us r 4 5 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_4_z_9p r 4 h20)
    (cut8_5_z_us r 4 8 h17)
    (cut5_2_8_us r 5 h11)
    (cut5_9_8_us r 2 h9)
    (cut5_4_8_9s r h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed27252 (r : Model) : Yes (asgn r) (seeds 27252) :=
  moveClause r 27252 (sparseMask 0x2f903d103e2052105da05ec06f30791079e08e308f6094b096e0aaf0b6b3139314331a931ad32ef33f136773679387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7272 r) rfl
  let h8 := neg h (eq7271 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h13)
    (cut2_4_6_9s r h8)
    (cut2_8_6_us r 4 h14)
    (cut2_6_z_8s r 6 h12)
    (cut9_2_z_up r 2 6 h19)
    (cut9_4_z_up r 2 9 h21)
    (cut9_8_z_up r 2 4 h23)
    (cut9_6_z_up r 2 8 h22)
    (cut4_2_9_6s r h7)
    (cut4_9_z_us r 9 2 h15)
    (cut4_8_9_us r 4 h10)
    (cut4_6_9_8s r h6)
    (cut8_2_z_us r 4 6 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_4_z_9p r 4 h20)
    (cut8_6_z_us r 4 8 h17)
    (cut6_2_8_us r 6 h11)
    (cut6_9_8_us r 2 h9)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed27253 (r : Model) : Yes (asgn r) (seeds 27253) :=
  moveClause r 27253 (sparseMask 0x31103ce052105da05ec08f6094b096e097d09d00aaf0b6b31c53225322932ef388138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h9)
    (cut2_4_10_9s r h6)
    (cut2_8_10_us r 4 h10)
    (cut2_10_z_8s r 10 h11)
    (cut9_2_z_10p r 2)
    (cut9_4_z_up r 2 9 h15)
    (cut9_8_z_up r 2 4 h16)
    (cut9_10_z_up r 2 8)
    (cut4_2_9_10s r h5)
    (cut4_9_z_us r 9 2 h12)
    (cut4_8_9_us r 4 h8)
    (cut4_10_9_8s r h7)
    (cut8_2_z_10p r 4 h13)
    (cut8_9_z_up r 4 2 h17)
    (cut8_4_z_9p r 4 h14)
    (cut8_10_z_up r 4 8 h18)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed27254 (r : Model) : Yes (asgn r) (seeds 27254) :=
  moveClause r 27254 (sparseMask 0x3e2041f052105ec092f094b099d09a90aaf0ad10b7531d131d531fd320132ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_4_z_9s r 3 h12)
    (cut2_10_z_us r 3 4 h14)
    (cut2_3_z_10s r 3 h10)
    (cut9_2_z_up r 2 3 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut9_3_z_10p r 2)
    (cut4_2_9_us r 3 h11)
    (cut4_9_z_us r 9 2 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_3_9_10s r h5)
    (cut10_2_z_up r 4 3)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_3_z_up r 4 10)
    (cut3_2_10_us r 3 h9)
    (cut3_9_10_us r 2 h8)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h13)

theorem seed27255 (r : Model) : Yes (asgn r) (seeds 27255) :=
  moveClause r 27255 (sparseMask 0x2f303e2052105ec0621094b09bf0aaf0b753103310d320d321132f1339b3577357938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h14)
    (cut2_4_5_9s r h8)
    (cut2_10_5_us r 4 h13)
    (cut2_5_z_10s r 5 h12)
    (cut9_2_z_up r 2 5 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut9_5_z_10p r 2)
    (cut4_2_9_5s r h7)
    (cut4_9_z_us r 9 2 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut10_2_z_up r 4 5)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h11)
    (cut5_9_10_us r 2 h9)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed27256 (r : Model) : Yes (asgn r) (seeds 27256) :=
  moveClause r 27256 (sparseMask 0x8b010f03e205ec0621094b09bf0aaf0b753103310d320d321132f1339b3577357938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 2 9 4 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h14)
    (cut2_4_5_9s r h8)
    (cut2_10_5_us r 4 h13)
    (cut2_5_z_10s r 5 h12)
    (cut9_2_z_up r 2 5 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut9_5_z_10p r 2)
    (cut4_2_9_5s r h7)
    (cut4_9_z_us r 9 2 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut10_2_z_up r 4 5)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h11)
    (cut5_9_10_us r 2 h9)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed27257 (r : Model) : Yes (asgn r) (seeds 27257) :=
  moveClause r 27257 (sparseMask 0x2f903e2052105ec06ff094b09c70aaf0b753143314d3215321932f134113677367938df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7272 r) rfl
  let h8 := neg h (eq7271 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h14)
    (cut2_4_6_9s r h8)
    (cut2_10_6_us r 4 h13)
    (cut2_6_z_10s r 6 h12)
    (cut9_2_z_up r 2 6 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut9_6_z_10p r 2)
    (cut4_2_9_6s r h7)
    (cut4_9_z_us r 9 2 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_6_9_10s r h6)
    (cut10_2_z_up r 4 6)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h11)
    (cut6_9_10_us r 2 h9)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed27258 (r : Model) : Yes (asgn r) (seeds 27258) :=
  moveClause r 27258 (sparseMask 0x2ff03e2052105c205ec07c7094b096609cd0aaf0b753181318b321d322132f1376f377138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 9 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_4_7_9s r h7)
    (cut2_10_7_us r 4 h11)
    (cut2_7_z_10s r 7 h10)
    (cut9_2_z_up r 2 7 h15)
    (cut9_4_z_up r 2 9 h17)
    (cut9_10_z_up r 2 4)
    (cut9_7_z_10p r 2)
    (cut4_2_9_7s r h6)
    (cut4_9_z_us r 9 2 h14)
    (cut4_10_9_us r 4 h8)
    (cut4_7_9_10s r h5)
    (cut10_2_z_up r 4 7)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h9)
    (cut7_9_10_up r 2 h18)
    (cut7_4_10_9p r h16)
    (cut7_10_z_us r 10 4 h13)

theorem seed27259 (r : Model) : Yes (asgn r) (seeds 27259) :=
  moveClause r 27259 (sparseMask 0x30503ce03e2052105ec0879094b09d00aaf0b7531bd31c5322532f13833383538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_4_8_9s r h7)
    (cut2_10_8_us r 4 h10)
    (cut2_8_z_10s r 8 h9)
    (cut9_2_z_up r 2 8 h14)
    (cut9_4_z_up r 2 9 h15)
    (cut9_10_z_up r 2 4)
    (cut9_8_z_10p r 2)
    (cut4_2_9_8s r h6)
    (cut4_9_z_us r 9 2 h12)
    (cut4_10_9_us r 4 h8)
    (cut4_8_9_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h13)
    (cut8_9_10_up r 2)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)

theorem seed27260 (r : Model) : Yes (asgn r) (seeds 27260) :=
  moveClause r 27260 (sparseMask 0x97010f03ce03e205ec0879094b09d00aaf0b7531bd31c5322532f13833383538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 9 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_4_8_9s r h7)
    (cut2_10_8_us r 4 h10)
    (cut2_8_z_10s r 8 h9)
    (cut9_2_z_up r 2 8 h14)
    (cut9_4_z_up r 2 9 h15)
    (cut9_10_z_up r 2 4)
    (cut9_8_z_10p r 2)
    (cut4_2_9_8s r h6)
    (cut4_9_z_us r 9 2 h12)
    (cut4_10_9_us r 4 h8)
    (cut4_8_9_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h13)
    (cut8_9_10_up r 2)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)

theorem seed27261 (r : Model) : Yes (asgn r) (seeds 27261) :=
  moveClause r 27261 (sparseMask 0x2f903a703e2040104af04ea061b06d0072f079e095709610aaf0af9314332333239328732893377337935433545367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 5 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h15)
    (cut2_5_6_9s r h6)
    (cut2_3_6_5s r h8)
    (cut2_6_z_us r 6 3 h18)
    (cut9_2_z_up r 2 6 h21)
    (cut9_5_z_up r 2 9 h23)
    (cut9_3_z_up r 2 5 h22)
    (cut9_6_z_up r 2 3 h24)
    (cut5_2_9_6s r h5)
    (cut5_9_z_us r 9 2 h17)
    (cut5_3_9_us r 5 h11)
    (cut5_6_9_us r 3 h10)
    (cut3_2_5_6s r h7)
    (cut3_9_5_us r 2 h13)
    (cut3_5_z_9s r 5 h12)
    (cut3_6_5_us r 3 h14)
    (cut6_2_z_us r 3 6 h20)
    (cut6_9_z_us r 3 2 h16)
    (cut6_5_z_9s r 3 h9)
    (cut6_3_z_us r 3 5 h19)

theorem seed27262 (r : Model) : Yes (asgn r) (seeds 27262) :=
  moveClause r 27262 (sparseMask 0x311040104ea061b06d00957099d0aaf0b1532293239323b3287328933873583358538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6720 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h14)
    (cut2_5_10_9s r h6)
    (cut2_3_10_5s r h8)
    (cut2_10_z_us r 10 3 h15)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h18)
    (cut9_3_z_up r 2 5 h17)
    (cut9_10_z_up r 2 3)
    (cut5_2_9_10s r h5)
    (cut5_9_z_us r 9 2 h16)
    (cut5_3_9_us r 5 h10)
    (cut5_10_9_us r 3 h9)
    (cut3_2_5_10s r h7)
    (cut3_9_5_us r 2 h13)
    (cut3_5_z_9s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_5_z_up r 3 9)
    (cut10_3_z_up r 3 5)

theorem seed27263 (r : Model) : Yes (asgn r) (seeds 27263) :=
  moveClause r 27263 (sparseMask 0x9f013d040104ea06d00957099d0aaf0b1532293239323b3287328933873583358538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6720 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 9 5 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h14)
    (cut2_5_10_9s r h6)
    (cut2_3_10_5s r h8)
    (cut2_10_z_us r 10 3 h15)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h18)
    (cut9_3_z_up r 2 5 h17)
    (cut9_10_z_up r 2 3)
    (cut5_2_9_10s r h5)
    (cut5_9_z_us r 9 2 h16)
    (cut5_3_9_us r 5 h10)
    (cut5_10_9_us r 3 h9)
    (cut3_2_5_10s r h7)
    (cut3_9_5_us r 2 h13)
    (cut3_5_z_9s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_5_z_up r 3 9)
    (cut10_3_z_up r 3 5)

theorem seed27264 (r : Model) : Yes (asgn r) (seeds 27264) :=
  moveClause r 27264 (sparseMask 0x30503d103e2050905db05ec061b06c006d008a108f60957096e0aaf0b6b31bd32b332b532e332e533833567356938373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 5 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h14)
    (cut2_5_8_9s r h6)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut9_2_z_up r 2 8 h19)
    (cut9_5_z_up r 2 9 h22)
    (cut9_4_z_up r 2 5 h20)
    (cut9_8_z_up r 2 4 h23)
    (cut5_2_9_8s r h5)
    (cut5_9_z_us r 9 2 h15)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut4_2_5_8s r h7)
    (cut4_9_5_us r 2 h12)
    (cut4_5_z_9s r 5 h11)
    (cut4_8_5_us r 4 h13)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_5_z_9p r 4 h21)
    (cut8_4_z_us r 4 5 h17)

theorem seed27265 (r : Model) : Yes (asgn r) (seeds 27265) :=
  moveClause r 27265 (sparseMask 0x93013d03bd03e206d006e70781079e07b5083d08560957096109690aaf312f316f318133773379337f355b370337733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq7129 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 5 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_5_7_9s r h6)
    (cut2_6_7_5s r h8)
    (cut2_7_z_6s r 7 h14)
    (cut9_2_z_up r 2 7 h21)
    (cut9_5_z_up r 2 9 h22)
    (cut9_6_z_up r 2 5 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut5_2_9_7s r h5)
    (cut5_9_z_us r 9 2 h17)
    (cut5_6_9_us r 5 h11)
    (cut5_7_9_6s r h7)
    (cut6_2_z_7s r 5 h13)
    (cut6_9_z_us r 5 2 h16)
    (cut6_5_z_9s r 5 h10)
    (cut6_7_z_us r 5 6 h18)
    (cut7_2_z_us r 6 7 h20)
    (cut7_9_z_us r 6 2 h15)
    (cut7_5_z_9s r 6 h9)
    (cut7_6_z_us r 6 5 h19)

theorem seed27266 (r : Model) : Yes (asgn r) (seeds 27266) :=
  moveClause r 27266 (sparseMask 0x2f903bd03e2061b06d006ed0781079e07b1083d0856095709690aaf3143316b316f337d337f33e3354b367b367d37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq7121 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6890 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h15)
    (cut2_5_6_9s r h8)
    (cut2_7_6_5s r h9)
    (cut2_6_z_7s r 6 h14)
    (cut9_2_z_up r 2 6 h21)
    (cut9_5_z_up r 2 9 h22)
    (cut9_7_z_up r 2 5 h24)
    (cut9_6_z_up r 2 7 h23)
    (cut5_2_9_6s r h7)
    (cut5_9_z_us r 9 2 h17)
    (cut5_7_9_us r 5 h12)
    (cut5_6_9_7s r h6)
    (cut7_2_z_us r 5 6 h20)
    (cut7_9_z_us r 5 2 h16)
    (cut7_5_z_9s r 5 h11)
    (cut7_6_z_us r 5 7 h19)
    (cut6_2_7_us r 6 h13)
    (cut6_9_7_us r 2 h10)
    (cut6_5_7_9s r h5)
    (cut6_7_z_us r 7 5 h18)

theorem seed27267 (r : Model) : Yes (asgn r) (seeds 27267) :=
  moveClause r 27267 (sparseMask 0x30503d103e2061b06c006d007b1084b0856086d08ef08f609570969096e0aaf317731b531bd337d337f356d37f338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7461 r) rfl
  let h8 := neg h (eq7138 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_5_8_9s r h6)
    (cut2_7_8_5s r h8)
    (cut2_8_z_7s r 8 h13)
    (cut9_2_z_up r 2 8 h19)
    (cut9_5_z_up r 2 9 h21)
    (cut9_7_z_up r 2 5 h22)
    (cut9_8_z_up r 2 7 h23)
    (cut5_2_9_8s r h5)
    (cut5_9_z_us r 9 2 h15)
    (cut5_7_9_us r 5 h10)
    (cut5_8_9_7s r h7)
    (cut7_2_z_8s r 5 h12)
    (cut7_9_z_us r 5 2 h14)
    (cut7_5_z_9s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_9_z_up r 7 2 h24)
    (cut8_5_z_9p r 7 h20)
    (cut8_7_z_us r 7 5 h17)

theorem seed27268 (r : Model) : Yes (asgn r) (seeds 27268) :=
  moveClause r 27268 (sparseMask 0x311061b06d007b1085609570969097909cd0aaf318b32213229337d337f358d37f538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7462 r) rfl
  let h8 := neg h (eq7154 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h11)
    (cut2_5_10_9s r h6)
    (cut2_7_10_5s r h8)
    (cut2_10_z_7s r 10 h13)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h17)
    (cut9_7_z_up r 2 5 h18)
    (cut9_10_z_up r 2 7)
    (cut5_2_9_10s r h5)
    (cut5_9_z_us r 9 2 h16)
    (cut5_7_9_us r 5 h10)
    (cut5_10_9_7s r h7)
    (cut7_2_z_10s r 5 h12)
    (cut7_9_z_us r 5 2 h15)
    (cut7_5_z_9s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_2_z_up r 7 10)
    (cut10_9_z_up r 7 2)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed27269 (r : Model) : Yes (asgn r) (seeds 27269) :=
  moveClause r 27269 (sparseMask 0x3d103e2041304d904ea061b06c006d0086508f6092f0957096e0aaf0ad130f93191319531d931dd3237327b3383385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_5_z_9s r 3 h11)
    (cut2_8_z_5s r 3 h14)
    (cut2_3_z_8s r 3 h13)
    (cut9_2_z_up r 2 3 h19)
    (cut9_5_z_up r 2 9 h22)
    (cut9_8_z_up r 2 5 h23)
    (cut9_3_z_up r 2 8 h20)
    (cut5_2_9_us r 3 h10)
    (cut5_9_z_us r 9 2 h15)
    (cut5_8_9_us r 5 h7)
    (cut5_3_9_8s r h5)
    (cut8_2_z_us r 5 3 h18)
    (cut8_9_z_up r 5 2 h24)
    (cut8_5_z_9p r 5 h21)
    (cut8_3_z_us r 5 8 h17)
    (cut3_2_8_us r 3 h12)
    (cut3_9_8_us r 2 h8)
    (cut3_5_8_9s r h6)
    (cut3_8_z_5s r 8 h9)

theorem seed27270 (r : Model) : Yes (asgn r) (seeds 27270) :=
  moveClause r 27270 (sparseMask 0x93013d03d103e206ae06c006d007bb084b0856086508ef08f609570968096e0aaf318131b131b53383355d377337753893) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq7130 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1197 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 5 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_5_7_9s r h7)
    (cut2_8_7_5s r h8)
    (cut2_7_z_8s r 7 h11)
    (cut9_2_z_up r 2 7 h17)
    (cut9_5_z_up r 2 9 h20)
    (cut9_8_z_up r 2 5 h22)
    (cut9_7_z_up r 2 8 h21)
    (cut5_2_9_7s r h6)
    (cut5_9_z_us r 9 2 h13)
    (cut5_8_9_us r 5 h9)
    (cut5_7_9_8s r h5)
    (cut8_2_z_us r 5 7 h16)
    (cut8_9_z_up r 5 2 h24)
    (cut8_5_z_9p r 5 h19)
    (cut8_7_z_us r 5 8 h15)
    (cut7_2_8_us r 7 h10)
    (cut7_9_8_up r 2 h23)
    (cut7_5_8_9p r h18)
    (cut7_8_z_us r 8 5 h14)

theorem seed27271 (r : Model) : Yes (asgn r) (seeds 27271) :=
  moveClause r 27271 (sparseMask 0x31103ce061b06c006d0086508f60957096e097d09d00aaf31c532293383358f389538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7542 r) rfl
  let h8 := neg h (eq7155 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_5_10_9s r h6)
    (cut2_8_10_5s r h8)
    (cut2_10_z_8s r 10 h11)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h15)
    (cut9_8_z_up r 2 5 h16)
    (cut9_10_z_up r 2 8)
    (cut5_2_9_10s r h5)
    (cut5_9_z_us r 9 2 h12)
    (cut5_8_9_us r 5 h9)
    (cut5_10_9_8s r h7)
    (cut8_2_z_10p r 5 h13)
    (cut8_9_z_up r 5 2 h17)
    (cut8_5_z_9p r 5 h14)
    (cut8_10_z_up r 5 8 h18)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)

theorem seed27272 (r : Model) : Yes (asgn r) (seeds 27272) :=
  moveClause r 27272 (sparseMask 0x3e2041f061b06d0092f095709710aaf0ad1310d31d931dd31fd3201323b32ad338738cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_5_z_9s r 3 h13)
    (cut2_10_z_5s r 3 h14)
    (cut2_3_z_10s r 3 h11)
    (cut9_2_z_up r 2 3 h17)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut9_3_z_10p r 2)
    (cut5_2_9_us r 3 h12)
    (cut5_9_z_us r 9 2 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_3_9_10s r h5)
    (cut10_2_z_up r 5 3)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_3_z_up r 5 10)
    (cut3_2_10_us r 3 h10)
    (cut3_9_10_us r 2 h8)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h9)

theorem seed27273 (r : Model) : Yes (asgn r) (seeds 27273) :=
  moveClause r 27273 (sparseMask 0x3e20527061b06d0092f095709710aaf0b33310d31d931dd3205320932b73301338738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h16)
    (cut2_5_z_9s r 4 h13)
    (cut2_10_z_5s r 4 h14)
    (cut2_4_z_10s r 4 h11)
    (cut9_2_z_up r 2 4 h17)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut9_4_z_10p r 2)
    (cut5_2_9_us r 4 h12)
    (cut5_9_z_us r 9 2 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_4_9_10s r h5)
    (cut10_2_z_up r 5 4)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_4_z_up r 5 10)
    (cut4_2_10_us r 4 h10)
    (cut4_9_10_us r 2 h8)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h9)

theorem seed27274 (r : Model) : Yes (asgn r) (seeds 27274) :=
  moveClause r 27274 (sparseMask 0x2f903e2061b06d006ff0957097109c70aaf314332153219338734113551367b367d38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq7124 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h14)
    (cut2_5_6_9s r h8)
    (cut2_10_6_5s r h9)
    (cut2_6_z_10s r 6 h13)
    (cut9_2_z_up r 2 6 h17)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut9_6_z_10p r 2)
    (cut5_2_9_6s r h7)
    (cut5_9_z_us r 9 2 h16)
    (cut5_10_9_us r 5 h11)
    (cut5_6_9_10s r h6)
    (cut10_2_z_up r 5 6)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut6_2_10_us r 6 h12)
    (cut6_9_10_us r 2 h10)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)

theorem seed27275 (r : Model) : Yes (asgn r) (seeds 27275) :=
  moveClause r 27275 (sparseMask 0x2ff03e2061b06aa06d007c709570966097109cd0aaf3181321d3221338735613773377538eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq7132 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 9 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_5_7_9s r h7)
    (cut2_10_7_5s r h8)
    (cut2_7_z_10s r 7 h11)
    (cut9_2_z_up r 2 7 h15)
    (cut9_5_z_up r 2 9 h17)
    (cut9_10_z_up r 2 5)
    (cut9_7_z_10p r 2)
    (cut5_2_9_7s r h6)
    (cut5_9_z_us r 9 2 h14)
    (cut5_10_9_us r 5 h9)
    (cut5_7_9_10s r h5)
    (cut10_2_z_up r 5 7)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut7_2_10_us r 7 h10)
    (cut7_9_10_up r 2 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)

theorem seed27276 (r : Model) : Yes (asgn r) (seeds 27276) :=
  moveClause r 27276 (sparseMask 0x93013d03e206aa06d007c709570966097109cd0aaf3181321d3221338735613773377538eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq7132 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 9 5 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_5_7_9s r h7)
    (cut2_10_7_5s r h8)
    (cut2_7_z_10s r 7 h11)
    (cut9_2_z_up r 2 7 h15)
    (cut9_5_z_up r 2 9 h17)
    (cut9_10_z_up r 2 5)
    (cut9_7_z_10p r 2)
    (cut5_2_9_7s r h6)
    (cut5_9_z_us r 9 2 h14)
    (cut5_10_9_us r 5 h9)
    (cut5_7_9_10s r h5)
    (cut10_2_z_up r 5 7)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut7_2_10_us r 7 h10)
    (cut7_9_10_up r 2 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)

theorem seed27277 (r : Model) : Yes (asgn r) (seeds 27277) :=
  moveClause r 27277 (sparseMask 0x30503ce03e2061b06d008790957097109d00aaf31bd3225338735713837383938ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq7140 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_5_8_9s r h7)
    (cut2_10_8_5s r h8)
    (cut2_8_z_10s r 8 h10)
    (cut9_2_z_up r 2 8 h14)
    (cut9_5_z_up r 2 9 h15)
    (cut9_10_z_up r 2 5)
    (cut9_8_z_10p r 2)
    (cut5_2_9_8s r h6)
    (cut5_9_z_us r 9 2 h12)
    (cut5_10_9_us r 5 h9)
    (cut5_8_9_10s r h5)
    (cut10_2_z_up r 5 8)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h13)
    (cut8_9_10_up r 2)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)

theorem seed27278 (r : Model) : Yes (asgn r) (seeds 27278) :=
  moveClause r 27278 (sparseMask 0x97013d03ce03e206d008790957097109d00aaf31bd3225338735713837383938ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq7140 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 9 5 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_5_8_9s r h7)
    (cut2_10_8_5s r h8)
    (cut2_8_z_10s r 8 h10)
    (cut9_2_z_up r 2 8 h14)
    (cut9_5_z_up r 2 9 h15)
    (cut9_10_z_up r 2 5)
    (cut9_8_z_10p r 2)
    (cut5_2_9_8s r h6)
    (cut5_9_z_us r 9 2 h12)
    (cut5_10_9_us r 5 h9)
    (cut5_8_9_10s r h5)
    (cut10_2_z_up r 5 8)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h13)
    (cut8_9_10_up r 2)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)

theorem seed27279 (r : Model) : Yes (asgn r) (seeds 27279) :=
  moveClause r 27279 (sparseMask 0x3d00930165018f01c003bd03e2079e07f30856096109690aaf0c0b312b313d313f31453181339d339f33f933fb37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6907 r) rfl
  let h10 := neg h (eq6906 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 6 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_6_7_9s r h6)
    (cut2_0_7_6s r h9)
    (cut2_7_z_us r 7 0 h18)
    (cut9_2_z_up r 2 7 h22)
    (cut9_6_z_up r 2 9 h23)
    (cut9_0_z_up r 2 6 h21)
    (cut9_7_z_up r 2 0 h24)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h17)
    (cut6_0_9_us r 6 h12)
    (cut6_7_9_us r 0 h8)
    (cut0_2_6_7s r h10)
    (cut0_9_6_us r 2 h13)
    (cut0_6_z_9s r 6 h14)
    (cut0_7_6_us r 0 h15)
    (cut7_2_z_us r 0 7 h19)
    (cut7_9_z_us r 0 2 h16)
    (cut7_6_z_9s r 0 h7)
    (cut7_0_z_us r 0 6 h20)

theorem seed27280 (r : Model) : Yes (asgn r) (seeds 27280) :=
  moveClause r 27280 (sparseMask 0x37503e2040704ea056305ec06f9079e092f094b09610aaf0adf0b333113311731e131e532413243324d328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_z_us r 4 2 h18)
    (cut2_6_z_9s r 4 h13)
    (cut2_3_z_6s r 4 h15)
    (cut2_4_z_us r 4 3 h19)
    (cut9_2_z_up r 2 4 h21)
    (cut9_6_z_up r 2 9 h24)
    (cut9_3_z_up r 2 6 h22)
    (cut9_4_z_up r 2 3 h23)
    (cut6_2_9_us r 4 h12)
    (cut6_9_z_us r 9 2 h16)
    (cut6_3_9_us r 6 h7)
    (cut6_4_9_us r 3 h5)
    (cut3_2_6_us r 4 h14)
    (cut3_9_6_us r 2 h9)
    (cut3_6_z_9s r 6 h8)
    (cut3_4_6_us r 3 h11)
    (cut4_2_z_us r 3 4 h20)
    (cut4_9_z_us r 3 2 h17)
    (cut4_6_z_9s r 3 h6)
    (cut4_3_z_6s r 3 h10)

theorem seed27281 (r : Model) : Yes (asgn r) (seeds 27281) :=
  moveClause r 27281 (sparseMask 0x8b0165038f03e2040704ea065506d0079e095709610aaf0aed310331e532453247324d328b328d3377337935433545357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq7118 r) rfl
  let h7 := neg h (eq7117 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6735 r) rfl
  let h14 := neg h (eq6734 r) rfl
  let h15 := neg h (eq6686 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 9 6 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h16)
    (cut2_6_5_9s r h5)
    (cut2_3_5_6s r h7)
    (cut2_5_z_us r 5 3 h19)
    (cut9_2_z_up r 2 5 h21)
    (cut9_6_z_up r 2 9 h24)
    (cut9_3_z_up r 2 6 h22)
    (cut9_5_z_up r 2 3 h23)
    (cut6_2_9_us r 5 h15)
    (cut6_9_z_us r 9 2 h17)
    (cut6_3_9_us r 6 h10)
    (cut6_5_9_us r 3 h8)
    (cut3_2_6_5s r h6)
    (cut3_9_6_us r 2 h12)
    (cut3_6_z_9s r 6 h11)
    (cut3_5_6_us r 3 h14)
    (cut5_2_z_us r 3 5 h20)
    (cut5_9_z_us r 3 2 h18)
    (cut5_6_z_9s r 3 h9)
    (cut5_3_z_6s r 3 h13)

theorem seed27282 (r : Model) : Yes (asgn r) (seeds 27282) :=
  moveClause r 27282 (sparseMask 0x311040704ea06f9079e0961099d0aaf0b153229324d324f328b328d34033685368738c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7279 r) rfl
  let h8 := neg h (eq7278 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6720 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h14)
    (cut2_6_10_9s r h6)
    (cut2_3_10_6s r h8)
    (cut2_10_z_us r 10 3 h15)
    (cut9_2_z_10p r 2)
    (cut9_6_z_up r 2 9 h18)
    (cut9_3_z_up r 2 6 h17)
    (cut9_10_z_up r 2 3)
    (cut6_2_9_10s r h5)
    (cut6_9_z_us r 9 2 h16)
    (cut6_3_9_us r 6 h10)
    (cut6_10_9_us r 3 h9)
    (cut3_2_6_10s r h7)
    (cut3_9_6_us r 2 h13)
    (cut3_6_z_9s r 6 h11)
    (cut3_10_6_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)

theorem seed27283 (r : Model) : Yes (asgn r) (seeds 27283) :=
  moveClause r 27283 (sparseMask 0x35303e2045b04ea050f05ec06f9079e092f093d09610aaf0ad10b41311b311f31e131e532413243328b328d32c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h18)
    (cut2_6_z_9s r 3 h13)
    (cut2_4_z_6s r 3 h15)
    (cut2_3_z_us r 3 4 h19)
    (cut9_2_z_up r 2 3 h21)
    (cut9_6_z_up r 2 9 h24)
    (cut9_4_z_up r 2 6 h23)
    (cut9_3_z_up r 2 4 h22)
    (cut6_2_9_us r 3 h12)
    (cut6_9_z_us r 9 2 h16)
    (cut6_4_9_us r 6 h5)
    (cut6_3_9_us r 4 h8)
    (cut4_2_6_us r 3 h14)
    (cut4_9_6_us r 2 h7)
    (cut4_6_z_9s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_2_z_us r 4 3 h20)
    (cut3_9_z_us r 4 2 h17)
    (cut3_6_z_9s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed27284 (r : Model) : Yes (asgn r) (seeds 27284) :=
  moveClause r 27284 (sparseMask 0x8b0165038f03e2050f05ec065506d0079e095709610aaf0b4d310331e532b932bb32c132e732e93377337935473549357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6793 r) rfl
  let h14 := neg h (eq6792 r) rfl
  let h15 := neg h (eq6686 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 9 6 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h16)
    (cut2_6_5_9s r h5)
    (cut2_4_5_6s r h7)
    (cut2_5_z_us r 5 4 h19)
    (cut9_2_z_up r 2 5 h21)
    (cut9_6_z_up r 2 9 h24)
    (cut9_4_z_up r 2 6 h22)
    (cut9_5_z_up r 2 4 h23)
    (cut6_2_9_us r 5 h15)
    (cut6_9_z_us r 9 2 h17)
    (cut6_4_9_us r 6 h10)
    (cut6_5_9_us r 4 h8)
    (cut4_2_6_5s r h6)
    (cut4_9_6_us r 2 h12)
    (cut4_6_z_9s r 6 h11)
    (cut4_5_6_us r 4 h14)
    (cut5_2_z_us r 4 5 h20)
    (cut5_9_z_us r 4 2 h18)
    (cut5_6_z_9s r 4 h9)
    (cut5_4_z_6s r 4 h13)

theorem seed27285 (r : Model) : Yes (asgn r) (seeds 27285) :=
  moveClause r 27285 (sparseMask 0x30503d103e2060906c106d006f90790079e086508f60961096e0aaf30f931bd334533493377337933ff3669366b383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h14)
    (cut2_6_8_9s r h6)
    (cut2_5_8_6s r h8)
    (cut2_8_z_5s r 8 h15)
    (cut9_2_z_up r 2 8 h19)
    (cut9_6_z_up r 2 9 h22)
    (cut9_5_z_up r 2 6 h20)
    (cut9_8_z_up r 2 5 h23)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_8_9_us r 5 h9)
    (cut5_2_6_8s r h7)
    (cut5_9_6_us r 2 h12)
    (cut5_6_z_9s r 6 h11)
    (cut5_8_6_us r 5 h13)
    (cut8_2_z_us r 5 8 h18)
    (cut8_9_z_up r 5 2 h24)
    (cut8_6_z_9p r 5 h21)
    (cut8_5_z_us r 5 6 h17)

theorem seed27286 (r : Model) : Yes (asgn r) (seeds 27286) :=
  moveClause r 27286 (sparseMask 0x311060906d006f9079e096109710aaf310d32293349334d337733793403368d368f38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7283 r) rfl
  let h8 := neg h (eq7282 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6720 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h14)
    (cut2_6_10_9s r h6)
    (cut2_5_10_6s r h8)
    (cut2_10_z_5s r 10 h15)
    (cut9_2_z_10p r 2)
    (cut9_6_z_up r 2 9 h18)
    (cut9_5_z_up r 2 6 h17)
    (cut9_10_z_up r 2 5)
    (cut6_2_9_10s r h5)
    (cut6_9_z_us r 9 2 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_10_9_us r 5 h9)
    (cut5_2_6_10s r h7)
    (cut5_9_6_us r 2 h13)
    (cut5_6_z_9s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_2_z_up r 5 10)
    (cut10_9_z_up r 5 2)
    (cut10_6_z_up r 5 9)
    (cut10_5_z_up r 5 6)

theorem seed27287 (r : Model) : Yes (asgn r) (seeds 27287) :=
  moveClause r 27287 (sparseMask 0x2f303bd03e2060f06af06d006f9079e07b50856096109690aaf31033163316731e53341335b33f933fb354b357b37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq7121 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h16)
    (cut2_6_5_9s r h7)
    (cut2_7_5_6s r h8)
    (cut2_5_z_7s r 5 h15)
    (cut9_2_z_up r 2 5 h21)
    (cut9_6_z_up r 2 9 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut9_5_z_up r 2 7 h22)
    (cut6_2_9_us r 5 h13)
    (cut6_9_z_us r 9 2 h18)
    (cut6_7_9_us r 6 h10)
    (cut6_5_9_7s r h5)
    (cut7_2_z_us r 6 5 h20)
    (cut7_9_z_us r 6 2 h17)
    (cut7_6_z_9s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_2_7_us r 5 h14)
    (cut5_9_7_us r 2 h11)
    (cut5_6_7_9s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed27288 (r : Model) : Yes (asgn r) (seeds 27288) :=
  moveClause r 27288 (sparseMask 0x8b016503bd03e2060f06af06d0079e07b50856096109690aaf31033163316731e53341335b33f933fb354b357b37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq7121 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 6 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h16)
    (cut2_6_5_9s r h7)
    (cut2_7_5_6s r h8)
    (cut2_5_z_7s r 5 h15)
    (cut9_2_z_up r 2 5 h21)
    (cut9_6_z_up r 2 9 h23)
    (cut9_7_z_up r 2 6 h24)
    (cut9_5_z_up r 2 7 h22)
    (cut6_2_9_us r 5 h13)
    (cut6_9_z_us r 9 2 h18)
    (cut6_7_9_us r 6 h10)
    (cut6_5_9_7s r h5)
    (cut7_2_z_us r 6 5 h20)
    (cut7_9_z_us r 6 2 h17)
    (cut7_6_z_9s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_2_7_us r 5 h14)
    (cut5_9_7_us r 2 h11)
    (cut5_6_7_9s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed27289 (r : Model) : Yes (asgn r) (seeds 27289) :=
  moveClause r 27289 (sparseMask 0x30503d103e206f90790079e07b5084b0856086d08e208ef08f609610969096e0aaf317731b531bd33f933fb366d383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7266 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_6_8_9s r h6)
    (cut2_7_8_6s r h7)
    (cut2_8_z_7s r 8 h12)
    (cut9_2_z_up r 2 8 h18)
    (cut9_6_z_up r 2 9 h20)
    (cut9_7_z_up r 2 6 h21)
    (cut9_8_z_up r 2 7 h23)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h14)
    (cut6_7_9_us r 6 h9)
    (cut6_8_9_7p r h22)
    (cut7_2_z_8s r 6 h11)
    (cut7_9_z_us r 6 2 h13)
    (cut7_6_z_9s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_2_z_us r 7 8 h17)
    (cut8_9_z_up r 7 2 h24)
    (cut8_6_z_9p r 7 h19)
    (cut8_7_z_us r 7 6 h16)

theorem seed27290 (r : Model) : Yes (asgn r) (seeds 27290) :=
  moveClause r 27290 (sparseMask 0x31106f9079e07b5085609610969097909c409cd0aaf318b3221322933f933fb369138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7284 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1251 r) rfl
  fiveTest r.q 2 9 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h10)
    (cut2_6_10_9s r h6)
    (cut2_7_10_6s r h7)
    (cut2_10_z_7s r 10 h12)
    (cut9_2_z_10p r 2)
    (cut9_6_z_up r 2 9 h16)
    (cut9_7_z_up r 2 6 h17)
    (cut9_10_z_up r 2 7)
    (cut6_2_9_10s r h5)
    (cut6_9_z_us r 9 2 h15)
    (cut6_7_9_us r 6 h9)
    (cut6_10_9_7p r h18)
    (cut7_2_z_10s r 6 h11)
    (cut7_9_z_us r 6 2 h14)
    (cut7_6_z_9s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_2_z_up r 7 10)
    (cut10_9_z_up r 7 2)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed27291 (r : Model) : Yes (asgn r) (seeds 27291) :=
  moveClause r 27291 (sparseMask 0x2f303d103e2061506c106d006f90790079e086908f60961096e0aaf310331a131a531e53345336f33ff354d357b388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq7122 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h15)
    (cut2_6_5_9s r h7)
    (cut2_8_5_6s r h8)
    (cut2_5_z_8s r 5 h14)
    (cut9_2_z_up r 2 5 h19)
    (cut9_6_z_up r 2 9 h22)
    (cut9_8_z_up r 2 6 h23)
    (cut9_5_z_up r 2 8 h20)
    (cut6_2_9_us r 5 h12)
    (cut6_9_z_us r 9 2 h16)
    (cut6_8_9_us r 6 h9)
    (cut6_5_9_8s r h5)
    (cut8_2_z_us r 6 5 h18)
    (cut8_9_z_up r 6 2 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_5_z_us r 6 8 h17)
    (cut5_2_8_us r 5 h13)
    (cut5_9_8_us r 2 h10)
    (cut5_6_8_9s r h6)
    (cut5_8_z_6s r 8 h11)

theorem seed27292 (r : Model) : Yes (asgn r) (seeds 27292) :=
  moveClause r 27292 (sparseMask 0x31103ce06f90790079e086908f60961096e097d09c209d00aaf31c5322933ff369338c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7285 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h9)
    (cut2_6_10_9s r h6)
    (cut2_8_10_6s r h7)
    (cut2_10_z_8s r 10 h10)
    (cut9_2_z_10p r 2)
    (cut9_6_z_up r 2 9 h14)
    (cut9_8_z_up r 2 6 h15)
    (cut9_10_z_up r 2 8)
    (cut6_2_9_10s r h5)
    (cut6_9_z_us r 9 2 h11)
    (cut6_8_9_us r 6 h8)
    (cut6_10_9_8p r h17)
    (cut8_2_z_10p r 6 h12)
    (cut8_9_z_up r 6 2 h16)
    (cut8_6_z_9p r 6 h13)
    (cut8_10_z_up r 6 8 h18)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)

theorem seed27293 (r : Model) : Yes (asgn r) (seeds 27293) :=
  moveClause r 27293 (sparseMask 0x3e2041f06f9079e092f096109750aaf0ad1314d31e131e531fd3201324f32ad340338d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_6_z_9s r 3 h13)
    (cut2_10_z_6s r 3 h14)
    (cut2_3_z_10s r 3 h11)
    (cut9_2_z_up r 2 3 h17)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut9_3_z_10p r 2)
    (cut6_2_9_us r 3 h12)
    (cut6_9_z_us r 9 2 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_3_9_10s r h5)
    (cut10_2_z_up r 6 3)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_3_z_up r 6 10)
    (cut3_2_10_us r 3 h10)
    (cut3_9_10_us r 2 h8)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h9)

theorem seed27294 (r : Model) : Yes (asgn r) (seeds 27294) :=
  moveClause r 27294 (sparseMask 0x3e2052706f9079e092f096109750aaf0b33314d31e131e53205320932c33301340338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h16)
    (cut2_6_z_9s r 4 h13)
    (cut2_10_z_6s r 4 h14)
    (cut2_4_z_10s r 4 h11)
    (cut9_2_z_up r 2 4 h17)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut9_4_z_10p r 2)
    (cut6_2_9_us r 4 h12)
    (cut6_9_z_us r 9 2 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_4_9_10s r h5)
    (cut10_2_z_up r 6 4)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_4_z_up r 6 10)
    (cut4_2_10_us r 4 h10)
    (cut4_9_10_us r 2 h8)
    (cut4_6_10_9s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed27295 (r : Model) : Yes (asgn r) (seeds 27295) :=
  moveClause r 27295 (sparseMask 0x2f303e2062106f9079e096109750aaf310331e5320d3211334d339b34033551357b38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq7124 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6686 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h15)
    (cut2_6_5_9s r h7)
    (cut2_10_5_6s r h8)
    (cut2_5_z_10s r 5 h13)
    (cut9_2_z_up r 2 5 h17)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut9_5_z_10p r 2)
    (cut6_2_9_us r 5 h14)
    (cut6_9_z_us r 9 2 h16)
    (cut6_10_9_us r 6 h9)
    (cut6_5_9_10s r h5)
    (cut10_2_z_up r 6 5)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_5_z_up r 6 10)
    (cut5_2_10_us r 5 h12)
    (cut5_9_10_us r 2 h10)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h11)

theorem seed27296 (r : Model) : Yes (asgn r) (seeds 27296) :=
  moveClause r 27296 (sparseMask 0x2ff03e206f9077c079e07c7083809610966097509cd0aaf3181321d32213403365f37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7259 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 9 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_6_7_9s r h6)
    (cut2_10_7_6s r h7)
    (cut2_7_z_10s r 7 h10)
    (cut9_2_z_up r 2 7 h14)
    (cut9_6_z_up r 2 9 h16)
    (cut9_10_z_up r 2 6)
    (cut9_7_z_10p r 2)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_2_z_up r 6 7)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_2_10_us r 7 h9)
    (cut7_9_10_up r 2 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed27297 (r : Model) : Yes (asgn r) (seeds 27297) :=
  moveClause r 27297 (sparseMask 0x93016503e2077c079e07c7083809610966097509cd0aaf3181321d32213403365f37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7259 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 9 6 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h11)
    (cut2_6_7_9s r h6)
    (cut2_10_7_6s r h7)
    (cut2_7_z_10s r 7 h10)
    (cut9_2_z_up r 2 7 h14)
    (cut9_6_z_up r 2 9 h16)
    (cut9_10_z_up r 2 6)
    (cut9_7_z_10p r 2)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_2_z_up r 6 7)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_2_10_us r 7 h9)
    (cut7_9_10_up r 2 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed27298 (r : Model) : Yes (asgn r) (seeds 27298) :=
  moveClause r 27298 (sparseMask 0x30503ce03e206f9079e087908de0961097509d00aaf31bd322534033671383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h10)
    (cut2_6_8_9s r h6)
    (cut2_10_8_6s r h7)
    (cut2_8_z_10s r 8 h9)
    (cut9_2_z_up r 2 8 h13)
    (cut9_6_z_up r 2 9 h14)
    (cut9_10_z_up r 2 6)
    (cut9_8_z_10p r 2)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h11)
    (cut6_10_9_us r 6 h8)
    (cut6_8_9_10p r h15)
    (cut10_2_z_up r 6 8)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut8_2_10_up r 8 h12)
    (cut8_9_10_up r 2)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)

theorem seed27299 (r : Model) : Yes (asgn r) (seeds 27299) :=
  moveClause r 27299 (sparseMask 0x470097018701ab01c003bc03d103e2084a085608a108ee08f60969096e0aaf0c4d3173317b317d318331bd34133415383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6966 r) rfl
  let h7 := neg h (eq6965 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 7 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h8)
    (cut2_7_8_9s r h5)
    (cut2_0_8_7s r h6)
    (cut2_8_z_us r 8 0 h14)
    (cut9_2_z_up r 2 8 h19)
    (cut9_7_z_up r 2 9 h21)
    (cut9_0_z_up r 2 7 h17)
    (cut9_8_z_up r 2 0 h23)
    (cut7_2_9_8p r h18)
    (cut7_9_z_us r 9 2 h13)
    (cut7_0_9_us r 7 h9)
    (cut7_8_9_up r 0 h22)
    (cut0_2_7_8s r h7)
    (cut0_9_7_us r 2 h10)
    (cut0_7_z_9s r 7 h11)
    (cut0_8_7_us r 0 h12)
    (cut8_2_z_us r 0 8 h15)
    (cut8_9_z_up r 0 2 h24)
    (cut8_7_z_9p r 0 h20)
    (cut8_0_z_us r 0 7 h16)

theorem seed27300 (r : Model) : Yes (asgn r) (seeds 27300) :=
  moveClause r 27300 (sparseMask 0x31103b8040d04ea07c108560969099d09ca0aaf0b15322932633265328f3291377f378138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7404 r) rfl
  let h7 := neg h (eq7403 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 7 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h12)
    (cut2_7_10_9s r h5)
    (cut2_3_10_7s r h7)
    (cut2_10_z_us r 10 3 h13)
    (cut9_2_z_10p r 2)
    (cut9_7_z_up r 2 9 h17)
    (cut9_3_z_up r 2 7 h16)
    (cut9_10_z_up r 2 3)
    (cut7_2_9_10p r h15)
    (cut7_9_z_us r 9 2 h14)
    (cut7_3_9_us r 7 h8)
    (cut7_10_9_up r 3 h18)
    (cut3_2_7_10s r h6)
    (cut3_9_7_us r 2 h11)
    (cut3_7_z_9s r 7 h9)
    (cut3_10_7_us r 3 h10)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)

theorem seed27301 (r : Model) : Yes (asgn r) (seeds 27301) :=
  moveClause r 27301 (sparseMask 0x30503bc03d103e2051505db05ec07c1084a085608a108ee08f60969096e0aaf0b6b31bd32cd32cf32eb32ed375b375d383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut2_4_8_7s r h7)
    (cut2_8_z_us r 8 4 h14)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut9_4_z_up r 2 7 h19)
    (cut9_8_z_up r 2 4 h23)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h13)
    (cut7_4_9_us r 7 h8)
    (cut7_8_9_up r 4 h22)
    (cut4_2_7_8s r h6)
    (cut4_9_7_us r 2 h10)
    (cut4_7_z_9s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_2_z_us r 4 8 h16)
    (cut8_9_z_up r 4 2 h24)
    (cut8_7_z_9p r 4 h20)
    (cut8_4_z_us r 4 7 h15)

theorem seed27302 (r : Model) : Yes (asgn r) (seeds 27302) :=
  moveClause r 27302 (sparseMask 0x97018703bc03d103e2051505db05ec084a085608a108ee08f60969096e0aaf0b6b31bd32cd32cf32eb32ed375b375d383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 7 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut2_4_8_7s r h7)
    (cut2_8_z_us r 8 4 h14)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut9_4_z_up r 2 7 h19)
    (cut9_8_z_up r 2 4 h23)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h13)
    (cut7_4_9_us r 7 h8)
    (cut7_8_9_up r 4 h22)
    (cut4_2_7_8s r h6)
    (cut4_9_7_us r 2 h10)
    (cut4_7_z_9s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_2_z_us r 4 8 h16)
    (cut8_9_z_up r 4 2 h24)
    (cut8_7_z_9p r 4 h20)
    (cut8_4_z_us r 4 7 h15)

theorem seed27303 (r : Model) : Yes (asgn r) (seeds 27303) :=
  moveClause r 27303 (sparseMask 0x9f018703b8051505ec08560969099d09ca0aaf0b75322932cf32d132eb32ed3783378538c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7406 r) rfl
  let h7 := neg h (eq7405 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 2 9 7 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h12)
    (cut2_7_10_9s r h5)
    (cut2_4_10_7s r h7)
    (cut2_10_z_us r 10 4 h13)
    (cut9_2_z_10p r 2)
    (cut9_7_z_up r 2 9 h17)
    (cut9_4_z_up r 2 7 h16)
    (cut9_10_z_up r 2 4)
    (cut7_2_9_10p r h15)
    (cut7_9_z_us r 9 2 h14)
    (cut7_4_9_us r 7 h8)
    (cut7_10_9_up r 4 h18)
    (cut4_2_7_10s r h6)
    (cut4_9_7_us r 2 h11)
    (cut4_7_z_9s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed27304 (r : Model) : Yes (asgn r) (seeds 27304) :=
  moveClause r 27304 (sparseMask 0x3e2040104ea060f06d007c10856092f09690aaf0ad130d130d53163316731e931ed32393259325b3291335b337d337f35bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7178 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6688 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 9 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h20)
    (cut2_7_z_9s r 3 h14)
    (cut2_5_z_7s r 3 h16)
    (cut2_3_z_5s r 3 h18)
    (cut9_2_z_up r 2 3 h21)
    (cut9_7_z_up r 2 9 h24)
    (cut9_5_z_up r 2 7 h23)
    (cut9_3_z_up r 2 5 h22)
    (cut7_2_9_us r 3 h13)
    (cut7_9_z_us r 9 2 h19)
    (cut7_5_9_us r 7 h6)
    (cut7_3_9_us r 5 h9)
    (cut5_2_7_us r 3 h15)
    (cut5_9_7_us r 2 h8)
    (cut5_7_z_9s r 7 h7)
    (cut5_3_7_us r 5 h10)
    (cut3_2_5_us r 3 h17)
    (cut3_9_5_us r 2 h12)
    (cut3_7_5_9s r h5)
    (cut3_5_z_7s r 5 h11)

theorem seed27305 (r : Model) : Yes (asgn r) (seeds 27305) :=
  moveClause r 27305 (sparseMask 0x8f018703a703e2060f06d006e7079e0856096109690aaf30e5314331ed33513353335b337d337f33f933fb36573659367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6690 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq6558 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 9 7 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h16)
    (cut2_7_6_9s r h5)
    (cut2_5_6_7s r h7)
    (cut2_6_z_5s r 6 h17)
    (cut9_2_z_up r 2 6 h21)
    (cut9_7_z_up r 2 9 h24)
    (cut9_5_z_up r 2 7 h22)
    (cut9_6_z_up r 2 5 h23)
    (cut7_2_9_us r 6 h15)
    (cut7_9_z_us r 9 2 h18)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h8)
    (cut5_2_7_6s r h6)
    (cut5_9_7_us r 2 h12)
    (cut5_7_z_9s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_2_z_us r 5 6 h20)
    (cut6_9_z_us r 5 2 h19)
    (cut6_7_z_9s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed27306 (r : Model) : Yes (asgn r) (seeds 27306) :=
  moveClause r 27306 (sparseMask 0x30503bc03d103e206ed0791079e07c1084a0856086908ee08f60969096e0aaf313931bd33df33e333f933fb37633765383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut2_6_8_7s r h7)
    (cut2_8_z_6s r 8 h13)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut9_6_z_up r 2 7 h19)
    (cut9_8_z_up r 2 6 h23)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut6_2_7_8s r h6)
    (cut6_9_7_us r 2 h10)
    (cut6_7_z_9s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_2_z_us r 6 8 h16)
    (cut8_9_z_up r 6 2 h24)
    (cut8_7_z_9p r 6 h20)
    (cut8_6_z_us r 6 7 h15)

theorem seed27307 (r : Model) : Yes (asgn r) (seeds 27307) :=
  moveClause r 27307 (sparseMask 0x3d103e2041304c404d904ea07c1084a0856086d08ee08f6092f0969096e0aaf0ad131773191319531e931ed3261327b3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h14)
    (cut2_7_z_9s r 3 h9)
    (cut2_8_z_7s r 3 h12)
    (cut2_3_z_8s r 3 h11)
    (cut9_2_z_up r 2 3 h17)
    (cut9_7_z_up r 2 9 h21)
    (cut9_8_z_up r 2 7 h23)
    (cut9_3_z_up r 2 8 h19)
    (cut7_2_9_us r 3 h8)
    (cut7_9_z_us r 9 2 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_3_9_8p r h18)
    (cut8_2_z_us r 7 3 h16)
    (cut8_9_z_up r 7 2 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_3_z_us r 7 8 h15)
    (cut3_2_8_us r 3 h10)
    (cut3_9_8_us r 2 h6)
    (cut3_7_8_9s r h5)
    (cut3_8_z_7s r 8 h7)

theorem seed27308 (r : Model) : Yes (asgn r) (seeds 27308) :=
  moveClause r 27308 (sparseMask 0x31103b803ce07c1084a0856086d08ee08f60969096e097d09d00aaf31c53229378f38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7411 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq477 r) rfl
  let h11 := pos h (eq488 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 2 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h7)
    (cut2_7_10_9s r h5)
    (cut2_8_10_7s r h6)
    (cut2_10_z_8s r 10 h8)
    (cut9_2_z_10p r 2)
    (cut9_7_z_up r 2 9 h13)
    (cut9_8_z_up r 2 7 h15)
    (cut9_10_z_up r 2 8)
    (cut7_2_9_10p r h10)
    (cut7_9_z_us r 9 2 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_2_z_10p r 7 h11)
    (cut8_9_z_up r 7 2 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed27309 (r : Model) : Yes (asgn r) (seeds 27309) :=
  moveClause r 27309 (sparseMask 0x3e2041f04c007c10856092f0969097909ca0aaf0ad1318b31e931ed31fd3201326532ad38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h14)
    (cut2_7_z_9s r 3 h11)
    (cut2_10_z_7s r 3 h12)
    (cut2_3_z_10s r 3 h9)
    (cut9_2_z_up r 2 3 h15)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut9_3_z_10p r 2)
    (cut7_2_9_us r 3 h10)
    (cut7_9_z_us r 9 2 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_3_9_10p r h16)
    (cut10_2_z_up r 7 3)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)
    (cut10_3_z_up r 7 10)
    (cut3_2_10_us r 3 h8)
    (cut3_9_10_us r 2 h6)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h7)

theorem seed27310 (r : Model) : Yes (asgn r) (seeds 27310) :=
  moveClause r 27310 (sparseMask 0x3e2052705c207c10856092f0969097909ca0aaf0b33318b31e931ed3205320932d1330138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h14)
    (cut2_7_z_9s r 4 h11)
    (cut2_10_z_7s r 4 h12)
    (cut2_4_z_10s r 4 h9)
    (cut9_2_z_up r 2 4 h15)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut9_4_z_10p r 2)
    (cut7_2_9_us r 4 h10)
    (cut7_9_z_us r 9 2 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_4_9_10p r h16)
    (cut10_2_z_up r 7 4)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)
    (cut10_4_z_up r 7 10)
    (cut4_2_10_us r 4 h8)
    (cut4_9_10_us r 2 h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed27311 (r : Model) : Yes (asgn r) (seeds 27311) :=
  moveClause r 27311 (sparseMask 0x2f903e206ff077c07c1083808560969097909ca0aaf314331ed3215321933e73411365f367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h12)
    (cut2_7_6_9s r h5)
    (cut2_10_6_7s r h6)
    (cut2_6_z_10s r 6 h10)
    (cut9_2_z_up r 2 6 h14)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut9_6_z_10p r 2)
    (cut7_2_9_us r 6 h11)
    (cut7_9_z_us r 9 2 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_2_z_up r 7 6)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_us r 6 h9)
    (cut6_9_10_us r 2 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)

theorem seed27312 (r : Model) : Yes (asgn r) (seeds 27312) :=
  moveClause r 27312 (sparseMask 0x30503bc03ce03e207c1085608790969097909ca09d00aaf31bd32253769383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTest r.q 2 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_8_us r 2 h8)
    (cut2_7_8_9s r h5)
    (cut2_10_8_7s r h6)
    (cut2_8_z_10s r 8 h7)
    (cut9_2_z_up r 2 8 h12)
    (cut9_7_z_up r 2 9 h13)
    (cut9_10_z_up r 2 7)
    (cut9_8_z_10p r 2)
    (cut7_2_9_8p r h10)
    (cut7_9_z_us r 9 2 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_2_z_up r 7 8)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_2_10_up r 8 h11)
    (cut8_9_10_up r 2)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed27313 (r : Model) : Yes (asgn r) (seeds 27313) :=
  moveClause r 27313 (sparseMask 0x51008f01a301aa01c003a703d003e2072f0790079e08f60961096e0aaf0bc73133313b314331b731b933a133a333ff3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6909 r) rfl
  let h8 := neg h (eq6908 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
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
  fiveTestAlt r.q 2 9 8 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h11)
    (cut2_8_6_9s r h5)
    (cut2_0_6_8s r h7)
    (cut2_6_z_us r 6 0 h15)
    (cut9_2_z_up r 2 6 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut9_0_z_up r 2 8 h18)
    (cut9_6_z_up r 2 0 h22)
    (cut8_2_9_up r 6 h19)
    (cut8_9_z_up r 9 2 h24)
    (cut8_0_9_up r 8 h17)
    (cut8_6_9_up r 0 h21)
    (cut0_2_8_6s r h8)
    (cut0_9_8_us r 2 h9)
    (cut0_8_z_9s r 8 h10)
    (cut0_6_8_us r 0 h13)
    (cut6_2_z_us r 0 6 h16)
    (cut6_9_z_us r 0 2 h14)
    (cut6_8_z_9s r 0 h6)
    (cut6_0_z_8s r 0 h12)

theorem seed27314 (r : Model) : Yes (asgn r) (seeds 27314) :=
  moveClause r 27314 (sparseMask 0x8b01a301f102c202d4038f03d003e2065506c006d008f60957096e0a1d0aaf3103319f31a331bb31ef338335073509357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq7088 r) rfl
  let h7 := neg h (eq7087 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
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
  fiveTestAlt r.q 2 9 8 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_8_5_9s r h5)
    (cut2_1_5_8s r h6)
    (cut2_5_z_us r 5 1 h15)
    (cut9_2_z_up r 2 5 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut9_1_z_up r 2 8 h18)
    (cut9_5_z_up r 2 1 h22)
    (cut8_2_9_up r 5 h19)
    (cut8_9_z_up r 9 2 h24)
    (cut8_1_9_up r 8 h17)
    (cut8_5_9_up r 1 h21)
    (cut1_2_8_5s r h7)
    (cut1_9_8_us r 2 h10)
    (cut1_8_z_9s r 8 h9)
    (cut1_5_8_us r 1 h12)
    (cut5_2_z_us r 1 5 h16)
    (cut5_9_z_us r 1 2 h14)
    (cut5_8_z_9s r 1 h8)
    (cut5_1_z_8s r 1 h11)

theorem seed27315 (r : Model) : Yes (asgn r) (seeds 27315) :=
  moveClause r 27315 (sparseMask 0x9f01a301f102c202d408f6096e099d0a4d0aaf31bb31c331ef32293817381938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7480 r) rfl
  let h7 := neg h (eq7479 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 8 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h8)
    (cut2_8_10_9s r h5)
    (cut2_1_10_8s r h6)
    (cut2_10_z_us r 10 1 h12)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut9_1_z_up r 2 8 h14)
    (cut9_10_z_up r 2 1)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)
    (cut8_1_9_up r 8 h13)
    (cut8_10_9_up r 1)
    (cut1_2_8_10s r h7)
    (cut1_9_8_us r 2 h11)
    (cut1_8_z_9s r 8 h9)
    (cut1_10_8_us r 1 h10)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut10_8_z_up r 1 9)
    (cut10_1_z_up r 1 8)

theorem seed27316 (r : Model) : Yes (asgn r) (seeds 27316) :=
  moveClause r 27316 (sparseMask 0x2f3038f03d003e2041304d804ea065506c006d0087308f60957096e0aaf0aed3103326f3271327b3293338335633565357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq7134 r) rfl
  let h7 := neg h (eq7133 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_8_5_9s r h5)
    (cut2_3_5_8s r h7)
    (cut2_5_z_us r 5 3 h15)
    (cut9_2_z_up r 2 5 h18)
    (cut9_8_z_up r 2 9 h23)
    (cut9_3_z_up r 2 8 h20)
    (cut9_5_z_up r 2 3 h22)
    (cut8_2_9_up r 5 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut8_3_9_up r 8 h19)
    (cut8_5_9_up r 3 h21)
    (cut3_2_8_5s r h6)
    (cut3_9_8_us r 2 h10)
    (cut3_8_z_9s r 8 h9)
    (cut3_5_8_us r 3 h12)
    (cut5_2_z_us r 3 5 h16)
    (cut5_9_z_us r 3 2 h14)
    (cut5_8_z_9s r 3 h8)
    (cut5_3_z_8s r 3 h11)

theorem seed27317 (r : Model) : Yes (asgn r) (seeds 27317) :=
  moveClause r 27317 (sparseMask 0x9301a303bd03d003e2041304d804ea07f3084a085608ee08f60969096e0aaf0b03318132773279327b329337573759377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 8 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut2_3_7_8s r h7)
    (cut2_7_z_us r 7 3 h14)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut9_3_z_up r 2 8 h19)
    (cut9_7_z_up r 2 3 h21)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)
    (cut8_3_9_up r 8 h18)
    (cut8_7_9_up r 3 h20)
    (cut3_2_8_7s r h6)
    (cut3_9_8_us r 2 h9)
    (cut3_8_z_9s r 8 h8)
    (cut3_7_8_us r 3 h11)
    (cut7_2_z_us r 3 7 h15)
    (cut7_9_z_us r 3 2 h13)
    (cut7_8_z_9p r 3 h22)
    (cut7_3_z_8s r 3 h10)

theorem seed27318 (r : Model) : Yes (asgn r) (seeds 27318) :=
  moveClause r 27318 (sparseMask 0x311041304d804ea087308f6096e099d0aaf0b153229327b327d32933843384538c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7502 r) rfl
  let h7 := neg h (eq7501 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h11)
    (cut2_8_10_9s r h5)
    (cut2_3_10_8s r h7)
    (cut2_10_z_us r 10 3 h12)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut9_3_z_up r 2 8 h14)
    (cut9_10_z_up r 2 3)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut3_2_8_10s r h6)
    (cut3_9_8_us r 2 h10)
    (cut3_8_z_9s r 8 h8)
    (cut3_10_8_us r 3 h9)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_8_z_up r 3 9)
    (cut10_3_z_up r 3 8)

theorem seed27319 (r : Model) : Yes (asgn r) (seeds 27319) :=
  moveClause r 27319 (sparseMask 0x2f3038f03d003e2051b05da05ec065506c006d0087308f60957096e0aaf0b4d310332d332d532df32ef338335673569357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_8_5_9s r h5)
    (cut2_4_5_8s r h7)
    (cut2_5_z_us r 5 4 h15)
    (cut9_2_z_up r 2 5 h18)
    (cut9_8_z_up r 2 9 h23)
    (cut9_4_z_up r 2 8 h20)
    (cut9_5_z_up r 2 4 h22)
    (cut8_2_9_up r 5 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut8_4_9_up r 8 h19)
    (cut8_5_9_up r 4 h21)
    (cut4_2_8_5s r h6)
    (cut4_9_8_us r 2 h10)
    (cut4_8_z_9s r 8 h9)
    (cut4_5_8_us r 4 h12)
    (cut5_2_z_us r 4 5 h16)
    (cut5_9_z_us r 4 2 h14)
    (cut5_8_z_9s r 4 h8)
    (cut5_4_z_8s r 4 h11)

theorem seed27320 (r : Model) : Yes (asgn r) (seeds 27320) :=
  moveClause r 27320 (sparseMask 0x9f01a3051b05da05ec08f6096e099d0aaf0b75322932df32e132ef3847384938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7504 r) rfl
  let h7 := neg h (eq7503 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 8 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h11)
    (cut2_8_10_9s r h5)
    (cut2_4_10_8s r h7)
    (cut2_10_z_us r 10 4 h12)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut9_4_z_up r 2 8 h14)
    (cut9_10_z_up r 2 4)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_2_8_10s r h6)
    (cut4_9_8_us r 2 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed27321 (r : Model) : Yes (asgn r) (seeds 27321) :=
  moveClause r 27321 (sparseMask 0x3d003e2040104d804ea061506c006d0087308f6092f096e0aaf0ad130d130d531a131a531f13239326f3271336f338335bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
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
  fiveTest r.q 2 9 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h16)
    (cut2_8_z_9s r 3 h11)
    (cut2_5_z_8s r 3 h13)
    (cut2_3_z_5s r 3 h15)
    (cut9_2_z_up r 2 3 h18)
    (cut9_8_z_up r 2 9 h23)
    (cut9_5_z_up r 2 8 h22)
    (cut9_3_z_up r 2 5 h20)
    (cut8_2_9_up r 3 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut8_5_9_up r 8 h21)
    (cut8_3_9_up r 5 h19)
    (cut5_2_8_us r 3 h12)
    (cut5_9_8_us r 2 h7)
    (cut5_8_z_9s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut3_2_5_us r 3 h14)
    (cut3_9_5_us r 2 h10)
    (cut3_8_5_9s r h5)
    (cut3_5_z_8s r 5 h9)

theorem seed27322 (r : Model) : Yes (asgn r) (seeds 27322) :=
  moveClause r 27322 (sparseMask 0x2f903a703d003e2061506c006d006e70790079e087308f60961096e0aaf30e5314333633365336f338333ff3669366b3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h13)
    (cut2_8_6_9s r h5)
    (cut2_5_6_8s r h7)
    (cut2_6_z_5s r 6 h14)
    (cut9_2_z_up r 2 6 h18)
    (cut9_8_z_up r 2 9 h23)
    (cut9_5_z_up r 2 8 h20)
    (cut9_6_z_up r 2 5 h22)
    (cut8_2_9_up r 6 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut8_5_9_up r 8 h19)
    (cut8_6_9_up r 5 h21)
    (cut5_2_8_6s r h6)
    (cut5_9_8_us r 2 h10)
    (cut5_8_z_9s r 8 h9)
    (cut5_6_8_us r 5 h12)
    (cut6_2_z_us r 5 6 h16)
    (cut6_9_z_us r 5 2 h15)
    (cut6_8_z_9s r 5 h8)
    (cut6_5_z_8s r 5 h11)

theorem seed27323 (r : Model) : Yes (asgn r) (seeds 27323) :=
  moveClause r 27323 (sparseMask 0x311061506c006d0087308f6096e09710aaf310d3229336f33733383384b384d38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_10_us r 2 h11)
    (cut2_8_10_9s r h5)
    (cut2_5_10_8s r h7)
    (cut2_10_z_5s r 10 h12)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut9_5_z_up r 2 8 h14)
    (cut9_10_z_up r 2 5)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)
    (cut8_5_9_up r 8 h13)
    (cut8_10_9_up r 5)
    (cut5_2_8_10s r h6)
    (cut5_9_8_us r 2 h10)
    (cut5_8_z_9s r 8 h8)
    (cut5_10_8_us r 5 h9)
    (cut10_2_z_up r 5 10)
    (cut10_9_z_up r 5 2)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed27324 (r : Model) : Yes (asgn r) (seeds 27324) :=
  moveClause r 27324 (sparseMask 0x9301a303bd03d003e206f30790079e07b5084a085608ee08f60969096e0aaf312f318133eb33ed33f133ff37633765377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 9 8 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut2_6_7_8s r h7)
    (cut2_7_z_6s r 7 h13)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut9_6_z_up r 2 8 h19)
    (cut9_7_z_up r 2 6 h21)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)
    (cut8_6_9_up r 8 h18)
    (cut8_7_9_up r 6 h20)
    (cut6_2_8_7s r h6)
    (cut6_9_8_us r 2 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_7_8_us r 6 h11)
    (cut7_2_z_us r 6 7 h15)
    (cut7_9_z_us r 6 2 h14)
    (cut7_8_z_9p r 6 h22)
    (cut7_6_z_8s r 6 h10)

theorem seed27325 (r : Model) : Yes (asgn r) (seeds 27325) :=
  moveClause r 27325 (sparseMask 0x3d003e2051505da05ec07bb084a0856087308ee08f6092f0968096e0aaf0b33315b315f31b131b531f132cf32db32dd37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h14)
    (cut2_8_z_9s r 4 h9)
    (cut2_7_z_8s r 4 h11)
    (cut2_4_z_7s r 4 h13)
    (cut9_2_z_up r 2 4 h16)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h20)
    (cut9_4_z_up r 2 7 h18)
    (cut8_2_9_up r 4 h15)
    (cut8_9_z_up r 9 2 h24)
    (cut8_7_9_up r 8 h19)
    (cut8_4_9_up r 7 h17)
    (cut7_2_8_us r 4 h10)
    (cut7_9_8_up r 2 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_4_8_us r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut4_9_7_us r 2 h8)
    (cut4_8_7_9s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed27326 (r : Model) : Yes (asgn r) (seeds 27326) :=
  moveClause r 27326 (sparseMask 0x2f903d003e206ed0790079e07bb084a0856087308e208ee08f60968096e0aaf3143316b316f31b533e333eb33ed366d3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq7266 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h13)
    (cut2_8_6_9s r h5)
    (cut2_7_6_8s r h6)
    (cut2_6_z_7s r 6 h12)
    (cut9_2_z_up r 2 6 h15)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h19)
    (cut9_6_z_up r 2 7 h17)
    (cut8_2_9_up r 6 h14)
    (cut8_9_z_up r 9 2 h24)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut7_2_8_us r 6 h10)
    (cut7_9_8_up r 2 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut6_2_7_us r 6 h11)
    (cut6_9_7_us r 2 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)

theorem seed27327 (r : Model) : Yes (asgn r) (seeds 27327) :=
  moveClause r 27327 (sparseMask 0x3d003e2041f087308f6092f096e097d0aaf0ad131c531f131fd3201327d32ad38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h12)
    (cut2_8_z_9s r 3 h10)
    (cut2_10_z_8s r 3 h11)
    (cut2_3_z_10s r 3 h9)
    (cut9_2_z_up r 2 3 h14)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut9_3_z_10p r 2)
    (cut8_2_9_up r 3 h13)
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut8_3_9_10p r )
    (cut10_2_z_up r 8 3)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)
    (cut10_3_z_up r 8 10)
    (cut3_2_10_us r 3 h8)
    (cut3_9_10_us r 2 h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h7)

theorem seed27328 (r : Model) : Yes (asgn r) (seeds 27328) :=
  moveClause r 27328 (sparseMask 0x3d003e20527087308f6092f096e097d0aaf0b3331c531f13205320932e1330138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h12)
    (cut2_8_z_9s r 4 h10)
    (cut2_10_z_8s r 4 h11)
    (cut2_4_z_10s r 4 h9)
    (cut9_2_z_up r 2 4 h14)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut9_4_z_10p r 2)
    (cut8_2_9_up r 4 h13)
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut8_4_9_10p r )
    (cut10_2_z_up r 8 4)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)
    (cut10_4_z_up r 8 10)
    (cut4_2_10_us r 4 h8)
    (cut4_9_10_us r 2 h6)
    (cut4_8_10_9s r h5)
    (cut4_10_z_8s r 10 h7)

theorem seed27329 (r : Model) : Yes (asgn r) (seeds 27329) :=
  moveClause r 27329 (sparseMask 0x2f303d003e20621087308f6096e097d0aaf3103320d32113373339b3571357f38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7147 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h12)
    (cut2_8_5_9s r h6)
    (cut2_10_5_8s r h7)
    (cut2_5_z_10s r 5 h11)
    (cut9_2_z_up r 2 5 h14)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut9_5_z_10p r 2)
    (cut8_2_9_up r 5 h13)
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut8_5_9_10p r )
    (cut10_2_z_up r 8 5)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)
    (cut10_5_z_up r 8 10)
    (cut5_2_10_us r 5 h10)
    (cut5_9_10_us r 2 h8)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)

theorem seed27330 (r : Model) : Yes (asgn r) (seeds 27330) :=
  moveClause r 27330 (sparseMask 0x2f903d003e206ff087308de08f6096e097d0aaf31433215321933f5341136713681) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := pos h (eq489 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h11)
    (cut2_8_6_9s r h5)
    (cut2_10_6_8s r h6)
    (cut2_6_z_10s r 6 h10)
    (cut9_2_z_up r 2 6 h13)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut9_6_z_10p r 2)
    (cut8_2_9_up r 6 h12)
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut10_2_z_up r 8 6)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut6_2_10_us r 6 h9)
    (cut6_9_10_us r 2 h7)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h8)

theorem seed27331 (r : Model) : Yes (asgn r) (seeds 27331) :=
  moveClause r 27331 (sparseMask 0x2ff03d003e207c7087308f60966096e097d09cc0aaf3181321d32213769377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := pos h (eq489 r) rfl
  let h11 := pos h (eq498 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 2 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_7_us r 2 h9)
    (cut2_8_7_9s r h5)
    (cut2_10_7_8s r h6)
    (cut2_7_z_10s r 7 h8)
    (cut9_2_z_up r 2 7 h11)
    (cut9_8_z_up r 2 9 h12)
    (cut9_10_z_up r 2 8)
    (cut9_7_z_10p r 2)
    (cut8_2_9_up r 7 h10)
    (cut8_9_z_up r 9 2 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_2_z_up r 8 7)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h7)
    (cut7_9_10_up r 2 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed27332 (r : Model) : Yes (asgn r) (seeds 27332) :=
  moveClause r 27332 (sparseMask 0x37503e2041f056305ec092f094b09810aaf0adf0b3331f931fd32013295329b329d32ad32f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_z_us r 4 2 h14)
    (cut2_10_z_9s r 4 h12)
    (cut2_3_z_10s r 4 h11)
    (cut2_4_z_us r 4 3 h15)
    (cut9_2_z_up r 2 4 h17)
    (cut9_10_z_up r 2 9)
    (cut9_3_z_10p r 2)
    (cut9_4_z_up r 2 3 h18)
    (cut10_2_z_up r 9 4)
    (cut10_9_z_up r 9 2)
    (cut10_3_z_up r 9 10)
    (cut10_4_z_up r 9 3)
    (cut3_2_10_us r 4 h10)
    (cut3_9_10_us r 2 h6)
    (cut3_10_z_9s r 10 h9)
    (cut3_4_10_us r 3 h8)
    (cut4_2_z_us r 3 4 h16)
    (cut4_9_z_us r 3 2 h13)
    (cut4_10_z_9s r 3 h5)
    (cut4_3_z_10s r 3 h7)

theorem seed27333 (r : Model) : Yes (asgn r) (seeds 27333) :=
  moveClause r 27333 (sparseMask 0x2f3038f03e2041f065506d0095709810aaf0aed31033295329f32a132ad3387358135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_5_us r 2 h13)
    (cut2_10_5_9s r h7)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h15)
    (cut9_2_z_up r 2 5 h17)
    (cut9_10_z_up r 2 9)
    (cut9_3_z_10p r 2)
    (cut9_5_z_up r 2 3 h18)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)
    (cut10_3_z_up r 9 10)
    (cut10_5_z_up r 9 3)
    (cut3_2_10_5s r h5)
    (cut3_9_10_us r 2 h9)
    (cut3_10_z_9s r 10 h12)
    (cut3_5_10_us r 3 h11)
    (cut5_2_z_us r 3 5 h16)
    (cut5_9_z_us r 3 2 h14)
    (cut5_10_z_9s r 3 h8)
    (cut5_3_z_10s r 3 h10)

theorem seed27334 (r : Model) : Yes (asgn r) (seeds 27334) :=
  moveClause r 27334 (sparseMask 0x30503d103e2041f04d608a108f6096e09810aaf0b0b31bd329532ab32ad384138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_10_8_9s r h7)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h12)
    (cut9_2_z_up r 2 8 h14)
    (cut9_10_z_up r 2 9)
    (cut9_3_z_10p r 2)
    (cut9_8_z_up r 2 3 h16)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut3_2_10_8s r h5)
    (cut3_9_10_us r 2 h8)
    (cut3_10_z_9s r 10 h10)
    (cut3_8_10_us r 3 h9)
    (cut8_2_z_us r 3 8 h13)
    (cut8_9_z_up r 3 2 h17)
    (cut8_10_z_9p r 3)
    (cut8_3_z_10p r 3 h15)

theorem seed27335 (r : Model) : Yes (asgn r) (seeds 27335) :=
  moveClause r 27335 (sparseMask 0x30503d103e2052705d808a108f6096e09810aaf0b6b31bd32f132ff3301384138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 9 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_8_us r 2 h11)
    (cut2_10_8_9s r h7)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h12)
    (cut9_2_z_up r 2 8 h14)
    (cut9_10_z_up r 2 9)
    (cut9_4_z_10p r 2)
    (cut9_8_z_up r 2 4 h16)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut4_2_10_8s r h5)
    (cut4_9_10_us r 2 h8)
    (cut4_10_z_9s r 10 h10)
    (cut4_8_10_us r 4 h9)
    (cut8_2_z_us r 4 8 h13)
    (cut8_9_z_up r 4 2 h17)
    (cut8_10_z_9p r 4)
    (cut8_4_z_10p r 4 h15)

theorem seed27336 (r : Model) : Yes (asgn r) (seeds 27336) :=
  moveClause r 27336 (sparseMask 0x2f903a703e2062106e7079e096109810aaf30e531433387338b338d339b34033683368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6895 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 9 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_6_us r 2 h13)
    (cut2_10_6_9s r h7)
    (cut2_5_6_10s r h6)
    (cut2_6_z_5s r 6 h14)
    (cut9_2_z_up r 2 6 h17)
    (cut9_10_z_up r 2 9)
    (cut9_5_z_10p r 2)
    (cut9_6_z_up r 2 5 h18)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)
    (cut10_5_z_up r 9 10)
    (cut10_6_z_up r 9 5)
    (cut5_2_10_6s r h5)
    (cut5_9_10_us r 2 h9)
    (cut5_10_z_9s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut6_2_z_us r 5 6 h16)
    (cut6_9_z_us r 5 2 h15)
    (cut6_10_z_9s r 5 h8)
    (cut6_5_z_10s r 5 h10)

theorem seed27337 (r : Model) : Yes (asgn r) (seeds 27337) :=
  moveClause r 27337 (sparseMask 0x2ff03bd03e2062107b108560969098109ca0aaf30ef3181338733913393339b377d37873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_10_7_9s r h7)
    (cut2_5_7_10s r h6)
    (cut2_7_z_5s r 7 h13)
    (cut9_2_z_up r 2 7 h16)
    (cut9_10_z_up r 2 9)
    (cut9_5_z_10p r 2)
    (cut9_7_z_up r 2 5 h17)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut5_2_10_7s r h5)
    (cut5_9_10_us r 2 h8)
    (cut5_10_z_9s r 10 h11)
    (cut5_7_10_us r 5 h10)
    (cut7_2_z_us r 5 7 h15)
    (cut7_9_z_us r 5 2 h14)
    (cut7_10_z_9p r 5 h18)
    (cut7_5_z_10s r 5 h9)

theorem seed27338 (r : Model) : Yes (asgn r) (seeds 27338) :=
  moveClause r 27338 (sparseMask 0x2f303e2060906d006ff09810aaf31033123312732193349338b338d340334113581358b3707) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7153 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h16)
    (cut2_10_5_9s r h7)
    (cut2_6_5_10s r h6)
    (cut2_5_z_6s r 5 h15)
    (cut9_2_z_up r 2 5 h17)
    (cut9_10_z_up r 2 9)
    (cut9_6_z_10p r 2)
    (cut9_5_z_up r 2 6 h18)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)
    (cut10_6_z_up r 9 10)
    (cut10_5_z_up r 9 6)
    (cut6_2_10_us r 5 h13)
    (cut6_9_10_us r 2 h8)
    (cut6_10_z_9s r 10 h9)
    (cut6_5_10_us r 6 h10)
    (cut5_2_6_us r 5 h14)
    (cut5_9_6_us r 2 h12)
    (cut5_10_6_9s r h5)
    (cut5_6_z_10s r 6 h11)

theorem seed27339 (r : Model) : Yes (asgn r) (seeds 27339) :=
  moveClause r 27339 (sparseMask 0x2ff03bd03e206ff07b508560969098109ca0aaf312f31813403340734093411377d378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6957 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 9 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_9_7_us r 2 h12)
    (cut2_10_7_9s r h7)
    (cut2_6_7_10s r h6)
    (cut2_7_z_6s r 7 h13)
    (cut9_2_z_up r 2 7 h16)
    (cut9_10_z_up r 2 9)
    (cut9_6_z_10p r 2)
    (cut9_7_z_up r 2 6 h17)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)
    (cut10_6_z_up r 9 10)
    (cut10_7_z_up r 9 6)
    (cut6_2_10_7s r h5)
    (cut6_9_10_us r 2 h8)
    (cut6_10_z_9s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_2_z_us r 6 7 h15)
    (cut7_9_z_us r 6 2 h14)
    (cut7_10_z_9p r 6 h18)
    (cut7_6_z_10s r 6 h9)

theorem seed27340 (r : Model) : Yes (asgn r) (seeds 27340) :=
  moveClause r 27340 (sparseMask 0x3ce03e2041304d604ea0879092f09810aaf0ad13191319531f93225327b32ab3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq630 r) rfl
  fiveTest r.q 2 9 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 3 2 h12)
    (cut2_10_z_9s r 3 h9)
    (cut2_8_z_10s r 3 h8)
    (cut2_3_z_8s r 3 h11)
    (cut9_2_z_up r 2 3 h14)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut9_3_z_up r 2 8 h16)
    (cut10_2_z_up r 9 3)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut10_3_z_up r 9 8)
    (cut8_2_10_up r 3 h13)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)
    (cut8_3_10_up r 8 h15)
    (cut3_2_8_us r 3 h10)
    (cut3_9_8_us r 2 h7)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed27341 (r : Model) : Yes (asgn r) (seeds 27341) :=
  moveClause r 27341 (sparseMask 0x3ce03e2051b05d805ec0879092f09810aaf0b333199319d31f9322532df32ff3881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 2 9 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_z_us r 4 2 h12)
    (cut2_10_z_9s r 4 h9)
    (cut2_8_z_10s r 4 h8)
    (cut2_4_z_8s r 4 h11)
    (cut9_2_z_up r 2 4 h14)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut9_4_z_up r 2 8 h16)
    (cut10_2_z_up r 9 4)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut10_4_z_up r 9 8)
    (cut8_2_10_up r 4 h13)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)
    (cut8_4_10_up r 8 h15)
    (cut4_2_8_us r 4 h10)
    (cut4_9_8_us r 2 h7)
    (cut4_10_8_9s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed27342 (r : Model) : Yes (asgn r) (seeds 27342) :=
  moveClause r 27342 (sparseMask 0x2f303ce03e2061506be06d0087909810aaf310331a131a5336f33973581358f3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTest r.q 2 9 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_5_us r 2 h12)
    (cut2_10_5_9s r h7)
    (cut2_8_5_10s r h6)
    (cut2_5_z_8s r 5 h11)
    (cut9_2_z_up r 2 5 h14)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut9_5_z_up r 2 8 h16)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut10_5_z_up r 9 8)
    (cut8_2_10_up r 5 h13)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)
    (cut8_5_10_up r 8 h15)
    (cut5_2_8_us r 5 h10)
    (cut5_9_8_us r 2 h9)
    (cut5_10_8_9s r h5)
    (cut5_8_z_10s r 8 h8)

theorem seed27343 (r : Model) : Yes (asgn r) (seeds 27343) :=
  moveClause r 27343 (sparseMask 0x2f903ce03e206f3078e079e0879098109c20aaf314331a931ad33f1340d36833693) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7277 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1250 r) rfl
  fiveTest r.q 2 9 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_9_6_us r 2 h11)
    (cut2_10_6_9s r h6)
    (cut2_8_6_10s r h5)
    (cut2_6_z_8s r 6 h10)
    (cut9_2_z_up r 2 6 h13)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut9_6_z_up r 2 8 h15)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut10_6_z_up r 9 8)
    (cut8_2_10_up r 6 h12)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)
    (cut8_6_10_up r 8 h14)
    (cut6_2_8_us r 6 h9)
    (cut6_9_8_us r 2 h8)
    (cut6_10_8_9p r h16)
    (cut6_8_z_10s r 8 h7)

theorem seed27344 (r : Model) : Yes (asgn r) (seeds 27344) :=
  moveClause r 27344 (sparseMask 0x25008b0281038f063d06550985099109bf09e10a1d0ab330ab30b13107310d310f322b322d33133315) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq6838 r) rfl
  let h6 := neg h (eq6837 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 10 0 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h10)
    (cut2_0_5_10s r h5)
    (cut2_1_5_us r 0 h7)
    (cut2_5_z_us r 5 1 h17)
    (cut10_2_z_up r 2 5)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_5_z_up r 2 1)
    (cut0_2_10_5s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_5_10_us r 1 h11)
    (cut1_2_z_5s r 0 h8)
    (cut1_10_z_us r 0 2 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_5_z_us r 0 1 h18)
    (cut5_2_z_us r 1 5 h19)
    (cut5_10_z_us r 1 2 h14)
    (cut5_0_z_10s r 1 h9)
    (cut5_1_z_us r 1 0 h20)

theorem seed27345 (r : Model) : Yes (asgn r) (seeds 27345) :=
  moveClause r 27345 (sparseMask 0x25008f029903a70719072f0985099109c709e10a2b0ab330ab30b13147314d314f323d323f33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 10 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h10)
    (cut2_0_6_10s r h5)
    (cut2_1_6_us r 0 h7)
    (cut2_6_z_us r 6 1 h17)
    (cut10_2_z_up r 2 6)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_6_z_up r 2 1)
    (cut0_2_10_6s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_6_10_us r 1 h11)
    (cut1_2_z_6s r 0 h8)
    (cut1_10_z_us r 0 2 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut6_2_z_us r 1 6 h19)
    (cut6_10_z_us r 1 2 h14)
    (cut6_0_z_10s r 1 h9)
    (cut6_1_z_us r 1 0 h20)

theorem seed27346 (r : Model) : Yes (asgn r) (seeds 27346) :=
  moveClause r 27346 (sparseMask 0x25009302af03bd07df07f30985099109cd09e10a370ab330ab30b13185318b318d32513253341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 10 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h10)
    (cut2_0_7_10s r h5)
    (cut2_1_7_us r 0 h7)
    (cut2_7_z_us r 7 1 h17)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_7_z_up r 2 1)
    (cut0_2_10_7s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_7_10_us r 1 h11)
    (cut1_2_z_7s r 0 h8)
    (cut1_10_z_us r 0 2 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut7_2_z_us r 1 7 h19)
    (cut7_10_z_us r 1 2 h14)
    (cut7_0_z_10s r 1 h9)
    (cut7_1_z_us r 1 0 h20)

theorem seed27347 (r : Model) : Yes (asgn r) (seeds 27347) :=
  moveClause r 27347 (sparseMask 0x25009701a602c303d1088f08a10985099109d009e10a410ab330ab30b131bf31c532673269345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h9)
    (cut2_0_8_10s r h5)
    (cut2_1_8_us r 0 h7)
    (cut2_8_z_us r 8 1 h15)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_8_z_up r 2 1)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_1_10_us r 0 h12)
    (cut0_8_10_us r 1 h10)
    (cut1_2_z_8s r 0 h8)
    (cut1_10_z_us r 0 2 h13)
    (cut1_0_z_10s r 0 h11)
    (cut1_8_z_us r 0 1 h16)
    (cut8_2_z_us r 1 8 h17)
    (cut8_10_z_up r 1 2 h20)
    (cut8_0_z_10p r 1 h19)
    (cut8_1_z_us r 1 0 h18)

theorem seed27348 (r : Model) : Yes (asgn r) (seeds 27348) :=
  moveClause r 27348 (sparseMask 0x25009b02d403e20921092f0985099109e10a490ab330ab30b131f331f9327f3281348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 2 10 0 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h9)
    (cut2_0_9_10s r h5)
    (cut2_1_9_us r 0 h7)
    (cut2_9_z_us r 9 1 h15)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_9_z_up r 2 1)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_1_10_us r 0 h12)
    (cut0_9_10_us r 1 h10)
    (cut1_2_z_9s r 0 h8)
    (cut1_10_z_us r 0 2 h13)
    (cut1_0_z_10s r 0 h11)
    (cut1_9_z_us r 0 1 h16)
    (cut9_2_z_up r 1 9 h18)
    (cut9_10_z_up r 1 2)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h17)

theorem seed27349 (r : Model) : Yes (asgn r) (seeds 27349) :=
  moveClause r 27349 (sparseMask 0x25008b038f04970655066d098509a909bf0ab30ac10aed30af30b530d130d53107310d310f33133315) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6838 r) rfl
  let h6 := neg h (eq6837 r) rfl
  let h7 := neg h (eq6579 r) rfl
  let h8 := neg h (eq6578 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 2 10 0 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h8)
    (cut2_0_5_10s r h5)
    (cut2_3_5_us r 0 h11)
    (cut2_5_z_us r 5 3 h18)
    (cut10_2_z_up r 2 5)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_5_z_up r 2 3)
    (cut0_2_10_5s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_3_10_us r 0 h13)
    (cut0_5_10_us r 3 h9)
    (cut3_2_z_5s r 0 h10)
    (cut3_10_z_us r 0 2 h15)
    (cut3_0_z_10s r 0 h12)
    (cut3_5_z_us r 0 3 h17)
    (cut5_2_z_us r 3 5 h20)
    (cut5_10_z_us r 3 2 h14)
    (cut5_0_z_10s r 3 h7)
    (cut5_3_z_us r 3 0 h19)

theorem seed27350 (r : Model) : Yes (asgn r) (seeds 27350) :=
  moveClause r 27350 (sparseMask 0x25008f03a704af072f0745098509a909c70ab30ac10af930af30b5311331173147314d314f33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6610 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 2 10 0 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h8)
    (cut2_0_6_10s r h5)
    (cut2_3_6_us r 0 h11)
    (cut2_6_z_us r 6 3 h18)
    (cut10_2_z_up r 2 6)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_6_z_up r 2 3)
    (cut0_2_10_6s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_3_10_us r 0 h13)
    (cut0_6_10_us r 3 h9)
    (cut3_2_z_6s r 0 h10)
    (cut3_10_z_us r 0 2 h15)
    (cut3_0_z_10s r 0 h12)
    (cut3_6_z_us r 0 3 h17)
    (cut6_2_z_us r 3 6 h20)
    (cut6_10_z_us r 3 2 h14)
    (cut6_0_z_10s r 3 h7)
    (cut6_3_z_us r 3 0 h19)

theorem seed27351 (r : Model) : Yes (asgn r) (seeds 27351) :=
  moveClause r 27351 (sparseMask 0x25009303bd04c507f30807098509a909cd0ab30ac10b0330af30b5315331573185318b318d341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h8)
    (cut2_0_7_10s r h5)
    (cut2_3_7_us r 0 h11)
    (cut2_7_z_us r 7 3 h18)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_7_z_up r 2 3)
    (cut0_2_10_7s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_3_10_us r 0 h13)
    (cut0_7_10_us r 3 h9)
    (cut3_2_z_7s r 0 h10)
    (cut3_10_z_us r 0 2 h15)
    (cut3_0_z_10s r 0 h12)
    (cut3_7_z_us r 0 3 h17)
    (cut7_2_z_us r 3 7 h20)
    (cut7_10_z_us r 3 2 h14)
    (cut7_0_z_10s r 3 h7)
    (cut7_3_z_us r 3 0 h19)

theorem seed27352 (r : Model) : Yes (asgn r) (seeds 27352) :=
  moveClause r 27352 (sparseMask 0x25009701a603d104d908a108b3098509a909d00ab30ac10b0b30af30b53191319531bf31c5345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h7)
    (cut2_0_8_10s r h5)
    (cut2_3_8_us r 0 h10)
    (cut2_8_z_us r 8 3 h16)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_8_z_up r 2 3)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_3_10_us r 0 h12)
    (cut0_8_10_us r 3 h8)
    (cut3_2_z_8s r 0 h9)
    (cut3_10_z_us r 0 2 h13)
    (cut3_0_z_10s r 0 h11)
    (cut3_8_z_us r 0 3 h15)
    (cut8_2_z_us r 3 8 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_0_z_10p r 3 h19)
    (cut8_3_z_us r 3 0 h17)

theorem seed27353 (r : Model) : Yes (asgn r) (seeds 27353) :=
  moveClause r 27353 (sparseMask 0x25009b03e204ea092f093d098509a90ab30ac10b1130af30b531c931cd31f331f9348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 2 10 0 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h7)
    (cut2_0_9_10s r h5)
    (cut2_3_9_us r 0 h10)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_3_z_up r 2 0)
    (cut10_9_z_up r 2 3)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_3_10_us r 0 h12)
    (cut0_9_10_us r 3 h8)
    (cut3_2_z_9s r 0 h9)
    (cut3_10_z_us r 0 2 h13)
    (cut3_0_z_10s r 0 h11)
    (cut3_9_z_us r 0 3 h15)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h18)

theorem seed27354 (r : Model) : Yes (asgn r) (seeds 27354) :=
  moveClause r 27354 (sparseMask 0x25008b038f059906550685098509b509bf0ab30b230b4d30cb30cd30d930dd3107310d310f33133315) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6838 r) rfl
  let h6 := neg h (eq6837 r) rfl
  let h7 := neg h (eq6579 r) rfl
  let h8 := neg h (eq6578 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 2 10 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h8)
    (cut2_0_5_10s r h5)
    (cut2_4_5_us r 0 h11)
    (cut2_5_z_us r 5 4 h18)
    (cut10_2_z_up r 2 5)
    (cut10_0_z_up r 2 10)
    (cut10_4_z_up r 2 0)
    (cut10_5_z_up r 2 4)
    (cut0_2_10_5s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_4_10_us r 0 h13)
    (cut0_5_10_us r 4 h9)
    (cut4_2_z_5s r 0 h10)
    (cut4_10_z_us r 0 2 h15)
    (cut4_0_z_10s r 0 h12)
    (cut4_5_z_us r 0 4 h17)
    (cut5_2_z_us r 4 5 h20)
    (cut5_10_z_us r 4 2 h14)
    (cut5_0_z_10s r 4 h7)
    (cut5_4_z_us r 4 0 h19)

theorem seed27355 (r : Model) : Yes (asgn r) (seeds 27355) :=
  moveClause r 27355 (sparseMask 0x25009303bd05c707f3081b098509b509cd0ab30b230b6330cb30cd315b315f3185318b318d341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h8)
    (cut2_0_7_10s r h5)
    (cut2_4_7_us r 0 h11)
    (cut2_7_z_us r 7 4 h18)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_4_z_up r 2 0)
    (cut10_7_z_up r 2 4)
    (cut0_2_10_7s r h6)
    (cut0_10_z_us r 10 2 h16)
    (cut0_4_10_us r 0 h13)
    (cut0_7_10_us r 4 h9)
    (cut4_2_z_7s r 0 h10)
    (cut4_10_z_us r 0 2 h15)
    (cut4_0_z_10s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut7_2_z_us r 4 7 h20)
    (cut7_10_z_us r 4 2 h14)
    (cut7_0_z_10s r 4 h7)
    (cut7_4_z_us r 4 0 h19)

theorem seed27356 (r : Model) : Yes (asgn r) (seeds 27356) :=
  moveClause r 27356 (sparseMask 0x25009701a603d105db08a108c5098509b509d00ab30b230b6b30cb30cd3199319d31bf31c5345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h7)
    (cut2_0_8_10s r h5)
    (cut2_4_8_us r 0 h10)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_4_z_up r 2 0)
    (cut10_8_z_up r 2 4)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_8_10_us r 4 h8)
    (cut4_2_z_8s r 0 h9)
    (cut4_10_z_us r 0 2 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_8_z_us r 0 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_0_z_10p r 4 h19)
    (cut8_4_z_us r 4 0 h17)

theorem seed27357 (r : Model) : Yes (asgn r) (seeds 27357) :=
  moveClause r 27357 (sparseMask 0x25009b03e205ec092f094b098509b50ab30b230b7130cb30cd31d131d531f331f9348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 2 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h7)
    (cut2_0_9_10s r h5)
    (cut2_4_9_us r 0 h10)
    (cut2_9_z_us r 9 4 h16)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_4_z_up r 2 0)
    (cut10_9_z_up r 2 4)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_9_10_us r 4 h8)
    (cut4_2_z_9s r 0 h9)
    (cut4_10_z_us r 0 2 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_9_z_us r 0 4 h15)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h18)

theorem seed27358 (r : Model) : Yes (asgn r) (seeds 27358) :=
  moveClause r 27358 (sparseMask 0x25008f03a7069b06e7076f098509bf09c70ab30b8130e53107310f31233127314d314f334b33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6865 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 2 10 0 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h9)
    (cut2_0_6_10s r h5)
    (cut2_5_6_us r 0 h11)
    (cut2_6_z_5s r 6 h14)
    (cut10_2_z_up r 2 6)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_6_z_up r 2 5)
    (cut0_2_10_6s r h6)
    (cut0_10_z_us r 10 2 h17)
    (cut0_5_10_us r 0 h13)
    (cut0_6_10_5s r h7)
    (cut5_2_z_6s r 0 h10)
    (cut5_10_z_us r 0 2 h16)
    (cut5_0_z_10s r 0 h12)
    (cut5_6_z_us r 0 5 h18)
    (cut6_2_z_us r 5 6 h20)
    (cut6_10_z_us r 5 2 h15)
    (cut6_0_z_10s r 5 h8)
    (cut6_5_z_us r 5 0 h19)

theorem seed27359 (r : Model) : Yes (asgn r) (seeds 27359) :=
  moveClause r 27359 (sparseMask 0x25009303bd06af07b1082d098509bf09cd0ab30b8130ef3107310f31633167318b318d335d341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6874 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 0 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h9)
    (cut2_0_7_10s r h5)
    (cut2_5_7_us r 0 h11)
    (cut2_7_z_5s r 7 h14)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_7_z_up r 2 5)
    (cut0_2_10_7s r h6)
    (cut0_10_z_us r 10 2 h17)
    (cut0_5_10_us r 0 h13)
    (cut0_7_10_5s r h7)
    (cut5_2_z_7s r 0 h10)
    (cut5_10_z_us r 0 2 h16)
    (cut5_0_z_10s r 0 h12)
    (cut5_7_z_us r 0 5 h18)
    (cut7_2_z_us r 5 7 h20)
    (cut7_10_z_us r 5 2 h15)
    (cut7_0_z_10s r 5 h8)
    (cut7_5_z_us r 5 0 h19)

end ElevenFiveSAT
