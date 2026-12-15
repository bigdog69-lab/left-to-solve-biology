import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25280 (r : Model) : Yes (asgn r) (seeds 25280) :=
  moveClause r 25280 (sparseMask 0x4701a601c007bb08480856087908ec096809810c8d31713179317d34513459) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6996 r) rfl
  let h7 := neg h (eq6634 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := pos h (eq212 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTest r.q 0 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h7)
    (cut0_10_7_9s r h5)
    (cut0_8_7_10s r h6)
    (cut0_7_z_8s r 7 h9)
    (cut9_0_z_up r 0 7 h11)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_7_z_up r 0 8 h13)
    (cut10_0_z_up r 9 7)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_0_10_up r 7 h10)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h12)
    (cut7_0_8_us r 7 h8)
    (cut7_9_8_up r 0 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)

theorem seed25281 (r : Model) : Yes (asgn r) (seeds 25281) :=
  moveClause r 25281 (sparseMask 0x69011702010267041f052b05470985099109a909b50a4f0adf0b250ccb30af30b531fb31ff329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6699 r) rfl
  let h8 := neg h (eq6697 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6531 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 3 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_3_z_10s r 1 h10)
    (cut0_4_z_us r 1 3 h16)
    (cut0_1_z_us r 1 4 h18)
    (cut10_0_z_up r 0 1)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_1_z_up r 0 4)
    (cut3_0_10_us r 1 h9)
    (cut3_10_z_us r 10 0 h12)
    (cut3_4_10_us r 3 h6)
    (cut3_1_10_us r 4 h7)
    (cut4_0_z_us r 3 1 h19)
    (cut4_10_z_us r 3 0 h11)
    (cut4_3_z_10s r 3 h5)
    (cut4_1_z_us r 3 4 h17)
    (cut1_0_z_us r 4 1 h20)
    (cut1_10_z_us r 4 0 h13)
    (cut1_3_z_10s r 4 h8)
    (cut1_4_z_us r 4 3 h15)

theorem seed25282 (r : Model) : Yes (asgn r) (seeds 25282) :=
  moveClause r 25282 (sparseMask 0xa3011703150375041f052b05630985099d09a909b509d10adf0b330ccb30af30b531fd3201329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6531 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_3_z_10s r 2 h10)
    (cut0_4_z_us r 2 3 h16)
    (cut0_2_z_us r 2 4 h18)
    (cut10_0_z_up r 0 2)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_2_z_up r 0 4)
    (cut3_0_10_us r 2 h9)
    (cut3_10_z_us r 10 0 h12)
    (cut3_4_10_us r 3 h6)
    (cut3_2_10_us r 4 h7)
    (cut4_0_z_us r 3 2 h19)
    (cut4_10_z_us r 3 0 h11)
    (cut4_3_z_10s r 3 h5)
    (cut4_2_z_us r 3 4 h17)
    (cut2_0_z_us r 4 2 h20)
    (cut2_10_z_us r 4 0 h13)
    (cut2_3_z_10s r 4 h8)
    (cut2_4_z_us r 4 3 h15)

theorem seed25283 (r : Model) : Yes (asgn r) (seeds 25283) :=
  moveClause r 25283 (sparseMask 0x47018f041f05c707cb081b09a909b509cd0adf0b630ccb30bf30c13187329b329d32a732a934273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_7_us r 0 h11)
    (cut0_3_7_10s r h6)
    (cut0_4_7_us r 3 h13)
    (cut0_7_z_us r 7 4 h18)
    (cut10_0_z_up r 0 7)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_7_z_up r 0 4)
    (cut3_0_10_7s r h5)
    (cut3_10_z_us r 10 0 h16)
    (cut3_4_10_us r 3 h10)
    (cut3_7_10_us r 4 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_10_z_us r 3 0 h15)
    (cut4_3_z_10s r 3 h9)
    (cut4_7_z_us r 3 4 h17)
    (cut7_0_z_us r 4 7 h20)
    (cut7_10_z_us r 4 0 h14)
    (cut7_3_z_10s r 4 h7)
    (cut7_4_z_us r 4 3 h19)

theorem seed25284 (r : Model) : Yes (asgn r) (seeds 25284) :=
  moveClause r 25284 (sparseMask 0x5101ab041f04d605db087d08c509a909b509d00adf0b6b0ccb30c330c531c1329b329d32ab34673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h10)
    (cut0_3_8_10s r h6)
    (cut0_4_8_us r 3 h12)
    (cut0_8_z_us r 8 4 h16)
    (cut10_0_z_up r 0 8)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_8_z_up r 0 4)
    (cut3_0_10_8s r h5)
    (cut3_10_z_us r 10 0 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_8_10_us r 4 h7)
    (cut4_0_z_8s r 3 h11)
    (cut4_10_z_us r 3 0 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_0_z_us r 4 8 h18)
    (cut8_10_z_up r 4 0 h20)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h17)

theorem seed25285 (r : Model) : Yes (asgn r) (seeds 25285) :=
  moveClause r 25285 (sparseMask 0x5b01c0041f05ec0913094b09a909b50adf0b710ccb30c730c931f5329b329d32ad348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 10 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_3_9_10s r h6)
    (cut0_4_9_us r 3 h12)
    (cut0_9_z_us r 9 4 h16)
    (cut10_0_z_up r 0 9)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_9_z_up r 0 4)
    (cut3_0_10_9s r h5)
    (cut3_10_z_us r 10 0 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_9_10_us r 4 h7)
    (cut4_0_z_9s r 3 h11)
    (cut4_10_z_us r 3 0 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_0_z_up r 4 9 h17)
    (cut9_10_z_up r 4 0)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h18)

theorem seed25286 (r : Model) : Yes (asgn r) (seeds 25286) :=
  moveClause r 25286 (sparseMask 0x14501df0281041f0625063d098509a909bf0a4f0aed0ccb306f307530af30b5310b329f32a135333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6577 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 10 3 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h16)
    (cut0_3_z_10s r 1 h11)
    (cut0_5_z_us r 1 3 h18)
    (cut0_1_z_5s r 1 h13)
    (cut10_0_z_up r 0 1)
    (cut10_3_z_up r 0 10)
    (cut10_5_z_up r 0 3)
    (cut10_1_z_up r 0 5)
    (cut3_0_10_us r 1 h10)
    (cut3_10_z_us r 10 0 h15)
    (cut3_5_10_us r 3 h8)
    (cut3_1_10_5s r h5)
    (cut5_0_z_us r 3 1 h20)
    (cut5_10_z_us r 3 0 h14)
    (cut5_3_z_10s r 3 h7)
    (cut5_1_z_us r 3 5 h19)
    (cut1_0_5_us r 1 h12)
    (cut1_10_5_us r 0 h9)
    (cut1_3_5_10s r h6)
    (cut1_5_z_us r 5 3 h17)

theorem seed25287 (r : Model) : Yes (asgn r) (seeds 25287) :=
  moveClause r 25287 (sparseMask 0x14502f3038f041f06250655098509a909bf09d10aed0ccb3071307730af30b5310d329f32a135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 10 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_3_z_10s r 2 h11)
    (cut0_5_z_us r 2 3 h18)
    (cut0_2_z_5s r 2 h13)
    (cut10_0_z_up r 0 2)
    (cut10_3_z_up r 0 10)
    (cut10_5_z_up r 0 3)
    (cut10_2_z_up r 0 5)
    (cut3_0_10_us r 2 h10)
    (cut3_10_z_us r 10 0 h15)
    (cut3_5_10_us r 3 h8)
    (cut3_2_10_5s r h5)
    (cut5_0_z_us r 3 2 h20)
    (cut5_10_z_us r 3 0 h14)
    (cut5_3_z_10s r 3 h7)
    (cut5_2_z_us r 3 5 h19)
    (cut2_0_5_us r 2 h12)
    (cut2_10_5_us r 0 h9)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h17)

theorem seed25288 (r : Model) : Yes (asgn r) (seeds 25288) :=
  moveClause r 25288 (sparseMask 0x5b01c0041f06d008fd095709a909bf0aed0ccb30fd30ff310531f5329f32a1348f349135cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq7028 r) rfl
  let h7 := neg h (eq7027 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 10 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_3_9_10s r h7)
    (cut0_5_9_us r 3 h13)
    (cut0_9_z_5s r 9 h12)
    (cut10_0_z_up r 0 9)
    (cut10_3_z_up r 0 10)
    (cut10_5_z_up r 0 3)
    (cut10_9_z_up r 0 5)
    (cut3_0_10_9s r h6)
    (cut3_10_z_us r 10 0 h15)
    (cut3_5_10_us r 3 h9)
    (cut3_9_10_5s r h5)
    (cut5_0_z_9s r 3 h11)
    (cut5_10_z_us r 3 0 h14)
    (cut5_3_z_10s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_0_z_up r 5 9 h17)
    (cut9_10_z_up r 5 0)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h18)

theorem seed25289 (r : Model) : Yes (asgn r) (seeds 25289) :=
  moveClause r 25289 (sparseMask 0x16d02f903a7041f0703072f098509a909c709d10af90ccb307d308330af30b5314d32a332a536853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 10 3 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_3_z_10s r 2 h11)
    (cut0_6_z_us r 2 3 h18)
    (cut0_2_z_6s r 2 h13)
    (cut10_0_z_up r 0 2)
    (cut10_3_z_up r 0 10)
    (cut10_6_z_up r 0 3)
    (cut10_2_z_up r 0 6)
    (cut3_0_10_us r 2 h10)
    (cut3_10_z_us r 10 0 h15)
    (cut3_6_10_us r 3 h8)
    (cut3_2_10_6s r h5)
    (cut6_0_z_us r 3 2 h20)
    (cut6_10_z_us r 3 0 h14)
    (cut6_3_z_10s r 3 h7)
    (cut6_2_z_us r 3 6 h19)
    (cut2_0_6_us r 2 h12)
    (cut2_10_6_us r 0 h9)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h17)

theorem seed25290 (r : Model) : Yes (asgn r) (seeds 25290) :=
  moveClause r 25290 (sparseMask 0x5b01c0041f079e0901096109a909c70af90ccb313d313f314531f532a332a5348f349136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7028 r) rfl
  let h7 := neg h (eq7027 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 10 3 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_3_9_10s r h7)
    (cut0_6_9_us r 3 h13)
    (cut0_9_z_6s r 9 h12)
    (cut10_0_z_up r 0 9)
    (cut10_3_z_up r 0 10)
    (cut10_6_z_up r 0 3)
    (cut10_9_z_up r 0 6)
    (cut3_0_10_9s r h6)
    (cut3_10_z_us r 10 0 h15)
    (cut3_6_10_us r 3 h9)
    (cut3_9_10_6s r h5)
    (cut6_0_z_9s r 3 h11)
    (cut6_10_z_us r 3 0 h14)
    (cut6_3_z_10s r 3 h8)
    (cut6_9_z_us r 3 6 h16)
    (cut9_0_z_up r 6 9 h17)
    (cut9_10_z_up r 6 0)
    (cut9_3_z_10p r 6)
    (cut9_6_z_up r 6 3 h18)

theorem seed25291 (r : Model) : Yes (asgn r) (seeds 25291) :=
  moveClause r 25291 (sparseMask 0x3d018f041f06ed0781083d09a909cd0b030ccb3129312b3131314932a732a933b933bb33e737bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h12)
    (cut0_3_6_10s r h9)
    (cut0_7_6_us r 3 h14)
    (cut0_6_z_7s r 6 h15)
    (cut10_0_z_up r 0 6)
    (cut10_3_z_up r 0 10)
    (cut10_7_z_up r 0 3)
    (cut10_6_z_up r 0 7)
    (cut3_0_10_6s r h8)
    (cut3_10_z_us r 10 0 h17)
    (cut3_7_10_us r 3 h11)
    (cut3_6_10_7s r h6)
    (cut7_0_z_us r 3 6 h20)
    (cut7_10_z_us r 3 0 h16)
    (cut7_3_z_10s r 3 h10)
    (cut7_6_z_us r 3 7 h19)
    (cut6_0_7_us r 6 h13)
    (cut6_10_7_us r 0 h7)
    (cut6_3_7_10s r h5)
    (cut6_7_z_us r 7 3 h18)

theorem seed25292 (r : Model) : Yes (asgn r) (seeds 25292) :=
  moveClause r 25292 (sparseMask 0x1ab041f04d6051b05db087d08c5098509a909d009fd0b0b0ccb30af30b530c330c532ab32e138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_3_z_10s r 4 h12)
    (cut0_8_z_us r 4 3 h16)
    (cut0_4_z_8s r 4 h10)
    (cut10_0_z_up r 0 4)
    (cut10_3_z_up r 0 10)
    (cut10_8_z_up r 0 3)
    (cut10_4_z_up r 0 8)
    (cut3_0_10_us r 4 h11)
    (cut3_10_z_us r 10 0 h13)
    (cut3_8_10_us r 3 h8)
    (cut3_4_10_8s r h6)
    (cut8_0_z_us r 3 4 h18)
    (cut8_10_z_up r 3 0 h20)
    (cut8_3_z_10p r 3 h19)
    (cut8_4_z_us r 3 8 h17)
    (cut4_0_8_us r 4 h9)
    (cut4_10_8_us r 0 h7)
    (cut4_3_8_10s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed25293 (r : Model) : Yes (asgn r) (seeds 25293) :=
  moveClause r 25293 (sparseMask 0x1c0041f052105ec0913094b098509a909fd0b110ccb30af30b530c730c932ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 10 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_3_z_10s r 4 h12)
    (cut0_9_z_us r 4 3 h16)
    (cut0_4_z_9s r 4 h10)
    (cut10_0_z_up r 0 4)
    (cut10_3_z_up r 0 10)
    (cut10_9_z_up r 0 3)
    (cut10_4_z_up r 0 9)
    (cut3_0_10_us r 4 h11)
    (cut3_10_z_us r 10 0 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_4_10_9s r h6)
    (cut9_0_z_up r 3 4 h17)
    (cut9_10_z_up r 3 0)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h18)
    (cut4_0_9_us r 4 h9)
    (cut4_10_9_us r 0 h7)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed25294 (r : Model) : Yes (asgn r) (seeds 25294) :=
  moveClause r 25294 (sparseMask 0x6900a30201022303150331052709850991099d09b50a4f0a5f0b330ccb30cb30cd3203320532073209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6704 r) rfl
  let h6 := neg h (eq6703 r) rfl
  let h7 := neg h (eq6702 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq275 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq83 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 4 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_2_z_us r 1 4 h16)
    (cut0_1_z_us r 1 2 h18)
    (cut10_0_z_up r 0 1)
    (cut10_4_z_up r 0 10)
    (cut10_2_z_up r 0 4)
    (cut10_1_z_up r 0 2)
    (cut4_0_10_us r 1 h9)
    (cut4_10_z_us r 10 0 h11)
    (cut4_2_10_us r 4 h5)
    (cut4_1_10_us r 2 h6)
    (cut2_0_z_us r 4 1 h19)
    (cut2_10_z_us r 4 0 h12)
    (cut2_4_z_10s r 4 h7)
    (cut2_1_z_us r 4 2 h17)
    (cut1_0_z_us r 2 1 h20)
    (cut1_10_z_us r 2 0 h13)
    (cut1_4_z_10s r 2 h8)
    (cut1_2_z_us r 2 4 h15)

theorem seed25295 (r : Model) : Yes (asgn r) (seeds 25295) :=
  moveClause r 25295 (sparseMask 0x5b01c003e205270913092f099d09b50aaf0b330ccb30a130a731f532053209330134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 10 4 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_4_9_10s r h6)
    (cut0_2_9_us r 4 h12)
    (cut0_9_z_us r 9 2 h16)
    (cut10_0_z_up r 0 9)
    (cut10_4_z_up r 0 10)
    (cut10_2_z_up r 0 4)
    (cut10_9_z_up r 0 2)
    (cut4_0_10_9s r h5)
    (cut4_10_z_us r 10 0 h13)
    (cut4_2_10_us r 4 h8)
    (cut4_9_10_us r 2 h7)
    (cut2_0_z_9s r 4 h11)
    (cut2_10_z_us r 4 0 h14)
    (cut2_4_z_10s r 4 h9)
    (cut2_9_z_us r 4 2 h15)
    (cut9_0_z_up r 2 9 h17)
    (cut9_10_z_up r 2 0)
    (cut9_4_z_10p r 2)
    (cut9_2_z_up r 2 4 h18)

theorem seed25296 (r : Model) : Yes (asgn r) (seeds 25296) :=
  moveClause r 25296 (sparseMask 0x6900dd020102450423043f05270985099109a909b50a4f0ac30b410ccb30cb30cd32033207329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq292 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_3_z_us r 1 4 h16)
    (cut0_1_z_us r 1 3 h18)
    (cut10_0_z_up r 0 1)
    (cut10_4_z_up r 0 10)
    (cut10_3_z_up r 0 4)
    (cut10_1_z_up r 0 3)
    (cut4_0_10_us r 1 h9)
    (cut4_10_z_us r 10 0 h11)
    (cut4_3_10_us r 4 h5)
    (cut4_1_10_us r 3 h7)
    (cut3_0_z_us r 4 1 h19)
    (cut3_10_z_us r 4 0 h12)
    (cut3_4_z_10s r 4 h6)
    (cut3_1_z_us r 4 3 h17)
    (cut1_0_z_us r 3 1 h20)
    (cut1_10_z_us r 3 0 h13)
    (cut1_4_z_10s r 3 h8)
    (cut1_3_z_us r 3 4 h15)

theorem seed25297 (r : Model) : Yes (asgn r) (seeds 25297) :=
  moveClause r 25297 (sparseMask 0xa300dd031503530423045b05270985099d09a909b509d10ad10b410ccb30cb30cd32053209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1386 r) rfl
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
  fiveTest r.q 0 10 4 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_4_z_10s r 2 h10)
    (cut0_3_z_us r 2 4 h16)
    (cut0_2_z_us r 2 3 h18)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_3_z_up r 0 4)
    (cut10_2_z_up r 0 3)
    (cut4_0_10_us r 2 h9)
    (cut4_10_z_us r 10 0 h11)
    (cut4_3_10_us r 4 h5)
    (cut4_2_10_us r 3 h7)
    (cut3_0_z_us r 4 2 h19)
    (cut3_10_z_us r 4 0 h12)
    (cut3_4_z_10s r 4 h6)
    (cut3_2_z_us r 4 3 h17)
    (cut2_0_z_us r 3 2 h20)
    (cut2_10_z_us r 3 0 h13)
    (cut2_4_z_10s r 3 h8)
    (cut2_3_z_us r 3 4 h15)

theorem seed25298 (r : Model) : Yes (asgn r) (seeds 25298) :=
  moveClause r 25298 (sparseMask 0x5101ab04d9052705d8087d08b309a909b509d00b0b0b410ccb3097309d31c1329b329d32ff346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h10)
    (cut0_4_8_10s r h6)
    (cut0_3_8_us r 4 h12)
    (cut0_8_z_us r 8 3 h16)
    (cut10_0_z_up r 0 8)
    (cut10_4_z_up r 0 10)
    (cut10_3_z_up r 0 4)
    (cut10_8_z_up r 0 3)
    (cut4_0_10_8s r h5)
    (cut4_10_z_us r 10 0 h13)
    (cut4_3_10_us r 4 h8)
    (cut4_8_10_us r 3 h7)
    (cut3_0_z_8s r 4 h11)
    (cut3_10_z_us r 4 0 h14)
    (cut3_4_z_10s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_0_z_us r 3 8 h18)
    (cut8_10_z_up r 3 0 h20)
    (cut8_4_z_10p r 3 h19)
    (cut8_3_z_us r 3 4 h17)

theorem seed25299 (r : Model) : Yes (asgn r) (seeds 25299) :=
  moveClause r 25299 (sparseMask 0x5b01c004ea05270913093d09a909b50b110b410ccb30a330a931f5329b329d330134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 10 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_4_9_10s r h6)
    (cut0_3_9_us r 4 h12)
    (cut0_9_z_us r 9 3 h16)
    (cut10_0_z_up r 0 9)
    (cut10_4_z_up r 0 10)
    (cut10_3_z_up r 0 4)
    (cut10_9_z_up r 0 3)
    (cut4_0_10_9s r h5)
    (cut4_10_z_us r 10 0 h13)
    (cut4_3_10_us r 4 h8)
    (cut4_9_10_us r 3 h7)
    (cut3_0_z_9s r 4 h11)
    (cut3_10_z_us r 4 0 h14)
    (cut3_4_z_10s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_0_z_up r 3 9 h17)
    (cut9_10_z_up r 3 0)
    (cut9_4_z_10p r 3)
    (cut9_3_z_up r 3 4 h18)

theorem seed25300 (r : Model) : Yes (asgn r) (seeds 25300) :=
  moveClause r 25300 (sparseMask 0x14502f3038f052706250655098509b509bf09d10b4d0ccb3071307730cb30cd310d32f332f535873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6822 r) rfl
  let h8 := neg h (eq6821 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 10 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_4_z_10s r 2 h11)
    (cut0_5_z_us r 2 4 h18)
    (cut0_2_z_5s r 2 h13)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_5_z_up r 0 4)
    (cut10_2_z_up r 0 5)
    (cut4_0_10_us r 2 h10)
    (cut4_10_z_us r 10 0 h15)
    (cut4_5_10_us r 4 h8)
    (cut4_2_10_5s r h5)
    (cut5_0_z_us r 4 2 h20)
    (cut5_10_z_us r 4 0 h14)
    (cut5_4_z_10s r 4 h7)
    (cut5_2_z_us r 4 5 h19)
    (cut2_0_5_us r 2 h12)
    (cut2_10_5_us r 0 h9)
    (cut2_4_5_10s r h6)
    (cut2_5_z_us r 5 4 h17)

theorem seed25301 (r : Model) : Yes (asgn r) (seeds 25301) :=
  moveClause r 25301 (sparseMask 0x16d02f903a705270703072f098509b509c709d10b590ccb307d308330cb30cd314d32f732f93689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 10 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_4_z_10s r 2 h11)
    (cut0_6_z_us r 2 4 h18)
    (cut0_2_z_6s r 2 h13)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_6_z_up r 0 4)
    (cut10_2_z_up r 0 6)
    (cut4_0_10_us r 2 h10)
    (cut4_10_z_us r 10 0 h15)
    (cut4_6_10_us r 4 h8)
    (cut4_2_10_6s r h5)
    (cut6_0_z_us r 4 2 h20)
    (cut6_10_z_us r 4 0 h14)
    (cut6_4_z_10s r 4 h7)
    (cut6_2_z_us r 4 6 h19)
    (cut2_0_6_us r 2 h12)
    (cut2_10_6_us r 0 h9)
    (cut2_4_6_10s r h6)
    (cut2_6_z_us r 6 4 h17)

theorem seed25302 (r : Model) : Yes (asgn r) (seeds 25302) :=
  moveClause r 25302 (sparseMask 0x18f01eb02af052707cb07df098509b509cd0a4f0b630ccb3087308d30cb30cd318932fb32fd37473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 4 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h16)
    (cut0_4_z_10s r 1 h11)
    (cut0_7_z_us r 1 4 h18)
    (cut0_1_z_7s r 1 h13)
    (cut10_0_z_up r 0 1)
    (cut10_4_z_up r 0 10)
    (cut10_7_z_up r 0 4)
    (cut10_1_z_up r 0 7)
    (cut4_0_10_us r 1 h10)
    (cut4_10_z_us r 10 0 h15)
    (cut4_7_10_us r 4 h8)
    (cut4_1_10_7s r h5)
    (cut7_0_z_us r 4 1 h20)
    (cut7_10_z_us r 4 0 h14)
    (cut7_4_z_10s r 4 h7)
    (cut7_1_z_us r 4 7 h19)
    (cut1_0_7_us r 1 h12)
    (cut1_10_7_us r 0 h9)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h17)

theorem seed25303 (r : Model) : Yes (asgn r) (seeds 25303) :=
  moveClause r 25303 (sparseMask 0x18f02ff03bd052707cb07f3098509b509cd09d10b630ccb3089308f30cb30cd318b32fb32fd37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_4_z_10s r 2 h11)
    (cut0_7_z_us r 2 4 h18)
    (cut0_2_z_7s r 2 h13)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_7_z_up r 0 4)
    (cut10_2_z_up r 0 7)
    (cut4_0_10_us r 2 h10)
    (cut4_10_z_us r 10 0 h15)
    (cut4_7_10_us r 4 h8)
    (cut4_2_10_7s r h5)
    (cut7_0_z_us r 4 2 h20)
    (cut7_10_z_us r 4 0 h14)
    (cut7_4_z_10s r 4 h7)
    (cut7_2_z_us r 4 7 h19)
    (cut2_0_7_us r 2 h12)
    (cut2_10_7_us r 0 h9)
    (cut2_4_7_10s r h6)
    (cut2_7_z_us r 7 4 h17)

theorem seed25304 (r : Model) : Yes (asgn r) (seeds 25304) :=
  moveClause r 25304 (sparseMask 0x5101ab052705d8084b086d08ef09b509cd09d00b630ccb31713173317931c132fb32fd346f347137e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h10)
    (cut0_4_8_10s r h7)
    (cut0_7_8_us r 4 h13)
    (cut0_8_z_7s r 8 h12)
    (cut10_0_z_up r 0 8)
    (cut10_4_z_up r 0 10)
    (cut10_7_z_up r 0 4)
    (cut10_8_z_up r 0 7)
    (cut4_0_10_8s r h6)
    (cut4_10_z_us r 10 0 h15)
    (cut4_7_10_us r 4 h9)
    (cut4_8_10_7s r h5)
    (cut7_0_z_8s r 4 h11)
    (cut7_10_z_us r 4 0 h14)
    (cut7_4_z_10s r 4 h8)
    (cut7_8_z_us r 4 7 h16)
    (cut8_0_z_us r 7 8 h18)
    (cut8_10_z_up r 7 0 h20)
    (cut8_4_z_10p r 7 h19)
    (cut8_7_z_us r 7 4 h17)

theorem seed25305 (r : Model) : Yes (asgn r) (seeds 25305) :=
  moveClause r 25305 (sparseMask 0x5b01c0052708560905096909b509cd0b630ccb317b317d318331f532fb32fd3493349537e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7030 r) rfl
  let h7 := neg h (eq7029 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 10 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h10)
    (cut0_4_9_10s r h7)
    (cut0_7_9_us r 4 h13)
    (cut0_9_z_7s r 9 h12)
    (cut10_0_z_up r 0 9)
    (cut10_4_z_up r 0 10)
    (cut10_7_z_up r 0 4)
    (cut10_9_z_up r 0 7)
    (cut4_0_10_9s r h6)
    (cut4_10_z_us r 10 0 h15)
    (cut4_7_10_us r 4 h9)
    (cut4_9_10_7s r h5)
    (cut7_0_z_9s r 4 h11)
    (cut7_10_z_us r 4 0 h14)
    (cut7_4_z_10s r 4 h8)
    (cut7_9_z_us r 4 7 h16)
    (cut9_0_z_up r 7 9 h17)
    (cut9_10_z_up r 7 0)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h18)

theorem seed25306 (r : Model) : Yes (asgn r) (seeds 25306) :=
  moveClause r 25306 (sparseMask 0x1ab01f102c3052705d8087d088f098509b509d00a4f0b6b0ccb3093309930cb30cd31c332ff381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h12)
    (cut10_0_z_up r 0 1)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_1_z_up r 0 8)
    (cut4_0_10_us r 1 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_1_10_8s r h5)
    (cut8_0_z_us r 4 1 h18)
    (cut8_10_z_up r 4 0 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_1_z_us r 4 8 h17)
    (cut1_0_8_us r 1 h11)
    (cut1_10_8_us r 0 h8)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h15)

theorem seed25307 (r : Model) : Yes (asgn r) (seeds 25307) :=
  moveClause r 25307 (sparseMask 0x1ab030503d1052705d8087d08a1098509b509d009d10b6b0ccb3095309b30cb30cd31c532ff38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_4_z_10s r 2 h10)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h12)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_2_z_up r 0 8)
    (cut4_0_10_us r 2 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_2_10_8s r h5)
    (cut8_0_z_us r 4 2 h18)
    (cut8_10_z_up r 4 0 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_2_z_us r 4 8 h17)
    (cut2_0_8_us r 2 h11)
    (cut2_10_8_us r 0 h8)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed25308 (r : Model) : Yes (asgn r) (seeds 25308) :=
  moveClause r 25308 (sparseMask 0x1ab041304d9052705d8087d08b3098509b509d009e90b6b0ccb3097309d30cb30cd327d32ff38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h14)
    (cut0_4_z_10s r 3 h10)
    (cut0_8_z_us r 3 4 h16)
    (cut0_3_z_8s r 3 h12)
    (cut10_0_z_up r 0 3)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_3_z_up r 0 8)
    (cut4_0_10_us r 3 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_3_10_8s r h5)
    (cut8_0_z_us r 4 3 h18)
    (cut8_10_z_up r 4 0 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_3_z_us r 4 8 h17)
    (cut3_0_8_us r 3 h11)
    (cut3_10_8_us r 0 h8)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed25309 (r : Model) : Yes (asgn r) (seeds 25309) :=
  moveClause r 25309 (sparseMask 0x3d01ab052705d806f3079108e309b509d00b6b0ccb31333135313b314932ff33c933cb33f538873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6929 r) rfl
  let h9 := neg h (eq6928 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h11)
    (cut0_4_6_10s r h9)
    (cut0_8_6_us r 4 h13)
    (cut0_6_z_8s r 6 h14)
    (cut10_0_z_up r 0 6)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_6_z_up r 0 8)
    (cut4_0_10_6s r h8)
    (cut4_10_z_us r 10 0 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_6_10_8s r h6)
    (cut8_0_z_us r 4 6 h18)
    (cut8_10_z_up r 4 0 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut6_0_8_us r 6 h12)
    (cut6_10_8_us r 0 h7)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed25310 (r : Model) : Yes (asgn r) (seeds 25310) :=
  moveClause r 25310 (sparseMask 0x5b01aa01c0052705d808f60909096e09b509d00b6b0ccb31b731b931f532ff34933495388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7030 r) rfl
  let h7 := neg h (eq7029 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h9)
    (cut0_4_9_10s r h7)
    (cut0_8_9_us r 4 h11)
    (cut0_9_z_8s r 9 h10)
    (cut10_0_z_up r 0 9)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_9_z_up r 0 8)
    (cut4_0_10_9s r h6)
    (cut4_10_z_us r 10 0 h12)
    (cut4_8_10_us r 4 h8)
    (cut4_9_10_8s r h5)
    (cut8_0_z_9p r 4 h13)
    (cut8_10_z_up r 4 0 h18)
    (cut8_4_z_10p r 4 h15)
    (cut8_9_z_up r 4 8 h17)
    (cut9_0_z_up r 8 9 h14)
    (cut9_10_z_up r 8 0)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h16)

theorem seed25311 (r : Model) : Yes (asgn r) (seeds 25311) :=
  moveClause r 25311 (sparseMask 0x1c001f702d4052709130921098509b50a4f0b710ccb309f30a530cb30cd31f7330138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTest r.q 0 10 4 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_9_z_us r 1 4 h16)
    (cut0_1_z_9s r 1 h12)
    (cut10_0_z_up r 0 1)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_1_z_up r 0 9)
    (cut4_0_10_us r 1 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_1_10_9s r h5)
    (cut9_0_z_up r 4 1 h17)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_1_z_up r 4 9 h18)
    (cut1_0_9_us r 1 h11)
    (cut1_10_9_us r 0 h8)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h15)

theorem seed25312 (r : Model) : Yes (asgn r) (seeds 25312) :=
  moveClause r 25312 (sparseMask 0x1c0030b03e205270913092f098509b509d10b710ccb30a130a730cb30cd31f9330138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 10 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_4_z_10s r 2 h10)
    (cut0_9_z_us r 2 4 h16)
    (cut0_2_z_9s r 2 h12)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_2_z_up r 0 9)
    (cut4_0_10_us r 2 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_2_10_9s r h5)
    (cut9_0_z_up r 4 2 h17)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_2_z_up r 4 9 h18)
    (cut2_0_9_us r 2 h11)
    (cut2_10_9_us r 0 h8)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h15)

theorem seed25313 (r : Model) : Yes (asgn r) (seeds 25313) :=
  moveClause r 25313 (sparseMask 0x1c0041904ea05270913093d098509b509e90b710ccb30a330a930cb30cd3295330138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 10 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h14)
    (cut0_4_z_10s r 3 h10)
    (cut0_9_z_us r 3 4 h16)
    (cut0_3_z_9s r 3 h12)
    (cut10_0_z_up r 0 3)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_3_z_up r 0 9)
    (cut4_0_10_us r 3 h9)
    (cut4_10_z_us r 10 0 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_3_10_9s r h5)
    (cut9_0_z_up r 4 3 h17)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_3_z_up r 4 9 h18)
    (cut3_0_9_us r 3 h11)
    (cut3_10_9_us r 0 h8)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed25314 (r : Model) : Yes (asgn r) (seeds 25314) :=
  moveClause r 25314 (sparseMask 0x3301c00527061b06d0095709b50b710ccb30fd30ff310531093301333b333d338738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 10 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_5_us r 0 h11)
    (cut0_4_5_10s r h9)
    (cut0_9_5_us r 4 h13)
    (cut0_5_z_9s r 5 h14)
    (cut10_0_z_up r 0 5)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_5_z_up r 0 9)
    (cut4_0_10_5s r h8)
    (cut4_10_z_us r 10 0 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_5_10_9s r h6)
    (cut9_0_z_up r 4 5 h17)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h18)
    (cut5_0_9_us r 5 h12)
    (cut5_10_9_us r 0 h7)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed25315 (r : Model) : Yes (asgn r) (seeds 25315) :=
  moveClause r 25315 (sparseMask 0x3d01c0052706f9079e096109b50b710ccb313d313f31453149330133c933cb340338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6929 r) rfl
  let h9 := neg h (eq6928 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 10 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h11)
    (cut0_4_6_10s r h9)
    (cut0_9_6_us r 4 h13)
    (cut0_6_z_9s r 6 h14)
    (cut10_0_z_up r 0 6)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_6_z_up r 0 9)
    (cut4_0_10_6s r h8)
    (cut4_10_z_us r 10 0 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_6_10_9s r h6)
    (cut9_0_z_up r 4 6 h17)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h18)
    (cut6_0_9_us r 6 h12)
    (cut6_10_9_us r 0 h7)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed25316 (r : Model) : Yes (asgn r) (seeds 25316) :=
  moveClause r 25316 (sparseMask 0x4701c0052705c207c10856096909b509ca0b710ccb317b317d3183318733013433343538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 10 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_7_us r 0 h9)
    (cut0_4_7_10s r h7)
    (cut0_9_7_us r 4 h11)
    (cut0_7_z_9s r 7 h12)
    (cut10_0_z_up r 0 7)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_7_z_up r 0 9)
    (cut4_0_10_7s r h6)
    (cut4_10_z_us r 10 0 h13)
    (cut4_9_10_us r 4 h8)
    (cut4_7_10_9s r h5)
    (cut9_0_z_up r 4 7 h15)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut7_0_9_us r 7 h10)
    (cut7_10_9_up r 0 h18)
    (cut7_4_9_10p r h16)
    (cut7_9_z_us r 9 4 h14)

theorem seed25317 (r : Model) : Yes (asgn r) (seeds 25317) :=
  moveClause r 25317 (sparseMask 0x5101aa01c00527087308f6096e09b50b710ccb31b731b931c13301346f347138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 10 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_8_us r 0 h9)
    (cut0_4_8_10s r h7)
    (cut0_9_8_us r 4 h10)
    (cut0_8_z_9s r 8 h11)
    (cut10_0_z_up r 0 8)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_8_z_up r 0 9)
    (cut4_0_10_8s r h6)
    (cut4_10_z_us r 10 0 h12)
    (cut4_9_10_us r 4 h8)
    (cut4_8_10_9s r h5)
    (cut9_0_z_up r 4 8 h14)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut8_0_9_up r 8 h13)
    (cut8_10_9_up r 0)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)

theorem seed25318 (r : Model) : Yes (asgn r) (seeds 25318) :=
  moveClause r 25318 (sparseMask 0xa301df031506210985099d09bf09d109e30ccb306f30753107310b310f320b320d320f3211322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 5 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_5_z_10s r 2 h13)
    (cut0_1_z_5s r 2 h15)
    (cut0_2_z_us r 2 1 h19)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_1_z_up r 0 5)
    (cut10_2_z_up r 0 1)
    (cut5_0_10_us r 2 h11)
    (cut5_10_z_us r 10 0 h16)
    (cut5_1_10_us r 5 h8)
    (cut5_2_10_us r 1 h7)
    (cut1_0_5_us r 2 h14)
    (cut1_10_5_us r 0 h12)
    (cut1_5_z_10s r 5 h10)
    (cut1_2_5_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_10_z_us r 1 0 h17)
    (cut2_5_z_10s r 1 h9)
    (cut2_1_z_5s r 1 h5)

theorem seed25319 (r : Model) : Yes (asgn r) (seeds 25319) :=
  moveClause r 25319 (sparseMask 0x690201040106210985099109bf0a4f0ac30ccb3073307930cf30d33107310f320b320f323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 5 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_5_z_10s r 1 h11)
    (cut0_3_z_5s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut10_0_z_up r 0 1)
    (cut10_5_z_up r 0 10)
    (cut10_3_z_up r 0 5)
    (cut10_1_z_up r 0 3)
    (cut5_0_10_us r 1 h10)
    (cut5_10_z_us r 10 0 h16)
    (cut5_3_10_us r 5 h5)
    (cut5_1_10_us r 3 h8)
    (cut3_0_5_us r 1 h14)
    (cut3_10_5_us r 0 h7)
    (cut3_5_z_10s r 5 h6)
    (cut3_1_5_us r 3 h12)
    (cut1_0_z_us r 3 1 h20)
    (cut1_10_z_us r 3 0 h17)
    (cut1_5_z_10s r 3 h9)
    (cut1_3_z_5s r 3 h13)

theorem seed25320 (r : Model) : Yes (asgn r) (seeds 25320) :=
  moveClause r 25320 (sparseMask 0xa30315040106210985099d09bf09d10ad10ccb3073307930d130d53107310f320d3211323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 5 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_5_z_10s r 2 h11)
    (cut0_3_z_5s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_3_z_up r 0 5)
    (cut10_2_z_up r 0 3)
    (cut5_0_10_us r 2 h10)
    (cut5_10_z_us r 10 0 h16)
    (cut5_3_10_us r 5 h5)
    (cut5_2_10_us r 3 h8)
    (cut3_0_5_us r 2 h14)
    (cut3_10_5_us r 0 h7)
    (cut3_5_z_10s r 5 h6)
    (cut3_2_5_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_10_z_us r 3 0 h17)
    (cut2_5_z_10s r 3 h9)
    (cut2_3_z_5s r 3 h13)

theorem seed25321 (r : Model) : Yes (asgn r) (seeds 25321) :=
  moveClause r 25321 (sparseMask 0x5b01c0040104ea0621091309bf0b110ccb31f53239323b329f32a133233325339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 10 5 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h14)
    (cut0_5_9_10s r h6)
    (cut0_3_9_5s r h9)
    (cut0_9_z_us r 9 3 h16)
    (cut10_0_z_up r 0 9)
    (cut10_5_z_up r 0 10)
    (cut10_3_z_up r 0 5)
    (cut10_9_z_up r 0 3)
    (cut5_0_10_9s r h5)
    (cut5_10_z_us r 10 0 h15)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h7)
    (cut3_0_5_9s r h8)
    (cut3_10_5_us r 0 h12)
    (cut3_5_z_10s r 5 h11)
    (cut3_9_5_us r 3 h13)
    (cut9_0_z_up r 3 9 h17)
    (cut9_10_z_up r 3 0)
    (cut9_5_z_10p r 3)
    (cut9_3_z_up r 3 5 h18)

theorem seed25322 (r : Model) : Yes (asgn r) (seeds 25322) :=
  moveClause r 25322 (sparseMask 0x16d01e50299062106e7098509bf09c70a4f0ccb307b308130e130e33107310f314b338b338d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6609 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 10 5 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_5_z_10s r 1 h11)
    (cut0_6_z_5s r 1 h13)
    (cut0_1_z_6s r 1 h15)
    (cut10_0_z_up r 0 1)
    (cut10_5_z_up r 0 10)
    (cut10_6_z_up r 0 5)
    (cut10_1_z_up r 0 6)
    (cut5_0_10_us r 1 h10)
    (cut5_10_z_us r 10 0 h17)
    (cut5_6_10_us r 5 h8)
    (cut5_1_10_6s r h5)
    (cut6_0_z_us r 5 1 h20)
    (cut6_10_z_us r 5 0 h16)
    (cut6_5_z_10s r 5 h7)
    (cut6_1_z_us r 5 6 h19)
    (cut1_0_6_us r 1 h14)
    (cut1_10_6_us r 0 h9)
    (cut1_5_6_10s r h6)
    (cut1_6_z_5s r 6 h12)

theorem seed25323 (r : Model) : Yes (asgn r) (seeds 25323) :=
  moveClause r 25323 (sparseMask 0x16d02f903a7062106e7098509bf09c709d10ccb307d308330e130e53107310f314d338b338d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 10 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_5_z_10s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_6_z_up r 0 5)
    (cut10_2_z_up r 0 6)
    (cut5_0_10_us r 2 h10)
    (cut5_10_z_us r 10 0 h17)
    (cut5_6_10_us r 5 h8)
    (cut5_2_10_6s r h5)
    (cut6_0_z_us r 5 2 h20)
    (cut6_10_z_us r 5 0 h16)
    (cut6_5_z_10s r 5 h7)
    (cut6_2_z_us r 5 6 h19)
    (cut2_0_6_us r 2 h14)
    (cut2_10_6_us r 0 h9)
    (cut2_5_6_10s r h6)
    (cut2_6_z_5s r 6 h12)

theorem seed25324 (r : Model) : Yes (asgn r) (seeds 25324) :=
  moveClause r 25324 (sparseMask 0x18f01eb02af062107b1098509bf09cd0a4f0ccb3087308d30eb30ed3107310f318933913393374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 5 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_5_z_10s r 1 h11)
    (cut0_7_z_5s r 1 h13)
    (cut0_1_z_7s r 1 h15)
    (cut10_0_z_up r 0 1)
    (cut10_5_z_up r 0 10)
    (cut10_7_z_up r 0 5)
    (cut10_1_z_up r 0 7)
    (cut5_0_10_us r 1 h10)
    (cut5_10_z_us r 10 0 h17)
    (cut5_7_10_us r 5 h8)
    (cut5_1_10_7s r h5)
    (cut7_0_z_us r 5 1 h20)
    (cut7_10_z_us r 5 0 h16)
    (cut7_5_z_10s r 5 h7)
    (cut7_1_z_us r 5 7 h19)
    (cut1_0_7_us r 1 h14)
    (cut1_10_7_us r 0 h9)
    (cut1_5_7_10s r h6)
    (cut1_7_z_5s r 7 h12)

theorem seed25325 (r : Model) : Yes (asgn r) (seeds 25325) :=
  moveClause r 25325 (sparseMask 0x3d018f062106ed078107b1083d09bf09cd0ccb312931313149334f3391339333d933db33e737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h13)
    (cut0_5_6_10s r h9)
    (cut0_7_6_5s r h12)
    (cut0_6_z_7s r 6 h15)
    (cut10_0_z_up r 0 6)
    (cut10_5_z_up r 0 10)
    (cut10_7_z_up r 0 5)
    (cut10_6_z_up r 0 7)
    (cut5_0_10_6s r h8)
    (cut5_10_z_us r 10 0 h17)
    (cut5_7_10_us r 5 h11)
    (cut5_6_10_7s r h6)
    (cut7_0_z_us r 5 6 h20)
    (cut7_10_z_us r 5 0 h16)
    (cut7_5_z_10s r 5 h10)
    (cut7_6_z_us r 5 7 h19)
    (cut6_0_7_us r 6 h14)
    (cut6_10_7_us r 0 h7)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h18)

theorem seed25326 (r : Model) : Yes (asgn r) (seeds 25326) :=
  moveClause r 25326 (sparseMask 0x1ab030503d1062106be0865098509bf09d009d10ccb3095309b30f530f93107310f31c53397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6575 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_5_z_10s r 2 h10)
    (cut0_8_z_5s r 2 h12)
    (cut0_2_z_8s r 2 h14)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_8_z_up r 0 5)
    (cut10_2_z_up r 0 8)
    (cut5_0_10_us r 2 h9)
    (cut5_10_z_us r 10 0 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_2_10_8s r h5)
    (cut8_0_z_us r 5 2 h18)
    (cut8_10_z_up r 5 0 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_2_z_us r 5 8 h17)
    (cut2_0_8_us r 2 h13)
    (cut2_10_8_us r 0 h8)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h11)

theorem seed25327 (r : Model) : Yes (asgn r) (seeds 25327) :=
  moveClause r 25327 (sparseMask 0x1ab041304d9062106be0865098509bf09d009e90ccb3097309d30f53107310f3237327d3397386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h16)
    (cut0_5_z_10s r 3 h11)
    (cut0_8_z_5s r 3 h12)
    (cut0_3_z_8s r 3 h14)
    (cut10_0_z_up r 0 3)
    (cut10_5_z_up r 0 10)
    (cut10_8_z_up r 0 5)
    (cut10_3_z_up r 0 8)
    (cut5_0_10_us r 3 h10)
    (cut5_10_z_us r 10 0 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_3_10_8s r h5)
    (cut8_0_z_us r 5 3 h18)
    (cut8_10_z_up r 5 0 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_3_z_us r 5 8 h17)
    (cut3_0_8_us r 3 h13)
    (cut3_10_8_us r 0 h8)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h9)

theorem seed25328 (r : Model) : Yes (asgn r) (seeds 25328) :=
  moveClause r 25328 (sparseMask 0x3d01ab062106be06f30791086508e309bf09d00ccb3133313b31493361339733d933db33f538973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h12)
    (cut0_5_6_10s r h9)
    (cut0_8_6_5s r h11)
    (cut0_6_z_8s r 6 h14)
    (cut10_0_z_up r 0 6)
    (cut10_5_z_up r 0 10)
    (cut10_8_z_up r 0 5)
    (cut10_6_z_up r 0 8)
    (cut5_0_10_6s r h8)
    (cut5_10_z_us r 10 0 h15)
    (cut5_8_10_us r 5 h10)
    (cut5_6_10_8s r h6)
    (cut8_0_z_us r 5 6 h18)
    (cut8_10_z_up r 5 0 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_6_z_us r 5 8 h17)
    (cut6_0_8_us r 6 h13)
    (cut6_10_8_us r 0 h7)
    (cut6_5_8_10s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed25329 (r : Model) : Yes (asgn r) (seeds 25329) :=
  moveClause r 25329 (sparseMask 0x1c0030b03e2062108fd098509bf09d10ccb30a130a730ff31033107310f31f9339b38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6575 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 10 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_5_z_10s r 2 h10)
    (cut0_9_z_5s r 2 h12)
    (cut0_2_z_9s r 2 h14)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut10_2_z_up r 0 9)
    (cut5_0_10_us r 2 h9)
    (cut5_10_z_us r 10 0 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_2_10_9s r h5)
    (cut9_0_z_up r 5 2 h17)
    (cut9_10_z_up r 5 0)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h18)
    (cut2_0_9_us r 2 h13)
    (cut2_10_9_us r 0 h8)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h11)

theorem seed25330 (r : Model) : Yes (asgn r) (seeds 25330) :=
  moveClause r 25330 (sparseMask 0x1c0041904ea062108fd098509bf09e90ccb30a330a930ff3107310f32393295339b38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 10 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h16)
    (cut0_5_z_10s r 3 h11)
    (cut0_9_z_5s r 3 h12)
    (cut0_3_z_9s r 3 h14)
    (cut10_0_z_up r 0 3)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut10_3_z_up r 0 9)
    (cut5_0_10_us r 3 h10)
    (cut5_10_z_us r 10 0 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_3_10_9s r h5)
    (cut9_0_z_up r 5 3 h17)
    (cut9_10_z_up r 5 0)
    (cut9_5_z_10p r 5)
    (cut9_3_z_up r 5 9 h18)
    (cut3_0_9_us r 3 h13)
    (cut3_10_9_us r 0 h8)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed25331 (r : Model) : Yes (asgn r) (seeds 25331) :=
  moveClause r 25331 (sparseMask 0x3d01c0062106f9079e08fd096109bf0ccb313d314531493375339b33d933db340338e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6886 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 10 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h12)
    (cut0_5_6_10s r h9)
    (cut0_9_6_5s r h11)
    (cut0_6_z_9s r 6 h14)
    (cut10_0_z_up r 0 6)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut10_6_z_up r 0 9)
    (cut5_0_10_6s r h8)
    (cut5_10_z_us r 10 0 h15)
    (cut5_9_10_us r 5 h10)
    (cut5_6_10_9s r h6)
    (cut9_0_z_up r 5 6 h17)
    (cut9_10_z_up r 5 0)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h18)
    (cut6_0_9_us r 6 h13)
    (cut6_10_9_us r 0 h7)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h16)

theorem seed25332 (r : Model) : Yes (asgn r) (seeds 25332) :=
  moveClause r 25332 (sparseMask 0x690201040706ff0985099109c70a4f0ac30ccb307f3085311131153147314f32133217324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 6 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_6_z_10s r 1 h11)
    (cut0_3_z_6s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut10_0_z_up r 0 1)
    (cut10_6_z_up r 0 10)
    (cut10_3_z_up r 0 6)
    (cut10_1_z_up r 0 3)
    (cut6_0_10_us r 1 h10)
    (cut6_10_z_us r 10 0 h16)
    (cut6_3_10_us r 6 h5)
    (cut6_1_10_us r 3 h8)
    (cut3_0_6_us r 1 h14)
    (cut3_10_6_us r 0 h7)
    (cut3_6_z_10s r 6 h6)
    (cut3_1_6_us r 3 h12)
    (cut1_0_z_us r 3 1 h20)
    (cut1_10_z_us r 3 0 h17)
    (cut1_6_z_10s r 3 h9)
    (cut1_3_z_6s r 3 h13)

theorem seed25333 (r : Model) : Yes (asgn r) (seeds 25333) :=
  moveClause r 25333 (sparseMask 0xa30315040706ff0985099d09c709d10ad10ccb307f3085311331173147314f32153219324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 6 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_6_z_10s r 2 h11)
    (cut0_3_z_6s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut10_0_z_up r 0 2)
    (cut10_6_z_up r 0 10)
    (cut10_3_z_up r 0 6)
    (cut10_2_z_up r 0 3)
    (cut6_0_10_us r 2 h10)
    (cut6_10_z_us r 10 0 h16)
    (cut6_3_10_us r 6 h5)
    (cut6_2_10_us r 3 h8)
    (cut3_0_6_us r 2 h14)
    (cut3_10_6_us r 0 h7)
    (cut3_6_z_10s r 6 h6)
    (cut3_2_6_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_10_z_us r 3 0 h17)
    (cut2_6_z_10s r 3 h9)
    (cut2_3_z_6s r 3 h13)

theorem seed25334 (r : Model) : Yes (asgn r) (seeds 25334) :=
  moveClause r 25334 (sparseMask 0x5b01c0040704ea06ff091309c70b110ccb31f5324d324f32a332a533b533b73411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6919 r) rfl
  let h9 := neg h (eq6918 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 10 6 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h14)
    (cut0_6_9_10s r h6)
    (cut0_3_9_6s r h9)
    (cut0_9_z_us r 9 3 h16)
    (cut10_0_z_up r 0 9)
    (cut10_6_z_up r 0 10)
    (cut10_3_z_up r 0 6)
    (cut10_9_z_up r 0 3)
    (cut6_0_10_9s r h5)
    (cut6_10_z_us r 10 0 h15)
    (cut6_3_10_us r 6 h10)
    (cut6_9_10_us r 3 h7)
    (cut3_0_6_9s r h8)
    (cut3_10_6_us r 0 h12)
    (cut3_6_z_10s r 6 h11)
    (cut3_9_6_us r 3 h13)
    (cut9_0_z_up r 3 9 h17)
    (cut9_10_z_up r 3 0)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h18)

theorem seed25335 (r : Model) : Yes (asgn r) (seeds 25335) :=
  moveClause r 25335 (sparseMask 0x5101ab060906c106ff078e086509c709d00ccb30f531c13345334d338b338d33d133d3340d347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6566 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h14)
    (cut0_6_8_10s r h6)
    (cut0_5_8_6s r h9)
    (cut0_8_z_5s r 8 h15)
    (cut10_0_z_up r 0 8)
    (cut10_6_z_up r 0 10)
    (cut10_5_z_up r 0 6)
    (cut10_8_z_up r 0 5)
    (cut6_0_10_8s r h5)
    (cut6_10_z_us r 10 0 h16)
    (cut6_5_10_us r 6 h10)
    (cut6_8_10_us r 5 h7)
    (cut5_0_6_8s r h8)
    (cut5_10_6_us r 0 h12)
    (cut5_6_z_10s r 6 h11)
    (cut5_8_6_us r 5 h13)
    (cut8_0_z_us r 5 8 h18)
    (cut8_10_z_up r 5 0 h20)
    (cut8_6_z_10p r 5 h19)
    (cut8_5_z_us r 5 6 h17)

theorem seed25336 (r : Model) : Yes (asgn r) (seeds 25336) :=
  moveClause r 25336 (sparseMask 0x18f01eb02af06ff07b5098509c709cd0a4f0ccb3087308d312b312d3147314f318934073409374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_6_z_10s r 1 h11)
    (cut0_7_z_6s r 1 h13)
    (cut0_1_z_7s r 1 h15)
    (cut10_0_z_up r 0 1)
    (cut10_6_z_up r 0 10)
    (cut10_7_z_up r 0 6)
    (cut10_1_z_up r 0 7)
    (cut6_0_10_us r 1 h10)
    (cut6_10_z_us r 10 0 h17)
    (cut6_7_10_us r 6 h8)
    (cut6_1_10_7s r h5)
    (cut7_0_z_us r 6 1 h20)
    (cut7_10_z_us r 6 0 h16)
    (cut7_6_z_10s r 6 h7)
    (cut7_1_z_us r 6 7 h19)
    (cut1_0_7_us r 1 h14)
    (cut1_10_7_us r 0 h9)
    (cut1_6_7_10s r h6)
    (cut1_7_z_6s r 7 h12)

theorem seed25337 (r : Model) : Yes (asgn r) (seeds 25337) :=
  moveClause r 25337 (sparseMask 0x18f02ff03bd06ff07b5098509c709cd09d10ccb3089308f312b312f3147314f318b34073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_6_z_10s r 2 h11)
    (cut0_7_z_6s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut10_0_z_up r 0 2)
    (cut10_6_z_up r 0 10)
    (cut10_7_z_up r 0 6)
    (cut10_2_z_up r 0 7)
    (cut6_0_10_us r 2 h10)
    (cut6_10_z_us r 10 0 h17)
    (cut6_7_10_us r 6 h8)
    (cut6_2_10_7s r h5)
    (cut7_0_z_us r 6 2 h20)
    (cut7_10_z_us r 6 0 h16)
    (cut7_6_z_10s r 6 h7)
    (cut7_2_z_us r 6 7 h19)
    (cut2_0_7_us r 2 h14)
    (cut2_10_7_us r 0 h9)
    (cut2_6_7_10s r h6)
    (cut2_7_z_6s r 7 h12)

theorem seed25338 (r : Model) : Yes (asgn r) (seeds 25338) :=
  moveClause r 25338 (sparseMask 0x18f051505c706ff07b5098509c709cd09fd0ccb30bf30c1312b3147314f32bd32d13407340937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 10 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h18)
    (cut0_6_z_10s r 4 h12)
    (cut0_7_z_6s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut10_0_z_up r 0 4)
    (cut10_6_z_up r 0 10)
    (cut10_7_z_up r 0 6)
    (cut10_4_z_up r 0 7)
    (cut6_0_10_us r 4 h11)
    (cut6_10_z_us r 10 0 h17)
    (cut6_7_10_us r 6 h8)
    (cut6_4_10_7s r h5)
    (cut7_0_z_us r 6 4 h20)
    (cut7_10_z_us r 6 0 h16)
    (cut7_6_z_10s r 6 h7)
    (cut7_4_z_us r 6 7 h19)
    (cut4_0_7_us r 4 h14)
    (cut4_10_7_us r 0 h9)
    (cut4_6_7_10s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed25339 (r : Model) : Yes (asgn r) (seeds 25339) :=
  moveClause r 25339 (sparseMask 0x1ab051b05db06ff078e0869098509c709d009fd0ccb30c330c531353147314f32bf32e1340d38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h16)
    (cut0_6_z_10s r 4 h11)
    (cut0_8_z_6s r 4 h12)
    (cut0_4_z_8s r 4 h14)
    (cut10_0_z_up r 0 4)
    (cut10_6_z_up r 0 10)
    (cut10_8_z_up r 0 6)
    (cut10_4_z_up r 0 8)
    (cut6_0_10_us r 4 h10)
    (cut6_10_z_us r 10 0 h15)
    (cut6_8_10_us r 6 h7)
    (cut6_4_10_8s r h5)
    (cut8_0_z_us r 6 4 h18)
    (cut8_10_z_up r 6 0 h20)
    (cut8_6_z_10p r 6 h19)
    (cut8_4_z_us r 6 8 h17)
    (cut4_0_8_us r 4 h13)
    (cut4_10_8_us r 0 h8)
    (cut4_6_8_10s r h6)
    (cut4_8_z_6s r 8 h9)

theorem seed25340 (r : Model) : Yes (asgn r) (seeds 25340) :=
  moveClause r 25340 (sparseMask 0x1c0030b03e206ff0901098509c709d10ccb30a130a7313f31433147314f31f9341138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6607 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 10 6 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h16)
    (cut0_6_z_10s r 2 h10)
    (cut0_9_z_6s r 2 h12)
    (cut0_2_z_9s r 2 h14)
    (cut10_0_z_up r 0 2)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut10_2_z_up r 0 9)
    (cut6_0_10_us r 2 h9)
    (cut6_10_z_us r 10 0 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_2_10_9s r h5)
    (cut9_0_z_up r 6 2 h17)
    (cut9_10_z_up r 6 0)
    (cut9_6_z_10p r 6)
    (cut9_2_z_up r 6 9 h18)
    (cut2_0_9_us r 2 h13)
    (cut2_10_9_us r 0 h8)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h11)

theorem seed25341 (r : Model) : Yes (asgn r) (seeds 25341) :=
  moveClause r 25341 (sparseMask 0x1c0052105ec06ff0901098509c709fd0ccb30c730c9313f3147314f32c132f1341138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 10 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h16)
    (cut0_6_z_10s r 4 h11)
    (cut0_9_z_6s r 4 h12)
    (cut0_4_z_9s r 4 h14)
    (cut10_0_z_up r 0 4)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut10_4_z_up r 0 9)
    (cut6_0_10_us r 4 h10)
    (cut6_10_z_us r 10 0 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_4_10_9s r h5)
    (cut9_0_z_up r 6 4 h17)
    (cut9_10_z_up r 6 0)
    (cut9_6_z_10p r 6)
    (cut9_4_z_up r 6 9 h18)
    (cut4_0_9_us r 4 h13)
    (cut4_10_9_us r 0 h8)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed25342 (r : Model) : Yes (asgn r) (seeds 25342) :=
  moveClause r 25342 (sparseMask 0x4701c006ff077c07c1083808560901096909c709ca0ccb317b3183318733f73411344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6951 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 10 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_7_us r 0 h9)
    (cut0_6_7_10s r h6)
    (cut0_9_7_6s r h8)
    (cut0_7_z_9s r 7 h11)
    (cut10_0_z_up r 0 7)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut10_7_z_up r 0 9)
    (cut6_0_10_7s r h5)
    (cut6_10_z_us r 10 0 h12)
    (cut6_9_10_us r 6 h7)
    (cut6_7_10_9p r h16)
    (cut9_0_z_up r 6 7 h14)
    (cut9_10_z_up r 6 0)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_0_9_us r 7 h10)
    (cut7_10_9_up r 0 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed25343 (r : Model) : Yes (asgn r) (seeds 25343) :=
  moveClause r 25343 (sparseMask 0x5101aa01c006ff087308de08f60901096e09c70ccb31b731c133fd3411347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6954 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq214 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 10 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_8_us r 0 h9)
    (cut0_6_8_10s r h6)
    (cut0_9_8_6s r h8)
    (cut0_8_z_9s r 8 h10)
    (cut10_0_z_up r 0 8)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut10_8_z_up r 0 9)
    (cut6_0_10_8s r h5)
    (cut6_10_z_us r 10 0 h11)
    (cut6_9_10_us r 6 h7)
    (cut6_8_10_9p r h14)
    (cut9_0_z_up r 6 8 h13)
    (cut9_10_z_up r 6 0)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h15)
    (cut8_0_9_up r 8 h12)
    (cut8_10_9_up r 0)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h16)

theorem seed25344 (r : Model) : Yes (asgn r) (seeds 25344) :=
  moveClause r 25344 (sparseMask 0xa301eb031507c70985099d09cd09d109e30ccb3087308d31853189318d321b321d321f322132513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 7 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_7_z_10s r 2 h13)
    (cut0_1_z_7s r 2 h15)
    (cut0_2_z_us r 2 1 h19)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut10_1_z_up r 0 7)
    (cut10_2_z_up r 0 1)
    (cut7_0_10_us r 2 h11)
    (cut7_10_z_us r 10 0 h16)
    (cut7_1_10_us r 7 h8)
    (cut7_2_10_us r 1 h7)
    (cut1_0_7_us r 2 h14)
    (cut1_10_7_us r 0 h12)
    (cut1_7_z_10s r 7 h10)
    (cut1_2_7_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_10_z_us r 1 0 h17)
    (cut2_7_z_10s r 1 h9)
    (cut2_1_z_7s r 1 h5)

theorem seed25345 (r : Model) : Yes (asgn r) (seeds 25345) :=
  moveClause r 25345 (sparseMask 0x11701eb052b07c7098509b509cd09fd0a0d0ccb3087308d3159315d31853189318d321b321f32fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 10 7 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_z_us r 4 0 h18)
    (cut0_7_z_10s r 4 h11)
    (cut0_1_z_7s r 4 h15)
    (cut0_4_z_us r 4 1 h19)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_1_z_up r 0 7)
    (cut10_4_z_up r 0 1)
    (cut7_0_10_us r 4 h9)
    (cut7_10_z_us r 10 0 h16)
    (cut7_1_10_us r 7 h7)
    (cut7_4_10_us r 1 h5)
    (cut1_0_7_us r 4 h14)
    (cut1_10_7_us r 0 h10)
    (cut1_7_z_10s r 7 h8)
    (cut1_4_7_us r 1 h13)
    (cut4_0_z_us r 1 4 h20)
    (cut4_10_z_us r 1 0 h17)
    (cut4_7_z_10s r 1 h6)
    (cut4_1_z_7s r 1 h12)

theorem seed25346 (r : Model) : Yes (asgn r) (seeds 25346) :=
  moveClause r 25346 (sparseMask 0x33014501eb062507c709bf09cd0a1d0ccb3109316131653189318d321b321f335d3391339334a734a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7040 r) rfl
  let h6 := neg h (eq7039 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6874 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 10 7 1 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_5_us r 0 h16)
    (cut0_7_5_10s r h9)
    (cut0_1_5_7s r h6)
    (cut0_5_z_us r 5 1 h19)
    (cut10_0_z_up r 0 5)
    (cut10_7_z_up r 0 10)
    (cut10_1_z_up r 0 7)
    (cut10_5_z_up r 0 1)
    (cut7_0_10_us r 5 h12)
    (cut7_10_z_us r 10 0 h17)
    (cut7_1_10_us r 7 h10)
    (cut7_5_10_us r 1 h7)
    (cut1_0_7_5s r h5)
    (cut1_10_7_us r 0 h13)
    (cut1_7_z_10s r 7 h11)
    (cut1_5_7_us r 1 h15)
    (cut5_0_z_us r 1 5 h20)
    (cut5_10_z_us r 1 0 h18)
    (cut5_7_z_10s r 1 h8)
    (cut5_1_z_7s r 1 h14)

theorem seed25347 (r : Model) : Yes (asgn r) (seeds 25347) :=
  moveClause r 25347 (sparseMask 0x3d016d01eb070307c709c709cd0a2b0ccb31493169316d3189318d321b321f33e53407340934b734b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7048 r) rfl
  let h6 := neg h (eq7047 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6942 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 10 7 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_6_us r 0 h16)
    (cut0_7_6_10s r h9)
    (cut0_1_6_7s r h6)
    (cut0_6_z_us r 6 1 h19)
    (cut10_0_z_up r 0 6)
    (cut10_7_z_up r 0 10)
    (cut10_1_z_up r 0 7)
    (cut10_6_z_up r 0 1)
    (cut7_0_10_us r 6 h12)
    (cut7_10_z_us r 10 0 h17)
    (cut7_1_10_us r 7 h10)
    (cut7_6_10_us r 1 h7)
    (cut1_0_7_6s r h5)
    (cut1_10_7_us r 0 h13)
    (cut1_7_z_10s r 7 h11)
    (cut1_6_7_us r 1 h15)
    (cut6_0_z_us r 1 6 h20)
    (cut6_10_z_us r 1 0 h18)
    (cut6_7_z_10s r 1 h8)
    (cut6_1_z_7s r 1 h14)

theorem seed25348 (r : Model) : Yes (asgn r) (seeds 25348) :=
  moveClause r 25348 (sparseMask 0xa30315040d07c70985099d09cd09d10ad10ccb308b3091315331573185318d321d3221326532a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 7 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_7_z_10s r 2 h11)
    (cut0_3_z_7s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut10_3_z_up r 0 7)
    (cut10_2_z_up r 0 3)
    (cut7_0_10_us r 2 h10)
    (cut7_10_z_us r 10 0 h16)
    (cut7_3_10_us r 7 h5)
    (cut7_2_10_us r 3 h8)
    (cut3_0_7_us r 2 h14)
    (cut3_10_7_us r 0 h7)
    (cut3_7_z_10s r 7 h6)
    (cut3_2_7_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_10_z_us r 3 0 h17)
    (cut2_7_z_10s r 3 h9)
    (cut2_3_z_7s r 3 h13)

theorem seed25349 (r : Model) : Yes (asgn r) (seeds 25349) :=
  moveClause r 25349 (sparseMask 0x117040d052b07c7098509b509cd09fd0adf0ccb308b30913185318d32553257326532a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 10 7 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_z_us r 4 0 h18)
    (cut0_7_z_10s r 4 h13)
    (cut0_3_z_7s r 4 h15)
    (cut0_4_z_us r 4 3 h19)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_3_z_up r 0 7)
    (cut10_4_z_up r 0 3)
    (cut7_0_10_us r 4 h12)
    (cut7_10_z_us r 10 0 h16)
    (cut7_3_10_us r 7 h7)
    (cut7_4_10_us r 3 h5)
    (cut3_0_7_us r 4 h14)
    (cut3_10_7_us r 0 h9)
    (cut3_7_z_10s r 7 h8)
    (cut3_4_7_us r 3 h11)
    (cut4_0_z_us r 3 4 h20)
    (cut4_10_z_us r 3 0 h17)
    (cut4_7_z_10s r 3 h6)
    (cut4_3_z_7s r 3 h10)

theorem seed25350 (r : Model) : Yes (asgn r) (seeds 25350) :=
  moveClause r 25350 (sparseMask 0x690201051507c70985099109cd0a4f0b250ccb30bf30c13159315d3185318d321b321f32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 7 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h18)
    (cut0_7_z_10s r 1 h11)
    (cut0_4_z_7s r 1 h15)
    (cut0_1_z_us r 1 4 h19)
    (cut10_0_z_up r 0 1)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_1_z_up r 0 4)
    (cut7_0_10_us r 1 h10)
    (cut7_10_z_us r 10 0 h16)
    (cut7_4_10_us r 7 h5)
    (cut7_1_10_us r 4 h8)
    (cut4_0_7_us r 1 h14)
    (cut4_10_7_us r 0 h7)
    (cut4_7_z_10s r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut1_0_z_us r 4 1 h20)
    (cut1_10_z_us r 4 0 h17)
    (cut1_7_z_10s r 4 h9)
    (cut1_4_z_7s r 4 h13)

theorem seed25351 (r : Model) : Yes (asgn r) (seeds 25351) :=
  moveClause r 25351 (sparseMask 0xa30315051507c70985099d09cd09d10b330ccb30bf30c1315b315f3185318d321d322132d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 7 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h18)
    (cut0_7_z_10s r 2 h11)
    (cut0_4_z_7s r 2 h15)
    (cut0_2_z_us r 2 4 h19)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_2_z_up r 0 4)
    (cut7_0_10_us r 2 h10)
    (cut7_10_z_us r 10 0 h16)
    (cut7_4_10_us r 7 h5)
    (cut7_2_10_us r 4 h8)
    (cut4_0_7_us r 2 h14)
    (cut4_10_7_us r 0 h7)
    (cut4_7_z_10s r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut2_0_z_us r 4 2 h20)
    (cut2_10_z_us r 4 0 h17)
    (cut2_7_z_10s r 4 h9)
    (cut2_4_z_7s r 4 h13)

theorem seed25352 (r : Model) : Yes (asgn r) (seeds 25352) :=
  moveClause r 25352 (sparseMask 0xdd0423051507c7098509a909cd09e90b410ccb30bf30c13185318d3255325732a732a932d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 10 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h18)
    (cut0_7_z_10s r 3 h13)
    (cut0_4_z_7s r 3 h15)
    (cut0_3_z_us r 3 4 h19)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_3_z_up r 0 4)
    (cut7_0_10_us r 3 h12)
    (cut7_10_z_us r 10 0 h16)
    (cut7_4_10_us r 7 h5)
    (cut7_3_10_us r 4 h8)
    (cut4_0_7_us r 3 h14)
    (cut4_10_7_us r 0 h7)
    (cut4_7_z_10s r 7 h6)
    (cut4_3_7_us r 4 h10)
    (cut3_0_z_us r 4 3 h20)
    (cut3_10_z_us r 4 0 h17)
    (cut3_7_z_10s r 4 h9)
    (cut3_4_z_7s r 4 h11)

theorem seed25353 (r : Model) : Yes (asgn r) (seeds 25353) :=
  moveClause r 25353 (sparseMask 0x51018a01ab051505db07c70848087d08ec09cd09d00b6b0ccb31c132cd32d132fb32fd342b342d3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h12)
    (cut0_7_8_10s r h5)
    (cut0_4_8_7s r h7)
    (cut0_8_z_us r 8 4 h14)
    (cut10_0_z_up r 0 8)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_8_z_up r 0 4)
    (cut7_0_10_8p r h17)
    (cut7_10_z_us r 10 0 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut4_0_7_8s r h6)
    (cut4_10_7_us r 0 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_0_z_us r 4 8 h16)
    (cut8_10_z_up r 4 0 h20)
    (cut8_7_z_10p r 4 h18)
    (cut8_4_z_us r 4 7 h15)

theorem seed25354 (r : Model) : Yes (asgn r) (seeds 25354) :=
  moveClause r 25354 (sparseMask 0x5b018601c0051505ec07c70913096609cd0b710ccb31f532cf32d132fb32fd342f3431349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h12)
    (cut0_7_9_10s r h5)
    (cut0_4_9_7s r h7)
    (cut0_9_z_us r 9 4 h14)
    (cut10_0_z_up r 0 9)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_9_z_up r 0 4)
    (cut7_0_10_9p r h15)
    (cut7_10_z_us r 10 0 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_0_7_9s r h6)
    (cut4_10_7_us r 0 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_0_z_up r 4 9 h16)
    (cut9_10_z_up r 4 0)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed25355 (r : Model) : Yes (asgn r) (seeds 25355) :=
  moveClause r 25355 (sparseMask 0x2f3060f07c7098509cd09d10ccb3071307730e930f1310d316331673185318d3221335f33913393358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1220 r) rfl
  fiveTest r.q 0 10 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h20)
    (cut0_7_z_10s r 2 h11)
    (cut0_5_z_7s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut10_5_z_up r 0 7)
    (cut10_2_z_up r 0 5)
    (cut7_0_10_us r 2 h10)
    (cut7_10_z_us r 10 0 h19)
    (cut7_5_10_us r 7 h6)
    (cut7_2_10_us r 5 h9)
    (cut5_0_7_us r 2 h15)
    (cut5_10_7_us r 0 h8)
    (cut5_7_z_10s r 7 h7)
    (cut5_2_7_us r 5 h12)
    (cut2_0_5_us r 2 h17)
    (cut2_10_5_us r 0 h14)
    (cut2_7_5_10s r h5)
    (cut2_5_z_7s r 5 h13)

theorem seed25356 (r : Model) : Yes (asgn r) (seeds 25356) :=
  moveClause r 25356 (sparseMask 0x50f06ed07c7098509cd09fd0ccb30bb30bd312931313185318d32c332c932cb32fd33e73407340936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6538 r) rfl
  let h18 := neg h (eq6537 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1220 r) rfl
  fiveTest r.q 0 10 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h20)
    (cut0_7_z_10s r 4 h14)
    (cut0_6_z_7s r 4 h16)
    (cut0_4_z_6s r 4 h18)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut10_4_z_up r 0 6)
    (cut7_0_10_us r 4 h13)
    (cut7_10_z_us r 10 0 h19)
    (cut7_6_10_us r 7 h6)
    (cut7_4_10_us r 6 h9)
    (cut6_0_7_us r 4 h15)
    (cut6_10_7_us r 0 h8)
    (cut6_7_z_10s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut4_0_6_us r 4 h17)
    (cut4_10_6_us r 0 h12)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h11)

theorem seed25357 (r : Model) : Yes (asgn r) (seeds 25357) :=
  moveClause r 25357 (sparseMask 0x51018a01ab06ed079107c70848086908ec09cd09d00ccb313531c133df33e734073409344334453485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6990 r) rfl
  let h7 := neg h (eq6989 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h12)
    (cut0_7_8_10s r h5)
    (cut0_6_8_7s r h7)
    (cut0_8_z_6s r 8 h13)
    (cut10_0_z_up r 0 8)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut10_8_z_up r 0 6)
    (cut7_0_10_8p r h17)
    (cut7_10_z_us r 10 0 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut6_0_7_8s r h6)
    (cut6_10_7_us r 0 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_0_z_us r 6 8 h16)
    (cut8_10_z_up r 6 0 h20)
    (cut8_7_z_10p r 6 h18)
    (cut8_6_z_us r 6 7 h15)

theorem seed25358 (r : Model) : Yes (asgn r) (seeds 25358) :=
  moveClause r 25358 (sparseMask 0x1ab051b05c405db07c70848086d08ec098509cd09d009fd0ccb30c330c531733185318d32cd32e1388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_7_z_10s r 4 h9)
    (cut0_8_z_7s r 4 h10)
    (cut0_4_z_8s r 4 h12)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_8_z_up r 0 7)
    (cut10_4_z_up r 0 8)
    (cut7_0_10_us r 4 h8)
    (cut7_10_z_us r 10 0 h13)
    (cut7_8_10_up r 7 h19)
    (cut7_4_10_8p r h17)
    (cut8_0_z_us r 7 4 h16)
    (cut8_10_z_up r 7 0 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_4_z_us r 7 8 h15)
    (cut4_0_8_us r 4 h11)
    (cut4_10_8_us r 0 h6)
    (cut4_7_8_10s r h5)
    (cut4_8_z_7s r 8 h7)

theorem seed25359 (r : Model) : Yes (asgn r) (seeds 25359) :=
  moveClause r 25359 (sparseMask 0x5b018601aa01c007c70848086d08ec08f60909096e09cd09d00ccb31b931f5344f349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6995 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq196 r) rfl
  let h11 := pos h (eq214 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h7)
    (cut0_7_9_10s r h5)
    (cut0_8_9_7s r h6)
    (cut0_9_z_8s r 9 h8)
    (cut10_0_z_up r 0 9)
    (cut10_7_z_up r 0 10)
    (cut10_8_z_up r 0 7)
    (cut10_9_z_up r 0 8)
    (cut7_0_10_9p r h10)
    (cut7_10_z_us r 10 0 h9)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_0_z_9p r 7 h11)
    (cut8_10_z_up r 7 0 h17)
    (cut8_7_z_10p r 7 h13)
    (cut8_9_z_up r 7 8 h16)
    (cut9_0_z_up r 8 9 h12)
    (cut9_10_z_up r 8 0)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed25360 (r : Model) : Yes (asgn r) (seeds 25360) :=
  moveClause r 25360 (sparseMask 0x1c0030b03b803e207c709050966098509cd09d10ccb30a130a7317d31813185318d31f938c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6696 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6638 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_7_z_10s r 2 h8)
    (cut0_9_z_7s r 2 h10)
    (cut0_2_z_9s r 2 h12)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_2_z_up r 0 9)
    (cut7_0_10_us r 2 h7)
    (cut7_10_z_us r 10 0 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_2_10_9p r h16)
    (cut9_0_z_up r 7 2 h15)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_2_z_up r 7 9 h17)
    (cut2_0_9_us r 2 h11)
    (cut2_10_9_us r 0 h6)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h9)

theorem seed25361 (r : Model) : Yes (asgn r) (seeds 25361) :=
  moveClause r 25361 (sparseMask 0x1c0041904c004ea07c709050966098509cd09e90ccb30a330a9317d3185318d3263329538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h14)
    (cut0_7_z_10s r 3 h9)
    (cut0_9_z_7s r 3 h10)
    (cut0_3_z_9s r 3 h12)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_3_z_up r 0 9)
    (cut7_0_10_us r 3 h8)
    (cut7_10_z_us r 10 0 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_3_10_9p r h16)
    (cut9_0_z_up r 7 3 h15)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_3_z_up r 7 9 h17)
    (cut3_0_9_us r 3 h11)
    (cut3_10_9_us r 0 h6)
    (cut3_7_9_10s r h5)
    (cut3_9_z_7s r 9 h7)

theorem seed25362 (r : Model) : Yes (asgn r) (seeds 25362) :=
  moveClause r 25362 (sparseMask 0x1c0052105c205ec07c709050966098509cd09fd0ccb30c730c9317d3185318d32cf32f138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_7_z_10s r 4 h9)
    (cut0_9_z_7s r 4 h10)
    (cut0_4_z_9s r 4 h12)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_4_z_up r 0 9)
    (cut7_0_10_us r 4 h8)
    (cut7_10_z_us r 10 0 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_4_10_9p r h16)
    (cut9_0_z_up r 7 4 h15)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_4_z_up r 7 9 h17)
    (cut4_0_9_us r 4 h11)
    (cut4_10_9_us r 0 h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed25363 (r : Model) : Yes (asgn r) (seeds 25363) :=
  moveClause r 25363 (sparseMask 0x3301c0061b06aa06d007c70905096609cd0ccb30fd31053109318d335b335d337b338738eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6874 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_5_us r 0 h11)
    (cut0_7_5_10s r h8)
    (cut0_9_5_7s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut10_0_z_up r 0 5)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_5_z_up r 0 9)
    (cut7_0_10_us r 5 h10)
    (cut7_10_z_us r 10 0 h14)
    (cut7_9_10_up r 7 h18)
    (cut7_5_10_9p r h16)
    (cut9_0_z_up r 7 5 h15)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_5_z_up r 7 9 h17)
    (cut5_0_9_us r 5 h12)
    (cut5_10_9_us r 0 h6)
    (cut5_7_9_10s r h5)
    (cut5_9_z_7s r 9 h9)

theorem seed25364 (r : Model) : Yes (asgn r) (seeds 25364) :=
  moveClause r 25364 (sparseMask 0x3d01c006f9077c079e07c708380905096609cd0ccb313d31453149318d33e333e533f73403) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6957 r) rfl
  let h6 := neg h (eq6951 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h10)
    (cut0_7_6_10s r h7)
    (cut0_9_6_7s r h6)
    (cut0_6_z_9s r 6 h12)
    (cut10_0_z_up r 0 6)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_6_z_up r 0 9)
    (cut7_0_10_us r 6 h9)
    (cut7_10_z_us r 10 0 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_6_10_9p r h15)
    (cut9_0_z_up r 7 6 h14)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_6_z_up r 7 9 h16)
    (cut6_0_9_us r 6 h11)
    (cut6_10_9_us r 0 h5)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)

theorem seed25365 (r : Model) : Yes (asgn r) (seeds 25365) :=
  moveClause r 25365 (sparseMask 0x51018a01aa01c007c7087308f609050966096e09cd0ccb31b731c134533485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6997 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq198 r) rfl
  let h11 := pos h (eq214 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 0 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_8_us r 0 h7)
    (cut0_7_8_10s r h5)
    (cut0_9_8_7s r h6)
    (cut0_8_z_9s r 8 h8)
    (cut10_0_z_up r 0 8)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_8_z_up r 0 9)
    (cut7_0_10_8p r h10)
    (cut7_10_z_us r 10 0 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_0_z_up r 7 8 h12)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_0_9_up r 8 h11)
    (cut8_10_9_up r 0)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed25366 (r : Model) : Yes (asgn r) (seeds 25366) :=
  moveClause r 25366 (sparseMask 0x11701a601f102c0052b05d80879098509b509d009fd0a0d0ccb309330993197319b31bf31c3322332ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_8_z_10s r 4 h8)
    (cut0_1_z_8s r 4 h12)
    (cut0_4_z_us r 4 1 h15)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut10_1_z_up r 0 8)
    (cut10_4_z_up r 0 1)
    (cut8_0_10_up r 4 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_1_10_up r 8 h18)
    (cut8_4_10_up r 1 h19)
    (cut1_0_8_us r 4 h11)
    (cut1_10_8_us r 0 h7)
    (cut1_8_z_10s r 8 h6)
    (cut1_4_8_us r 1 h10)
    (cut4_0_z_us r 1 4 h16)
    (cut4_10_z_us r 1 0 h13)
    (cut4_8_z_10s r 1 h5)
    (cut4_1_z_8s r 1 h9)

theorem seed25367 (r : Model) : Yes (asgn r) (seeds 25367) :=
  moveClause r 25367 (sparseMask 0x33014501a601f102c0062506be087909bf09d00a1d0ccb3109319f31a331c332233371339734ab34ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7042 r) rfl
  let h6 := neg h (eq7041 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 1 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_5_us r 0 h13)
    (cut0_8_5_10s r h8)
    (cut0_1_5_8s r h6)
    (cut0_5_z_us r 5 1 h15)
    (cut10_0_z_up r 0 5)
    (cut10_8_z_up r 0 10)
    (cut10_1_z_up r 0 8)
    (cut10_5_z_up r 0 1)
    (cut8_0_10_up r 5 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_1_10_up r 8 h18)
    (cut8_5_10_up r 1 h19)
    (cut1_0_8_5s r h5)
    (cut1_10_8_us r 0 h10)
    (cut1_8_z_10s r 8 h9)
    (cut1_5_8_us r 1 h12)
    (cut5_0_z_us r 1 5 h16)
    (cut5_10_z_us r 1 0 h14)
    (cut5_8_z_10s r 1 h7)
    (cut5_1_z_8s r 1 h11)

theorem seed25368 (r : Model) : Yes (asgn r) (seeds 25368) :=
  moveClause r 25368 (sparseMask 0x3d016d01a601f102c00703078e087909c709d00a2b0ccb314931a731ab31c3322333f3340d34bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6949 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_6_us r 0 h13)
    (cut0_8_6_10s r h8)
    (cut0_1_6_8s r h6)
    (cut0_6_z_us r 6 1 h15)
    (cut10_0_z_up r 0 6)
    (cut10_8_z_up r 0 10)
    (cut10_1_z_up r 0 8)
    (cut10_6_z_up r 0 1)
    (cut8_0_10_up r 6 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_1_10_up r 8 h18)
    (cut8_6_10_up r 1 h19)
    (cut1_0_8_6s r h5)
    (cut1_10_8_us r 0 h10)
    (cut1_8_z_10s r 8 h9)
    (cut1_6_8_us r 1 h12)
    (cut6_0_z_us r 1 6 h16)
    (cut6_10_z_us r 1 0 h14)
    (cut6_8_z_10s r 1 h7)
    (cut6_1_z_8s r 1 h11)

theorem seed25369 (r : Model) : Yes (asgn r) (seeds 25369) :=
  moveClause r 25369 (sparseMask 0x47018f01a6041304d607cb0848087908ec09cd09d00b030ccb318732773279327d32ab341f34213451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_7_us r 0 h12)
    (cut0_8_7_10s r h5)
    (cut0_3_7_8s r h7)
    (cut0_7_z_us r 7 3 h14)
    (cut10_0_z_up r 0 7)
    (cut10_8_z_up r 0 10)
    (cut10_3_z_up r 0 8)
    (cut10_7_z_up r 0 3)
    (cut8_0_10_up r 7 h16)
    (cut8_10_z_up r 10 0 h20)
    (cut8_3_10_up r 8 h17)
    (cut8_7_10_up r 3 h18)
    (cut3_0_8_7s r h6)
    (cut3_10_8_us r 0 h9)
    (cut3_8_z_10s r 8 h8)
    (cut3_7_8_us r 3 h11)
    (cut7_0_z_us r 3 7 h15)
    (cut7_10_z_us r 3 0 h13)
    (cut7_8_z_10p r 3 h19)
    (cut7_3_z_8s r 3 h10)

theorem seed25370 (r : Model) : Yes (asgn r) (seeds 25370) :=
  moveClause r 25370 (sparseMask 0x6901a6020102c0051b05d808790985099109d00a4f0b250ccb30c330c53197319b31bf322332e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_8_z_10s r 1 h8)
    (cut0_4_z_8s r 1 h12)
    (cut0_1_z_us r 1 4 h15)
    (cut10_0_z_up r 0 1)
    (cut10_8_z_up r 0 10)
    (cut10_4_z_up r 0 8)
    (cut10_1_z_up r 0 4)
    (cut8_0_10_up r 1 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_4_10_up r 8 h19)
    (cut8_1_10_up r 4 h18)
    (cut4_0_8_us r 1 h11)
    (cut4_10_8_us r 0 h6)
    (cut4_8_z_10s r 8 h5)
    (cut4_1_8_us r 4 h9)
    (cut1_0_z_us r 4 1 h16)
    (cut1_10_z_us r 4 0 h13)
    (cut1_8_z_10s r 4 h7)
    (cut1_4_z_8s r 4 h10)

theorem seed25371 (r : Model) : Yes (asgn r) (seeds 25371) :=
  moveClause r 25371 (sparseMask 0xa301a6031503ce051b05d808790985099d09d009d10b330ccb30c330c53199319d31bf322532e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_8_z_10s r 2 h8)
    (cut0_4_z_8s r 2 h12)
    (cut0_2_z_us r 2 4 h15)
    (cut10_0_z_up r 0 2)
    (cut10_8_z_up r 0 10)
    (cut10_4_z_up r 0 8)
    (cut10_2_z_up r 0 4)
    (cut8_0_10_up r 2 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_4_10_up r 8 h19)
    (cut8_2_10_up r 4 h18)
    (cut4_0_8_us r 2 h11)
    (cut4_10_8_us r 0 h6)
    (cut4_8_z_10s r 8 h5)
    (cut4_2_8_us r 4 h9)
    (cut2_0_z_us r 4 2 h16)
    (cut2_10_z_us r 4 0 h13)
    (cut2_8_z_10s r 4 h7)
    (cut2_4_z_8s r 4 h10)

theorem seed25372 (r : Model) : Yes (asgn r) (seeds 25372) :=
  moveClause r 25372 (sparseMask 0x47018f01a6051b05d807cb0848087908ec09cd09d00b630ccb318732db32dd32e132ff342b342d3451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_7_us r 0 h12)
    (cut0_8_7_10s r h5)
    (cut0_4_7_8s r h7)
    (cut0_7_z_us r 7 4 h14)
    (cut10_0_z_up r 0 7)
    (cut10_8_z_up r 0 10)
    (cut10_4_z_up r 0 8)
    (cut10_7_z_up r 0 4)
    (cut8_0_10_up r 7 h16)
    (cut8_10_z_up r 10 0 h20)
    (cut8_4_10_up r 8 h17)
    (cut8_7_10_up r 4 h18)
    (cut4_0_8_7s r h6)
    (cut4_10_8_us r 0 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_0_z_us r 4 7 h15)
    (cut7_10_z_us r 4 0 h13)
    (cut7_8_z_10p r 4 h19)
    (cut7_4_z_8s r 4 h10)

theorem seed25373 (r : Model) : Yes (asgn r) (seeds 25373) :=
  moveClause r 25373 (sparseMask 0x5b01c0051b05d805ec0879091309d00b710ccb31f532df32e132ff346b346d34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7010 r) rfl
  let h7 := neg h (eq7009 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h11)
    (cut0_8_9_10s r h5)
    (cut0_4_9_8s r h7)
    (cut0_9_z_us r 9 4 h12)
    (cut10_0_z_up r 0 9)
    (cut10_8_z_up r 0 10)
    (cut10_4_z_up r 0 8)
    (cut10_9_z_up r 0 4)
    (cut8_0_10_9p r )
    (cut8_10_z_up r 10 0 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_0_8_9s r h6)
    (cut4_10_8_us r 0 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_0_z_up r 4 9 h13)
    (cut9_10_z_up r 4 0)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed25374 (r : Model) : Yes (asgn r) (seeds 25374) :=
  moveClause r 25374 (sparseMask 0x1a601df02c0061506be0879098509d00a4f0ccb306f307530f330fb310b319f31a331bf33733397353f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7115 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h16)
    (cut0_8_z_10s r 1 h8)
    (cut0_5_z_8s r 1 h13)
    (cut0_1_z_5s r 1 h15)
    (cut10_0_z_up r 0 1)
    (cut10_8_z_up r 0 10)
    (cut10_5_z_up r 0 8)
    (cut10_1_z_up r 0 5)
    (cut8_0_10_up r 1 h17)
    (cut8_10_z_up r 10 0 h20)
    (cut8_5_10_up r 8 h19)
    (cut8_1_10_up r 5 h18)
    (cut5_0_8_us r 1 h12)
    (cut5_10_8_us r 0 h7)
    (cut5_8_z_10s r 8 h6)
    (cut5_1_8_us r 5 h9)
    (cut1_0_5_us r 1 h14)
    (cut1_10_5_us r 0 h11)
    (cut1_8_5_10s r h5)
    (cut1_5_z_8s r 5 h10)

theorem seed25375 (r : Model) : Yes (asgn r) (seeds 25375) :=
  moveClause r 25375 (sparseMask 0x47018f01a6061506be07b10848087908ec09cd09d00ccb30eb31873369336b33733397343734393451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_7_us r 0 h12)
    (cut0_8_7_10s r h5)
    (cut0_5_7_8s r h7)
    (cut0_7_z_5s r 7 h13)
    (cut10_0_z_up r 0 7)
    (cut10_8_z_up r 0 10)
    (cut10_5_z_up r 0 8)
    (cut10_7_z_up r 0 5)
    (cut8_0_10_up r 7 h16)
    (cut8_10_z_up r 10 0 h20)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut5_0_8_7s r h6)
    (cut5_10_8_us r 0 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_7_8_us r 5 h11)
    (cut7_0_z_us r 5 7 h15)
    (cut7_10_z_us r 5 0 h14)
    (cut7_8_z_10p r 5 h19)
    (cut7_5_z_8s r 5 h10)

theorem seed25376 (r : Model) : Yes (asgn r) (seeds 25376) :=
  moveClause r 25376 (sparseMask 0x5b01c0061506be06d0087908fd09d00ccb30ff31f5336f337333973473347534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h11)
    (cut0_8_9_10s r h5)
    (cut0_5_9_8s r h7)
    (cut0_9_z_5s r 9 h12)
    (cut10_0_z_up r 0 9)
    (cut10_8_z_up r 0 10)
    (cut10_5_z_up r 0 8)
    (cut10_9_z_up r 0 5)
    (cut8_0_10_9p r )
    (cut8_10_z_up r 10 0 h16)
    (cut8_5_10_up r 8 h14)
    (cut8_9_10_up r 5)
    (cut5_0_8_9s r h6)
    (cut5_10_8_us r 0 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_9_8_us r 5 h10)
    (cut9_0_z_up r 5 9 h13)
    (cut9_10_z_up r 5 0)
    (cut9_8_z_10p r 5)
    (cut9_5_z_up r 5 8 h15)

theorem seed25377 (r : Model) : Yes (asgn r) (seeds 25377) :=
  moveClause r 25377 (sparseMask 0x1a6051505d807bb0848087908ec098509cc09d009fd0ccb30bf30c13171317931bf32d132db32dd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h14)
    (cut0_8_z_10s r 4 h9)
    (cut0_7_z_8s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut10_7_z_up r 0 8)
    (cut10_4_z_up r 0 7)
    (cut8_0_10_up r 4 h15)
    (cut8_10_z_up r 10 0 h20)
    (cut8_7_10_up r 8 h17)
    (cut8_4_10_up r 7 h16)
    (cut7_0_8_us r 4 h10)
    (cut7_10_8_up r 0 h19)
    (cut7_8_z_10p r 8 h18)
    (cut7_4_8_us r 7 h6)
    (cut4_0_7_us r 4 h12)
    (cut4_10_7_us r 0 h8)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed25378 (r : Model) : Yes (asgn r) (seeds 25378) :=
  moveClause r 25378 (sparseMask 0x5b018e01c007bb08480856087908ec0905096809cc09d00ccb317d31f5348334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7021 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := pos h (eq200 r) rfl
  let h10 := pos h (eq225 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_9_us r 0 h7)
    (cut0_8_9_10s r h5)
    (cut0_7_9_8s r h6)
    (cut0_9_z_7s r 9 h8)
    (cut10_0_z_up r 0 9)
    (cut10_8_z_up r 0 10)
    (cut10_7_z_up r 0 8)
    (cut10_9_z_up r 0 7)
    (cut8_0_10_9p r )
    (cut8_10_z_up r 10 0 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_0_8_9p r h9)
    (cut7_10_8_up r 0 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_0_z_up r 7 9 h10)
    (cut9_10_z_up r 7 0)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed25379 (r : Model) : Yes (asgn r) (seeds 25379) :=
  moveClause r 25379 (sparseMask 0x1a601c0041904ea08790909098509d009e90ccb30a330a931b931bf327b329538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h12)
    (cut0_8_z_10s r 3 h8)
    (cut0_9_z_8s r 3 h9)
    (cut0_3_z_9s r 3 h11)
    (cut10_0_z_up r 0 3)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_3_z_up r 0 9)
    (cut8_0_10_up r 3 h13)
    (cut8_10_z_up r 10 0 h16)
    (cut8_9_10_up r 8)
    (cut8_3_10_9p r )
    (cut9_0_z_up r 8 3 h14)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)
    (cut9_3_z_up r 8 9 h15)
    (cut3_0_9_us r 3 h10)
    (cut3_10_9_us r 0 h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h7)

theorem seed25380 (r : Model) : Yes (asgn r) (seeds 25380) :=
  moveClause r 25380 (sparseMask 0x1a601c0052105ec08790909098509d009fd0ccb30c730c931b931bf32df32f138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 4 0 h12)
    (cut0_8_z_10s r 4 h8)
    (cut0_9_z_8s r 4 h9)
    (cut0_4_z_9s r 4 h11)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_4_z_up r 0 9)
    (cut8_0_10_up r 4 h13)
    (cut8_10_z_up r 10 0 h16)
    (cut8_9_10_up r 8)
    (cut8_4_10_9p r )
    (cut9_0_z_up r 8 4 h14)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)
    (cut9_4_z_up r 8 9 h15)
    (cut4_0_9_us r 4 h10)
    (cut4_10_9_us r 0 h6)
    (cut4_8_9_10s r h5)
    (cut4_9_z_8s r 9 h7)

theorem seed25381 (r : Model) : Yes (asgn r) (seeds 25381) :=
  moveClause r 25381 (sparseMask 0x3301a601c0061b06d00879090909d00ccb30fd31053109336f33713381338738ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6892 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_5_us r 0 h10)
    (cut0_8_5_10s r h8)
    (cut0_9_5_8s r h7)
    (cut0_5_z_9s r 5 h12)
    (cut10_0_z_up r 0 5)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_5_z_up r 0 9)
    (cut8_0_10_up r 5 h13)
    (cut8_10_z_up r 10 0 h16)
    (cut8_9_10_up r 8)
    (cut8_5_10_9p r )
    (cut9_0_z_up r 8 5 h14)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)
    (cut9_5_z_up r 8 9 h15)
    (cut5_0_9_us r 5 h11)
    (cut5_10_9_us r 0 h6)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h9)

theorem seed25382 (r : Model) : Yes (asgn r) (seeds 25382) :=
  moveClause r 25382 (sparseMask 0x3d01a601c006f9079e087908de090909d00ccb313d3145314933f133f333fd3403) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6957 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6608 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := pos h (eq212 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h9)
    (cut0_8_6_10s r h7)
    (cut0_9_6_8s r h6)
    (cut0_6_z_9s r 6 h11)
    (cut10_0_z_up r 0 6)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_6_z_up r 0 9)
    (cut8_0_10_up r 6 h12)
    (cut8_10_z_up r 10 0 h16)
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut9_0_z_up r 8 6 h13)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h14)
    (cut6_0_9_us r 6 h10)
    (cut6_10_9_us r 0 h5)
    (cut6_8_9_10p r h15)
    (cut6_9_z_8s r 9 h8)

theorem seed25383 (r : Model) : Yes (asgn r) (seeds 25383) :=
  moveClause r 25383 (sparseMask 0x4701a601c007c1085608790909096809ca09d00ccb317b3183318734513453) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6996 r) rfl
  let h7 := neg h (eq6639 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := pos h (eq212 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_7_us r 0 h7)
    (cut0_8_7_10s r h6)
    (cut0_9_7_8s r h5)
    (cut0_7_z_9s r 7 h9)
    (cut10_0_z_up r 0 7)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut10_7_z_up r 0 9)
    (cut8_0_10_up r 7 h10)
    (cut8_10_z_up r 10 0 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_0_z_up r 8 7 h11)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_0_9_us r 7 h8)
    (cut7_10_9_up r 0 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed25384 (r : Model) : Yes (asgn r) (seeds 25384) :=
  moveClause r 25384 (sparseMask 0x690201030b090f098509910a4f0a5f0ccb30a130a731f331f932273229327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 9 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_9_z_10s r 1 h10)
    (cut0_2_z_9s r 1 h12)
    (cut0_1_z_us r 1 2 h15)
    (cut10_0_z_up r 0 1)
    (cut10_9_z_up r 0 10)
    (cut10_2_z_up r 0 9)
    (cut10_1_z_up r 0 2)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)
    (cut9_2_10_up r 9)
    (cut9_1_10_up r 2)
    (cut2_0_9_us r 1 h11)
    (cut2_10_9_us r 0 h9)
    (cut2_9_z_10s r 9 h7)
    (cut2_1_9_us r 2 h5)
    (cut1_0_z_us r 2 1 h16)
    (cut1_10_z_us r 2 0 h13)
    (cut1_9_z_10s r 2 h8)
    (cut1_2_z_9s r 2 h6)

theorem seed25385 (r : Model) : Yes (asgn r) (seeds 25385) :=
  moveClause r 25385 (sparseMask 0x5101ab030b03d0087d090f09d00aa90ccb31c131f131f93229345b345d3487) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7023 r) rfl
  let h6 := neg h (eq7002 r) rfl
  let h7 := neg h (eq7001 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 10 9 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_8_us r 0 h11)
    (cut0_9_8_10s r h5)
    (cut0_2_8_9s r h7)
    (cut0_8_z_us r 8 2 h12)
    (cut10_0_z_up r 0 8)
    (cut10_9_z_up r 0 10)
    (cut10_2_z_up r 0 9)
    (cut10_8_z_up r 0 2)
    (cut9_0_10_up r 8)
    (cut9_10_z_up r 10 0)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut2_0_9_8s r h6)
    (cut2_10_9_us r 0 h9)
    (cut2_9_z_10s r 9 h8)
    (cut2_8_9_us r 2 h10)
    (cut8_0_z_us r 2 8 h13)
    (cut8_10_z_up r 2 0 h15)
    (cut8_9_z_10p r 2)
    (cut8_2_z_9p r 2 h14)

theorem seed25386 (r : Model) : Yes (asgn r) (seeds 25386) :=
  moveClause r 25386 (sparseMask 0x6902010521090f098509910a4f0b250ccb30c730c931cf31d331f3322732f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  fiveTest r.q 0 10 9 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 1 0 h14)
    (cut0_9_z_10s r 1 h8)
    (cut0_4_z_9s r 1 h12)
    (cut0_1_z_us r 1 4 h15)
    (cut10_0_z_up r 0 1)
    (cut10_9_z_up r 0 10)
    (cut10_4_z_up r 0 9)
    (cut10_1_z_up r 0 4)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)
    (cut9_4_10_up r 9)
    (cut9_1_10_up r 4)
    (cut4_0_9_us r 1 h11)
    (cut4_10_9_us r 0 h6)
    (cut4_9_z_10s r 9 h5)
    (cut4_1_9_us r 4 h9)
    (cut1_0_z_us r 4 1 h16)
    (cut1_10_z_us r 4 0 h13)
    (cut1_9_z_10s r 4 h7)
    (cut1_4_z_9s r 4 h10)

theorem seed25387 (r : Model) : Yes (asgn r) (seeds 25387) :=
  moveClause r 25387 (sparseMask 0xa303150521090f0985099d09d10b330ccb30c730c931d131d531f3322932f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  fiveTest r.q 0 10 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 2 0 h14)
    (cut0_9_z_10s r 2 h8)
    (cut0_4_z_9s r 2 h12)
    (cut0_2_z_us r 2 4 h15)
    (cut10_0_z_up r 0 2)
    (cut10_9_z_up r 0 10)
    (cut10_4_z_up r 0 9)
    (cut10_2_z_up r 0 4)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut9_4_10_up r 9)
    (cut9_2_10_up r 4)
    (cut4_0_9_us r 2 h11)
    (cut4_10_9_us r 0 h6)
    (cut4_9_z_10s r 9 h5)
    (cut4_2_9_us r 4 h9)
    (cut2_0_z_us r 4 2 h16)
    (cut2_10_z_us r 4 0 h13)
    (cut2_9_z_10s r 4 h7)
    (cut2_4_z_9s r 4 h10)

theorem seed25388 (r : Model) : Yes (asgn r) (seeds 25388) :=
  moveClause r 25388 (sparseMask 0xdd04230521090f098509a909e90b410ccb30c730c931f33283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  fiveTest r.q 0 10 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_z_us r 3 0 h14)
    (cut0_9_z_10s r 3 h10)
    (cut0_4_z_9s r 3 h12)
    (cut0_3_z_us r 3 4 h15)
    (cut10_0_z_up r 0 3)
    (cut10_9_z_up r 0 10)
    (cut10_4_z_up r 0 9)
    (cut10_3_z_up r 0 4)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)
    (cut9_4_10_up r 9)
    (cut9_3_10_up r 4)
    (cut4_0_9_us r 3 h11)
    (cut4_10_9_us r 0 h6)
    (cut4_9_z_10s r 9 h5)
    (cut4_3_9_us r 4 h8)
    (cut3_0_z_us r 4 3 h16)
    (cut3_10_z_us r 4 0 h13)
    (cut3_9_z_10s r 4 h7)
    (cut3_4_z_9s r 4 h9)

theorem seed25389 (r : Model) : Yes (asgn r) (seeds 25389) :=
  moveClause r 25389 (sparseMask 0x47018f061b07b1090f096609cd0ccb30eb3187337d337f3387339b343b343d3455) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 10 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_10_7_us r 0 h12)
    (cut0_9_7_10s r h5)
    (cut0_5_7_9s r h7)
    (cut0_7_z_5s r 7 h13)
    (cut10_0_z_up r 0 7)
    (cut10_9_z_up r 0 10)
    (cut10_5_z_up r 0 9)
    (cut10_7_z_up r 0 5)
    (cut9_0_10_up r 7)
    (cut9_10_z_up r 10 0)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut5_0_9_7s r h6)
    (cut5_10_9_us r 0 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_7_9_us r 5 h11)
    (cut7_0_z_us r 5 7 h15)
    (cut7_10_z_us r 5 0 h14)
    (cut7_9_z_10p r 5 h16)
    (cut7_5_z_9s r 5 h10)

theorem seed25390 (r : Model) : Yes (asgn r) (seeds 25390) :=
  moveClause r 25390 (sparseMask 0x3d06ed07c1090f095e096609ca0ccb312931313149318333e133e733f933fb3401) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6956 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6940 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 0 10 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_10_6_us r 0 h11)
    (cut0_9_6_10s r h5)
    (cut0_7_6_9s r h9)
    (cut0_6_z_7s r 6 h13)
    (cut10_0_z_up r 0 6)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut10_6_z_up r 0 7)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut7_0_9_us r 6 h10)
    (cut7_10_9_up r 0 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h6)
    (cut6_0_7_us r 6 h12)
    (cut6_10_7_us r 0 h8)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h7)

theorem seed25391 (r : Model) : Yes (asgn r) (seeds 25391) :=
  moveClause r 25391 (sparseMask 0x2230245028103310353038f043f045b049705090599063d0655066d068509e30a6d0aed0b2530d730d930db30dd322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6553 r) rfl
  let h9 := neg h (eq6552 r) rfl
  let h10 := neg h (eq6551 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq800 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 3 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h21)
    (cut1_3_z_us r 4 2 h18)
    (cut1_5_z_us r 4 3 h14)
    (cut1_4_z_5s r 4 h10)
    (cut2_1_z_us r 1 4 h24)
    (cut2_3_z_us r 1 2 h17)
    (cut2_5_z_us r 1 3 h13)
    (cut2_4_z_5s r 1 h9)
    (cut3_1_z_us r 2 4 h23)
    (cut3_2_z_us r 2 1 h20)
    (cut3_5_z_us r 2 3 h12)
    (cut3_4_z_5s r 2 h6)
    (cut5_1_z_us r 3 4 h22)
    (cut5_2_z_us r 3 1 h19)
    (cut5_3_z_us r 3 2 h16)
    (cut5_4_z_us r 3 5 h15)
    (cut4_1_5_us r 4 h8)
    (cut4_2_5_us r 1 h7)
    (cut4_3_5_us r 2 h5)
    (cut4_5_z_us r 5 3 h11)

theorem seed25392 (r : Model) : Yes (asgn r) (seeds 25392) :=
  moveClause r 25392 (sparseMask 0x1e502990353038f03a7045b049704af0655066d069b06e7076f09e30a6d0aed30e330e531113115312131253233323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6557 r) rfl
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
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_6_us r 1 h6)
    (cut1_3_6_us r 2 h11)
    (cut1_5_6_us r 3 h9)
    (cut1_6_z_5s r 6 h13)
    (cut2_1_z_6s r 1 h5)
    (cut2_3_z_us r 1 2 h20)
    (cut2_5_z_us r 1 3 h17)
    (cut2_6_z_5s r 1 h12)
    (cut3_1_z_6s r 2 h10)
    (cut3_2_z_us r 2 1 h23)
    (cut3_5_z_us r 2 3 h16)
    (cut3_6_z_5s r 2 h7)
    (cut5_1_z_6s r 3 h8)
    (cut5_2_z_us r 3 1 h22)
    (cut5_3_z_us r 3 2 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut6_1_z_us r 5 6 h24)
    (cut6_2_z_us r 5 1 h21)
    (cut6_3_z_us r 5 2 h18)
    (cut6_5_z_us r 5 3 h15)

theorem seed25393 (r : Model) : Yes (asgn r) (seeds 25393) :=
  moveClause r 25393 (sparseMask 0x223024502c30331035303d1043f045b04d9051b05db088f08a108b308c509e30a6d0b0b0b2531973199319b319d326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6650 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6648 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h21)
    (cut1_3_z_us r 4 2 h18)
    (cut1_8_z_us r 4 3 h14)
    (cut1_4_z_8s r 4 h10)
    (cut2_1_z_us r 1 4 h24)
    (cut2_3_z_us r 1 2 h17)
    (cut2_8_z_us r 1 3 h13)
    (cut2_4_z_8s r 1 h9)
    (cut3_1_z_us r 2 4 h23)
    (cut3_2_z_us r 2 1 h20)
    (cut3_8_z_us r 2 3 h12)
    (cut3_4_z_8s r 2 h6)
    (cut8_1_z_us r 3 4 h22)
    (cut8_2_z_us r 3 1 h19)
    (cut8_3_z_us r 3 2 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut4_1_8_us r 4 h8)
    (cut4_2_8_us r 1 h7)
    (cut4_3_8_us r 2 h5)
    (cut4_8_z_us r 8 3 h11)

theorem seed25394 (r : Model) : Yes (asgn r) (seeds 25394) :=
  moveClause r 25394 (sparseMask 0x1f702c202d4035303d103e2045b04d904ea08a108b308f60909096e09e30a6d0b0b31bb31bd31c731cb31ef327b327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq427 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 3 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h6)
    (cut1_3_9_us r 2 h10)
    (cut1_8_9_us r 3 h8)
    (cut1_9_z_8s r 9 h12)
    (cut2_1_z_9s r 1 h5)
    (cut2_3_z_us r 1 2 h16)
    (cut2_8_z_us r 1 3 h14)
    (cut2_9_z_8s r 1 h11)
    (cut3_1_z_9s r 2 h9)
    (cut3_2_z_us r 2 1 h18)
    (cut3_8_z_us r 2 3 h13)
    (cut3_9_z_8s r 2 h7)
    (cut8_1_z_9p r 3 h19)
    (cut8_2_z_us r 3 1 h17)
    (cut8_3_z_us r 3 2 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_2_z_up r 8 1 h21)
    (cut9_3_z_up r 8 2 h22)
    (cut9_8_z_up r 8 3 h23)

theorem seed25395 (r : Model) : Yes (asgn r) (seeds 25395) :=
  moveClause r 25395 (sparseMask 0x1fd02c0035303d1045b04d908a108b3097d09d009e30a6d0b0b31c331c531fb31ff3223327d32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq427 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h6)
    (cut1_3_10_us r 2 h10)
    (cut1_8_10_us r 3 h8)
    (cut1_10_z_8s r 10 h12)
    (cut2_1_z_10s r 1 h5)
    (cut2_3_z_us r 1 2 h16)
    (cut2_8_z_us r 1 3 h14)
    (cut2_10_z_8s r 1 h11)
    (cut3_1_z_10s r 2 h9)
    (cut3_2_z_us r 2 1 h18)
    (cut3_8_z_us r 2 3 h13)
    (cut3_10_z_8s r 2 h7)
    (cut8_1_z_10p r 3 h19)
    (cut8_2_z_us r 3 1 h17)
    (cut8_3_z_us r 3 2 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)

theorem seed25396 (r : Model) : Yes (asgn r) (seeds 25396) :=
  moveClause r 25396 (sparseMask 0x1df02d4035303e2045b04ea061b06d0092f093d095709e30a6d0b1130cf30d3310131d731d931db31dd322b322d32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h8)
    (cut1_3_5_us r 2 h15)
    (cut1_9_5_us r 3 h13)
    (cut1_5_z_9s r 5 h12)
    (cut2_1_z_5s r 1 h7)
    (cut2_3_z_us r 1 2 h19)
    (cut2_9_z_us r 1 3 h18)
    (cut2_5_z_9s r 1 h11)
    (cut3_1_z_5s r 2 h14)
    (cut3_2_z_us r 2 1 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_5_z_9s r 2 h6)
    (cut9_1_z_up r 3 5 h21)
    (cut9_2_z_up r 3 1 h22)
    (cut9_3_z_up r 3 2 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut5_1_9_us r 5 h10)
    (cut5_2_9_us r 1 h9)
    (cut5_3_9_us r 2 h5)
    (cut5_9_z_us r 9 3 h16)

theorem seed25397 (r : Model) : Yes (asgn r) (seeds 25397) :=
  moveClause r 25397 (sparseMask 0x1fd035303e2045b04ea092f093d098109e30a6d0b1131f731f931fb31ff3227329532973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 2 3 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h6)
    (cut1_3_10_us r 2 h10)
    (cut1_9_10_us r 3 h8)
    (cut1_10_z_9s r 10 h12)
    (cut2_1_z_10s r 1 h5)
    (cut2_3_z_us r 1 2 h15)
    (cut2_9_z_us r 1 3 h14)
    (cut2_10_z_9s r 1 h11)
    (cut3_1_z_10s r 2 h9)
    (cut3_2_z_us r 2 1 h16)
    (cut3_9_z_us r 2 3 h13)
    (cut3_10_z_9s r 2 h7)
    (cut9_1_z_10p r 3)
    (cut9_2_z_up r 3 1 h17)
    (cut9_3_z_up r 3 2 h18)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_2_z_up r 9 1)
    (cut10_3_z_up r 9 2)
    (cut10_9_z_up r 9 3)

theorem seed25398 (r : Model) : Yes (asgn r) (seeds 25398) :=
  moveClause r 25398 (sparseMask 0x1df0353045b0621099d09a909bf09e30a6d0b1530cf30d3310b320b320d320f3211322b322d329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 2 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h8)
    (cut1_3_5_us r 2 h15)
    (cut1_10_5_us r 3 h13)
    (cut1_5_z_10s r 5 h12)
    (cut2_1_z_5s r 1 h7)
    (cut2_3_z_us r 1 2 h19)
    (cut2_10_z_us r 1 3 h18)
    (cut2_5_z_10s r 1 h11)
    (cut3_1_z_5s r 2 h14)
    (cut3_2_z_us r 2 1 h20)
    (cut3_10_z_us r 2 3 h17)
    (cut3_5_z_10s r 2 h6)
    (cut10_1_z_up r 3 5)
    (cut10_2_z_up r 3 1)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut5_1_10_us r 5 h10)
    (cut5_2_10_us r 1 h9)
    (cut5_3_10_us r 2 h5)
    (cut5_10_z_us r 10 3 h16)

theorem seed25399 (r : Model) : Yes (asgn r) (seeds 25399) :=
  moveClause r 25399 (sparseMask 0x1e50353045b06ff099d09a909c709e30a6d0b1531113115314b3213321532173219323d323f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 2 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h8)
    (cut1_3_6_us r 2 h15)
    (cut1_10_6_us r 3 h13)
    (cut1_6_z_10s r 6 h12)
    (cut2_1_z_6s r 1 h7)
    (cut2_3_z_us r 1 2 h19)
    (cut2_10_z_us r 1 3 h18)
    (cut2_6_z_10s r 1 h11)
    (cut3_1_z_6s r 2 h14)
    (cut3_2_z_us r 2 1 h20)
    (cut3_10_z_us r 2 3 h17)
    (cut3_6_z_10s r 2 h6)
    (cut10_1_z_up r 3 6)
    (cut10_2_z_up r 3 1)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut6_1_10_us r 6 h10)
    (cut6_2_10_us r 1 h9)
    (cut6_3_10_us r 2 h5)
    (cut6_10_z_us r 10 3 h16)

theorem seed25400 (r : Model) : Yes (asgn r) (seeds 25400) :=
  moveClause r 25400 (sparseMask 0x1df028103530375038f045b047d04970563057f0599063d0655066d068509e30a7d0aed0b4130cf30d330d730db322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6553 r) rfl
  let h8 := neg h (eq6551 r) rfl
  let h9 := neg h (eq6549 r) rfl
  let h10 := neg h (eq6547 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq800 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 2 4 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_5_us r 1 h6)
    (cut1_4_5_us r 2 h8)
    (cut1_3_5_us r 4 h10)
    (cut1_5_z_us r 5 3 h14)
    (cut2_1_z_5s r 1 h5)
    (cut2_4_z_us r 1 2 h17)
    (cut2_3_z_us r 1 4 h20)
    (cut2_5_z_us r 1 3 h13)
    (cut4_1_z_5s r 2 h7)
    (cut4_2_z_us r 2 1 h22)
    (cut4_3_z_us r 2 4 h19)
    (cut4_5_z_us r 2 3 h11)
    (cut3_1_z_5s r 4 h9)
    (cut3_2_z_us r 4 1 h23)
    (cut3_4_z_us r 4 2 h16)
    (cut3_5_z_us r 4 3 h12)
    (cut5_1_z_us r 3 5 h24)
    (cut5_2_z_us r 3 1 h21)
    (cut5_4_z_us r 3 2 h15)
    (cut5_3_z_us r 3 4 h18)

theorem seed25401 (r : Model) : Yes (asgn r) (seeds 25401) :=
  moveClause r 25401 (sparseMask 0x1f702d40353037503e2045b047d04ea0563057f05ec0921092f093d094b09e30a7d0b110b4131c731cb31cf31d3327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 2 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h6)
    (cut1_4_9_us r 2 h8)
    (cut1_3_9_us r 4 h10)
    (cut1_9_z_us r 9 3 h14)
    (cut2_1_z_9s r 1 h5)
    (cut2_4_z_us r 1 2 h16)
    (cut2_3_z_us r 1 4 h18)
    (cut2_9_z_us r 1 3 h13)
    (cut4_1_z_9s r 2 h7)
    (cut4_2_z_us r 2 1 h19)
    (cut4_3_z_us r 2 4 h17)
    (cut4_9_z_us r 2 3 h11)
    (cut3_1_z_9s r 4 h9)
    (cut3_2_z_us r 4 1 h20)
    (cut3_4_z_us r 4 2 h15)
    (cut3_9_z_us r 4 3 h12)
    (cut9_1_z_up r 3 9 h21)
    (cut9_2_z_up r 3 1 h22)
    (cut9_4_z_up r 3 2 h24)
    (cut9_3_z_up r 3 4 h23)

theorem seed25402 (r : Model) : Yes (asgn r) (seeds 25402) :=
  moveClause r 25402 (sparseMask 0x2230267028103310375038f04010497054705630599063d0655066d068509e30a7d0ac30b4d30cf30d130d330d5322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6550 r) rfl
  let h8 := neg h (eq6549 r) rfl
  let h9 := neg h (eq6548 r) rfl
  let h10 := neg h (eq6547 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq800 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 4 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h21)
    (cut1_4_z_us r 3 2 h17)
    (cut1_5_z_us r 3 4 h14)
    (cut1_3_z_5s r 3 h10)
    (cut2_1_z_us r 1 3 h24)
    (cut2_4_z_us r 1 2 h16)
    (cut2_5_z_us r 1 4 h13)
    (cut2_3_z_5s r 1 h9)
    (cut4_1_z_us r 2 3 h23)
    (cut4_2_z_us r 2 1 h20)
    (cut4_5_z_us r 2 4 h11)
    (cut4_3_z_5s r 2 h5)
    (cut5_1_z_us r 4 3 h22)
    (cut5_2_z_us r 4 1 h19)
    (cut5_4_z_us r 4 2 h15)
    (cut5_3_z_us r 4 5 h18)
    (cut3_1_5_us r 3 h8)
    (cut3_2_5_us r 1 h7)
    (cut3_4_5_us r 2 h6)
    (cut3_5_z_us r 5 4 h12)

theorem seed25403 (r : Model) : Yes (asgn r) (seeds 25403) :=
  moveClause r 25403 (sparseMask 0x1f702d40375038f03e20563059905ec0655068506d008fd095709e30a7d0b4d3101310331cf31d331d731db327f328132b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h11)
    (cut1_5_9_us r 4 h9)
    (cut1_9_z_5s r 9 h13)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_5_z_us r 1 4 h16)
    (cut2_9_z_5s r 1 h12)
    (cut4_1_z_9s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_5_z_us r 2 4 h15)
    (cut4_9_z_5s r 2 h5)
    (cut5_1_z_9s r 4 h8)
    (cut5_2_z_us r 4 1 h19)
    (cut5_4_z_us r 4 2 h17)
    (cut5_9_z_us r 4 5 h14)
    (cut9_1_z_up r 5 9 h21)
    (cut9_2_z_up r 5 1 h22)
    (cut9_4_z_up r 5 2 h23)
    (cut9_5_z_up r 5 4 h24)

theorem seed25404 (r : Model) : Yes (asgn r) (seeds 25404) :=
  moveClause r 25404 (sparseMask 0x1fd0375038f0563059906550685097109bf09e30a7d0b4d310b310d32033207320b320f3297329932b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_4_10_us r 2 h11)
    (cut1_5_10_us r 4 h9)
    (cut1_10_z_5s r 10 h13)
    (cut2_1_z_10s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_5_z_us r 1 4 h16)
    (cut2_10_z_5s r 1 h12)
    (cut4_1_z_10s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_5_z_us r 2 4 h15)
    (cut4_10_z_5s r 2 h5)
    (cut5_1_z_10s r 4 h8)
    (cut5_2_z_us r 4 1 h19)
    (cut5_4_z_us r 4 2 h17)
    (cut5_10_z_us r 4 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_4_z_up r 5 2)
    (cut10_5_z_up r 5 4)

theorem seed25405 (r : Model) : Yes (asgn r) (seeds 25405) :=
  moveClause r 25405 (sparseMask 0x1df0299037503a7056305b10609069b072f075b076f09e30a7d0b5930d730db30e33121312331253127322b322d32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6591 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6588 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h8)
    (cut1_4_5_us r 2 h15)
    (cut1_6_5_us r 4 h13)
    (cut1_5_z_6s r 5 h12)
    (cut2_1_z_5s r 1 h7)
    (cut2_4_z_us r 1 2 h21)
    (cut2_6_z_us r 1 4 h18)
    (cut2_5_z_6s r 1 h11)
    (cut4_1_z_5s r 2 h14)
    (cut4_2_z_us r 2 1 h23)
    (cut4_6_z_us r 2 4 h17)
    (cut4_5_z_6s r 2 h6)
    (cut6_1_z_us r 4 5 h24)
    (cut6_2_z_us r 4 1 h22)
    (cut6_4_z_us r 4 2 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut5_1_6_us r 5 h10)
    (cut5_2_6_us r 1 h9)
    (cut5_4_6_us r 2 h5)
    (cut5_6_z_us r 6 4 h16)

theorem seed25406 (r : Model) : Yes (asgn r) (seeds 25406) :=
  moveClause r 25406 (sparseMask 0x1f702d4037503a703e2056305b105ec072f075b079e0901096109e30a7d0b593141314331cf31d331df31e3327f328132c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6796 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h11)
    (cut1_6_9_us r 4 h9)
    (cut1_9_z_6s r 9 h13)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_6_z_us r 1 4 h16)
    (cut2_9_z_6s r 1 h12)
    (cut4_1_z_9s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_6_z_us r 2 4 h15)
    (cut4_9_z_6s r 2 h5)
    (cut6_1_z_9s r 4 h8)
    (cut6_2_z_us r 4 1 h19)
    (cut6_4_z_us r 4 2 h17)
    (cut6_9_z_us r 4 6 h14)
    (cut9_1_z_up r 6 9 h21)
    (cut9_2_z_up r 6 1 h22)
    (cut9_4_z_up r 6 2 h23)
    (cut9_6_z_up r 6 4 h24)

theorem seed25407 (r : Model) : Yes (asgn r) (seeds 25407) :=
  moveClause r 25407 (sparseMask 0x1fd037503a7056305b1072f075b097509c709e30a7d0b59314b314d32033207321332173297329932c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6797 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_4_10_us r 2 h11)
    (cut1_6_10_us r 4 h9)
    (cut1_10_z_6s r 10 h13)
    (cut2_1_z_10s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_6_z_us r 1 4 h16)
    (cut2_10_z_6s r 1 h12)
    (cut4_1_z_10s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_6_z_us r 2 4 h15)
    (cut4_10_z_6s r 2 h5)
    (cut6_1_z_10s r 4 h8)
    (cut6_2_z_us r 4 1 h19)
    (cut6_4_z_us r 4 2 h17)
    (cut6_10_z_us r 4 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)

theorem seed25408 (r : Model) : Yes (asgn r) (seeds 25408) :=
  moveClause r 25408 (sparseMask 0x1f702d4037503bd03e2056305c705ec07f3081b08560905096909e30a7d0b63317f318131cf31d331e731eb327f328132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 2 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h11)
    (cut1_7_9_us r 4 h9)
    (cut1_9_z_7s r 9 h13)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_7_z_us r 1 4 h16)
    (cut2_9_z_7s r 1 h12)
    (cut4_1_z_9s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_7_z_us r 2 4 h15)
    (cut4_9_z_7s r 2 h5)
    (cut7_1_z_9s r 4 h8)
    (cut7_2_z_us r 4 1 h19)
    (cut7_4_z_us r 4 2 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut9_1_z_up r 7 9 h21)
    (cut9_2_z_up r 7 1 h22)
    (cut9_4_z_up r 7 2 h23)
    (cut9_7_z_up r 7 4 h24)

theorem seed25409 (r : Model) : Yes (asgn r) (seeds 25409) :=
  moveClause r 25409 (sparseMask 0x1fd037503bd056305c707f3081b097909cd09e30a7d0b633189318b32033207321b321f3297329932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_4_10_us r 2 h11)
    (cut1_7_10_us r 4 h9)
    (cut1_10_z_7s r 10 h13)
    (cut2_1_z_10s r 1 h6)
    (cut2_4_z_us r 1 2 h18)
    (cut2_7_z_us r 1 4 h16)
    (cut2_10_z_7s r 1 h12)
    (cut4_1_z_10s r 2 h10)
    (cut4_2_z_us r 2 1 h20)
    (cut4_7_z_us r 2 4 h15)
    (cut4_10_z_7s r 2 h5)
    (cut7_1_z_10s r 4 h8)
    (cut7_2_z_us r 4 1 h19)
    (cut7_4_z_us r 4 2 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)

theorem seed25410 (r : Model) : Yes (asgn r) (seeds 25410) :=
  moveClause r 25410 (sparseMask 0x1f702c202d4037503d103e2056305db05ec08a108c508f60909096e09e30a7d0b6b31bb31bd31cf31d331ef327f328132df) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h10)
    (cut1_8_9_us r 4 h8)
    (cut1_9_z_8s r 9 h12)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h16)
    (cut2_8_z_us r 1 4 h14)
    (cut2_9_z_8s r 1 h11)
    (cut4_1_z_9s r 2 h9)
    (cut4_2_z_us r 2 1 h18)
    (cut4_8_z_us r 2 4 h13)
    (cut4_9_z_8s r 2 h5)
    (cut8_1_z_9p r 4 h19)
    (cut8_2_z_us r 4 1 h17)
    (cut8_4_z_us r 4 2 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_2_z_up r 8 1 h21)
    (cut9_4_z_up r 8 2 h22)
    (cut9_8_z_up r 8 4 h23)

theorem seed25411 (r : Model) : Yes (asgn r) (seeds 25411) :=
  moveClause r 25411 (sparseMask 0x1fd02c0037503d1056305db08a108c5097d09d009e30a7d0b6b31c331c53203320732233297329932e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_4_10_us r 2 h10)
    (cut1_8_10_us r 4 h8)
    (cut1_10_z_8s r 10 h12)
    (cut2_1_z_10s r 1 h6)
    (cut2_4_z_us r 1 2 h16)
    (cut2_8_z_us r 1 4 h14)
    (cut2_10_z_8s r 1 h11)
    (cut4_1_z_10s r 2 h9)
    (cut4_2_z_us r 2 1 h18)
    (cut4_8_z_us r 2 4 h13)
    (cut4_10_z_8s r 2 h5)
    (cut8_1_z_10p r 4 h19)
    (cut8_2_z_us r 4 1 h17)
    (cut8_4_z_us r 4 2 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)

theorem seed25412 (r : Model) : Yes (asgn r) (seeds 25412) :=
  moveClause r 25412 (sparseMask 0x223026702d40331037503e2041904ea0547056305ec0921092f093d094b09e30a7d0ac30b7131c731c931cb31cd32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 2 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h18)
    (cut1_4_z_us r 3 2 h16)
    (cut1_9_z_us r 3 4 h14)
    (cut1_3_z_9s r 3 h10)
    (cut2_1_z_us r 1 3 h20)
    (cut2_4_z_us r 1 2 h15)
    (cut2_9_z_us r 1 4 h13)
    (cut2_3_z_9s r 1 h9)
    (cut4_1_z_us r 2 3 h19)
    (cut4_2_z_us r 2 1 h17)
    (cut4_9_z_us r 2 4 h11)
    (cut4_3_z_9s r 2 h5)
    (cut9_1_z_up r 4 3 h21)
    (cut9_2_z_up r 4 1 h22)
    (cut9_4_z_up r 4 2 h24)
    (cut9_3_z_up r 4 9 h23)
    (cut3_1_9_us r 3 h8)
    (cut3_2_9_us r 1 h7)
    (cut3_4_9_us r 2 h6)
    (cut3_9_z_us r 9 4 h12)

theorem seed25413 (r : Model) : Yes (asgn r) (seeds 25413) :=
  moveClause r 25413 (sparseMask 0x1df02d4037503e2056305ec061b06d0092f094b095709e30a7d0b7130d730db310131d731d931db31dd322b322d32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h8)
    (cut1_4_5_us r 2 h15)
    (cut1_9_5_us r 4 h13)
    (cut1_5_z_9s r 5 h12)
    (cut2_1_z_5s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_9_z_us r 1 4 h18)
    (cut2_5_z_9s r 1 h11)
    (cut4_1_z_5s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_5_z_9s r 2 h6)
    (cut9_1_z_up r 4 5 h21)
    (cut9_2_z_up r 4 1 h22)
    (cut9_4_z_up r 4 2 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut5_1_9_us r 5 h10)
    (cut5_2_9_us r 1 h9)
    (cut5_4_9_us r 2 h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed25414 (r : Model) : Yes (asgn r) (seeds 25414) :=
  moveClause r 25414 (sparseMask 0x1eb02d4037503e2056305ec07c10856092f094b096909e30a7d0b713159315d317f31e731e931eb31ed3251325332eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 2 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h8)
    (cut1_4_7_us r 2 h15)
    (cut1_9_7_us r 4 h13)
    (cut1_7_z_9s r 7 h12)
    (cut2_1_z_7s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_9_z_us r 1 4 h18)
    (cut2_7_z_9s r 1 h11)
    (cut4_1_z_7s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_7_z_9s r 2 h6)
    (cut9_1_z_up r 4 7 h21)
    (cut9_2_z_up r 4 1 h22)
    (cut9_4_z_up r 4 2 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut7_1_9_us r 7 h10)
    (cut7_2_9_us r 1 h9)
    (cut7_4_9_us r 2 h5)
    (cut7_9_z_us r 9 4 h16)

theorem seed25415 (r : Model) : Yes (asgn r) (seeds 25415) :=
  moveClause r 25415 (sparseMask 0x1f102c202d4037503d003e2056305da05ec087308f6092f094b096e09e30a7d0b713197319b31bb31ef31f13267326932ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTest r.q 1 2 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_8_us r 1 h7)
    (cut1_4_8_us r 2 h12)
    (cut1_9_8_us r 4 h10)
    (cut1_8_z_9s r 8 h9)
    (cut2_1_z_8s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_9_z_us r 1 4 h14)
    (cut2_8_z_9s r 1 h8)
    (cut4_1_z_8s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut4_8_z_9s r 2 h5)
    (cut9_1_z_up r 4 8 h18)
    (cut9_2_z_up r 4 1 h20)
    (cut9_4_z_up r 4 2 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_2_9_up r 1 h19)
    (cut8_4_9_up r 2 h21)
    (cut8_9_z_up r 9 4 h24)

theorem seed25416 (r : Model) : Yes (asgn r) (seeds 25416) :=
  moveClause r 25416 (sparseMask 0x1fd037503e2056305ec092f094b098109e30a7d0b7131f731f93203320732273297329932f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 2 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_4_10_us r 2 h10)
    (cut1_9_10_us r 4 h8)
    (cut1_10_z_9s r 10 h12)
    (cut2_1_z_10s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_9_z_us r 1 4 h14)
    (cut2_10_z_9s r 1 h11)
    (cut4_1_z_10s r 2 h9)
    (cut4_2_z_us r 2 1 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut4_10_z_9s r 2 h5)
    (cut9_1_z_10p r 4)
    (cut9_2_z_up r 4 1 h17)
    (cut9_4_z_up r 4 2 h18)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_2_z_up r 9 1)
    (cut10_4_z_up r 9 2)
    (cut10_9_z_up r 9 4)

theorem seed25417 (r : Model) : Yes (asgn r) (seeds 25417) :=
  moveClause r 25417 (sparseMask 0x223026703310375041f054705630991099d09a909b509e30a7d0ac30b7531fb31fd31ff3201329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h18)
    (cut1_4_z_us r 3 2 h16)
    (cut1_10_z_us r 3 4 h14)
    (cut1_3_z_10s r 3 h10)
    (cut2_1_z_us r 1 3 h20)
    (cut2_4_z_us r 1 2 h15)
    (cut2_10_z_us r 1 4 h13)
    (cut2_3_z_10s r 1 h9)
    (cut4_1_z_us r 2 3 h19)
    (cut4_2_z_us r 2 1 h17)
    (cut4_10_z_us r 2 4 h11)
    (cut4_3_z_10s r 2 h5)
    (cut10_1_z_up r 4 3)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h8)
    (cut3_2_10_us r 1 h7)
    (cut3_4_10_us r 2 h6)
    (cut3_10_z_us r 10 4 h12)

theorem seed25418 (r : Model) : Yes (asgn r) (seeds 25418) :=
  moveClause r 25418 (sparseMask 0x1df037505630621099d09b509bf09e30a7d0b7530d730db310b320b320d320f3211322b322d32f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h8)
    (cut1_4_5_us r 2 h15)
    (cut1_10_5_us r 4 h13)
    (cut1_5_z_10s r 5 h12)
    (cut2_1_z_5s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_10_z_us r 1 4 h18)
    (cut2_5_z_10s r 1 h11)
    (cut4_1_z_5s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_5_z_10s r 2 h6)
    (cut10_1_z_up r 4 5)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut5_1_10_us r 5 h10)
    (cut5_2_10_us r 1 h9)
    (cut5_4_10_us r 2 h5)
    (cut5_10_z_us r 10 4 h16)

theorem seed25419 (r : Model) : Yes (asgn r) (seeds 25419) :=
  moveClause r 25419 (sparseMask 0x1e50375056306ff099d09b509c709e30a7d0b753119311d314b3213321532173219323d323f32f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h8)
    (cut1_4_6_us r 2 h15)
    (cut1_10_6_us r 4 h13)
    (cut1_6_z_10s r 6 h12)
    (cut2_1_z_6s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_10_z_us r 1 4 h18)
    (cut2_6_z_10s r 1 h11)
    (cut4_1_z_6s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_6_z_10s r 2 h6)
    (cut10_1_z_up r 4 6)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut6_1_10_us r 6 h10)
    (cut6_2_10_us r 1 h9)
    (cut6_4_10_us r 2 h5)
    (cut6_10_z_us r 10 4 h16)

theorem seed25420 (r : Model) : Yes (asgn r) (seeds 25420) :=
  moveClause r 25420 (sparseMask 0x1eb0375056307c7099d09b509cd09e30a7d0b753159315d3189321b321d321f32213251325332fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h8)
    (cut1_4_7_us r 2 h15)
    (cut1_10_7_us r 4 h13)
    (cut1_7_z_10s r 7 h12)
    (cut2_1_z_7s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_10_z_us r 1 4 h18)
    (cut2_7_z_10s r 1 h11)
    (cut4_1_z_7s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_7_z_10s r 2 h6)
    (cut10_1_z_up r 4 7)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut7_1_10_us r 7 h10)
    (cut7_2_10_us r 1 h9)
    (cut7_4_10_us r 2 h5)
    (cut7_10_z_us r 10 4 h16)

theorem seed25421 (r : Model) : Yes (asgn r) (seeds 25421) :=
  moveClause r 25421 (sparseMask 0x1f102c0037503ce056305d80879099d09b509d009e30a7d0b753197319b31c3322332253267326932ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTest r.q 1 2 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_8_us r 1 h7)
    (cut1_4_8_us r 2 h12)
    (cut1_10_8_us r 4 h10)
    (cut1_8_z_10s r 8 h9)
    (cut2_1_z_8s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_10_z_us r 1 4 h14)
    (cut2_8_z_10s r 1 h8)
    (cut4_1_z_8s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_8_z_10s r 2 h5)
    (cut10_1_z_up r 4 8)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h17)
    (cut8_2_10_up r 1 h18)
    (cut8_4_10_up r 2 h19)
    (cut8_10_z_up r 10 4 h20)

theorem seed25422 (r : Model) : Yes (asgn r) (seeds 25422) :=
  moveClause r 25422 (sparseMask 0x1f703750563090f099d09b509e30a7d0b7531cf31d331f732273229327f32813301) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTest r.q 1 2 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h12)
    (cut1_10_9_us r 4 h10)
    (cut1_9_z_10s r 9 h9)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_10_z_us r 1 4 h14)
    (cut2_9_z_10s r 1 h8)
    (cut4_1_z_9s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_9_z_10s r 2 h5)
    (cut10_1_z_up r 4 9)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)

theorem seed25423 (r : Model) : Yes (asgn r) (seeds 25423) :=
  moveClause r 25423 (sparseMask 0x1e50299038f03a70401049704af0655066d069b0719072f076f09e30a8b0af930d130d5312131253233323d323f34e334e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7070 r) rfl
  let h6 := neg h (eq7069 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 5 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_6_us r 1 h8)
    (cut1_5_6_us r 2 h11)
    (cut1_3_6_5s r h6)
    (cut1_6_z_us r 6 3 h16)
    (cut2_1_z_6s r 1 h7)
    (cut2_5_z_us r 1 2 h19)
    (cut2_3_z_5s r 1 h13)
    (cut2_6_z_us r 1 3 h15)
    (cut5_1_z_6s r 2 h10)
    (cut5_2_z_us r 2 1 h23)
    (cut5_3_z_us r 2 5 h21)
    (cut5_6_z_us r 2 3 h14)
    (cut3_1_5_6s r h5)
    (cut3_2_5_us r 1 h12)
    (cut3_5_z_us r 5 2 h18)
    (cut3_6_5_us r 3 h9)
    (cut6_1_z_us r 3 6 h24)
    (cut6_2_z_us r 3 1 h22)
    (cut6_5_z_us r 3 2 h17)
    (cut6_3_z_us r 3 5 h20)

theorem seed25424 (r : Model) : Yes (asgn r) (seeds 25424) :=
  moveClause r 25424 (sparseMask 0x1fd038f040104970655066d0991099d09bf09e30a8b0b1530d130d5320b320f323b3297329935333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 2 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_5_10_us r 2 h11)
    (cut1_3_10_5s r h6)
    (cut1_10_z_us r 10 3 h16)
    (cut2_1_z_10s r 1 h7)
    (cut2_5_z_us r 1 2 h18)
    (cut2_3_z_5s r 1 h13)
    (cut2_10_z_us r 1 3 h15)
    (cut5_1_z_10s r 2 h10)
    (cut5_2_z_us r 2 1 h20)
    (cut5_3_z_us r 2 5 h19)
    (cut5_10_z_us r 2 3 h14)
    (cut3_1_5_10s r h5)
    (cut3_2_5_us r 1 h12)
    (cut3_5_z_us r 5 2 h17)
    (cut3_10_5_us r 3 h9)
    (cut10_1_z_up r 3 10)
    (cut10_2_z_up r 3 1)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)

theorem seed25425 (r : Model) : Yes (asgn r) (seeds 25425) :=
  moveClause r 25425 (sparseMask 0x223028102990331038f03a7040704af063d0655069b06e7076f09e30a8b0ac330e330e53111311331153117323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6583 r) rfl
  let h9 := neg h (eq6582 r) rfl
  let h10 := neg h (eq6581 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h21)
    (cut1_5_z_us r 3 2 h17)
    (cut1_6_z_5s r 3 h13)
    (cut1_3_z_6s r 3 h11)
    (cut2_1_z_us r 1 3 h24)
    (cut2_5_z_us r 1 2 h16)
    (cut2_6_z_5s r 1 h12)
    (cut2_3_z_6s r 1 h10)
    (cut5_1_z_us r 2 3 h23)
    (cut5_2_z_us r 2 1 h20)
    (cut5_6_z_us r 2 5 h14)
    (cut5_3_z_6s r 2 h5)
    (cut6_1_z_us r 5 3 h22)
    (cut6_2_z_us r 5 1 h19)
    (cut6_5_z_us r 5 2 h15)
    (cut6_3_z_us r 5 6 h18)
    (cut3_1_6_us r 3 h9)
    (cut3_2_6_us r 1 h8)
    (cut3_5_6_us r 2 h6)
    (cut3_6_z_5s r 6 h7)

theorem seed25426 (r : Model) : Yes (asgn r) (seeds 25426) :=
  moveClause r 25426 (sparseMask 0x1eb02af038f03a703bd0655069b06af06e7076f078107b5083d09e30a8b30e5312d312f31613165316d32513253334134ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 2 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_7_us r 1 h8)
    (cut1_5_7_us r 2 h11)
    (cut1_6_7_5s r h5)
    (cut1_7_z_6s r 7 h13)
    (cut2_1_z_7s r 1 h7)
    (cut2_5_z_us r 1 2 h20)
    (cut2_6_z_5s r 1 h14)
    (cut2_7_z_6s r 1 h12)
    (cut5_1_z_7s r 2 h10)
    (cut5_2_z_us r 2 1 h23)
    (cut5_6_z_us r 2 5 h17)
    (cut5_7_z_6s r 2 h6)
    (cut6_1_z_7s r 5 h9)
    (cut6_2_z_us r 5 1 h22)
    (cut6_5_z_us r 5 2 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut7_1_z_us r 6 7 h24)
    (cut7_2_z_us r 6 1 h21)
    (cut7_5_z_us r 6 2 h18)
    (cut7_6_z_us r 6 5 h16)

theorem seed25427 (r : Model) : Yes (asgn r) (seeds 25427) :=
  moveClause r 25427 (sparseMask 0x1fd038f03a70655069b06e7076f097509c709e30a8b30e5314b314d320b320f321732973299334d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 2 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_5_10_us r 2 h11)
    (cut1_6_10_5s r h5)
    (cut1_10_z_6s r 10 h13)
    (cut2_1_z_10s r 1 h7)
    (cut2_5_z_us r 1 2 h18)
    (cut2_6_z_5s r 1 h14)
    (cut2_10_z_6s r 1 h12)
    (cut5_1_z_10s r 2 h10)
    (cut5_2_z_us r 2 1 h20)
    (cut5_6_z_us r 2 5 h16)
    (cut5_10_z_6s r 2 h6)
    (cut6_1_z_10s r 5 h9)
    (cut6_2_z_us r 5 1 h19)
    (cut6_5_z_us r 5 2 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)

theorem seed25428 (r : Model) : Yes (asgn r) (seeds 25428) :=
  moveClause r 25428 (sparseMask 0x223028102af0331038f03bd040d04c5063d065506af07b1082d09e30a8b0ac330ed30ef315131533155315732353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6614 r) rfl
  let h10 := neg h (eq6613 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h21)
    (cut1_5_z_us r 3 2 h17)
    (cut1_7_z_5s r 3 h13)
    (cut1_3_z_7s r 3 h11)
    (cut2_1_z_us r 1 3 h24)
    (cut2_5_z_us r 1 2 h16)
    (cut2_7_z_5s r 1 h12)
    (cut2_3_z_7s r 1 h10)
    (cut5_1_z_us r 2 3 h23)
    (cut5_2_z_us r 2 1 h20)
    (cut5_7_z_us r 2 5 h14)
    (cut5_3_z_7s r 2 h5)
    (cut7_1_z_us r 5 3 h22)
    (cut7_2_z_us r 5 1 h19)
    (cut7_5_z_us r 5 2 h15)
    (cut7_3_z_us r 5 7 h18)
    (cut3_1_7_us r 3 h9)
    (cut3_2_7_us r 1 h8)
    (cut3_5_7_us r 2 h6)
    (cut3_7_z_5s r 7 h7)

theorem seed25429 (r : Model) : Yes (asgn r) (seeds 25429) :=
  moveClause r 25429 (sparseMask 0x1e502af038f03bd065506af06ed078107b1082d083d09e30a8b30ef312131253169316b316d316f323d323f3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 2 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h9)
    (cut1_5_6_us r 2 h15)
    (cut1_7_6_5s r h5)
    (cut1_6_z_7s r 6 h13)
    (cut2_1_z_6s r 1 h8)
    (cut2_5_z_us r 1 2 h21)
    (cut2_7_z_5s r 1 h16)
    (cut2_6_z_7s r 1 h12)
    (cut5_1_z_6s r 2 h14)
    (cut5_2_z_us r 2 1 h23)
    (cut5_7_z_us r 2 5 h18)
    (cut5_6_z_7s r 2 h7)
    (cut7_1_z_us r 5 6 h24)
    (cut7_2_z_us r 5 1 h22)
    (cut7_5_z_us r 5 2 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut6_1_7_us r 6 h11)
    (cut6_2_7_us r 1 h10)
    (cut6_5_7_us r 2 h6)
    (cut6_7_z_us r 7 5 h17)

theorem seed25430 (r : Model) : Yes (asgn r) (seeds 25430) :=
  moveClause r 25430 (sparseMask 0x1fd038f03bd065506af07b1082d097909cd09e30a8b30ef3189318b320b320f321f32973299335f353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 2 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_5_10_us r 2 h11)
    (cut1_7_10_5s r h5)
    (cut1_10_z_7s r 10 h13)
    (cut2_1_z_10s r 1 h7)
    (cut2_5_z_us r 1 2 h18)
    (cut2_7_z_5s r 1 h14)
    (cut2_10_z_7s r 1 h12)
    (cut5_1_z_10s r 2 h10)
    (cut5_2_z_us r 2 1 h20)
    (cut5_7_z_us r 2 5 h16)
    (cut5_10_z_7s r 2 h6)
    (cut7_1_z_10s r 5 h9)
    (cut7_2_z_us r 5 1 h19)
    (cut7_5_z_us r 5 2 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_5_z_up r 7 2)
    (cut10_7_z_up r 7 5)

theorem seed25431 (r : Model) : Yes (asgn r) (seeds 25431) :=
  moveClause r 25431 (sparseMask 0x1e502c3038f03d1065506c106f30791086508d508e309e30a8b30f93121312531a731a931ab31ad323d323f3363336534ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7074 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 2 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h9)
    (cut1_5_6_us r 2 h15)
    (cut1_8_6_5s r h5)
    (cut1_6_z_8s r 6 h13)
    (cut2_1_z_6s r 1 h8)
    (cut2_5_z_us r 1 2 h21)
    (cut2_8_z_5s r 1 h16)
    (cut2_6_z_8s r 1 h12)
    (cut5_1_z_6s r 2 h14)
    (cut5_2_z_us r 2 1 h23)
    (cut5_8_z_us r 2 5 h18)
    (cut5_6_z_8s r 2 h7)
    (cut8_1_z_us r 5 6 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_5_z_us r 5 2 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_1_8_us r 6 h11)
    (cut6_2_8_us r 1 h10)
    (cut6_5_8_us r 2 h6)
    (cut6_8_z_us r 8 5 h17)

theorem seed25432 (r : Model) : Yes (asgn r) (seeds 25432) :=
  moveClause r 25432 (sparseMask 0x1eb02c3038f03d1065506c107bb084b086508d508ef09e30a8b30f93161316531af31b131b331b5325132533369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7084 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 2 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_5_7_us r 2 h15)
    (cut1_8_7_5s r h5)
    (cut1_7_z_8s r 7 h13)
    (cut2_1_z_7s r 1 h8)
    (cut2_5_z_us r 1 2 h21)
    (cut2_8_z_5s r 1 h16)
    (cut2_7_z_8s r 1 h12)
    (cut5_1_z_7s r 2 h14)
    (cut5_2_z_us r 2 1 h23)
    (cut5_8_z_us r 2 5 h18)
    (cut5_7_z_8s r 2 h7)
    (cut8_1_z_us r 5 7 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_5_z_us r 5 2 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut7_1_8_us r 7 h11)
    (cut7_2_8_us r 1 h10)
    (cut7_5_8_us r 2 h6)
    (cut7_8_z_us r 8 5 h17)

theorem seed25433 (r : Model) : Yes (asgn r) (seeds 25433) :=
  moveClause r 25433 (sparseMask 0x1f702c202d4038f03d103e2065506c106d0086508d508f60909096e09e30a8b30f931bb31bd31d731db327f3281336f352b) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7105 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h8)
    (cut1_5_9_us r 2 h10)
    (cut1_8_9_5s r h5)
    (cut1_9_z_8s r 9 h12)
    (cut2_1_z_9s r 1 h7)
    (cut2_5_z_us r 1 2 h16)
    (cut2_8_z_5s r 1 h13)
    (cut2_9_z_8s r 1 h11)
    (cut5_1_z_9s r 2 h9)
    (cut5_2_z_us r 2 1 h18)
    (cut5_8_z_us r 2 5 h14)
    (cut5_9_z_8s r 2 h6)
    (cut8_1_z_9p r 5 h19)
    (cut8_2_z_us r 5 1 h17)
    (cut8_5_z_us r 5 2 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_2_z_up r 8 1 h21)
    (cut9_5_z_up r 8 2 h22)
    (cut9_8_z_up r 8 5 h23)

theorem seed25434 (r : Model) : Yes (asgn r) (seeds 25434) :=
  moveClause r 25434 (sparseMask 0x1fd02c0038f03d1065506c1086508d5097d09d009e30a8b30f931c331c5320b320f329732993373353f) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7115 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_5_10_us r 2 h10)
    (cut1_8_10_5s r h5)
    (cut1_10_z_8s r 10 h12)
    (cut2_1_z_10s r 1 h7)
    (cut2_5_z_us r 1 2 h16)
    (cut2_8_z_5s r 1 h13)
    (cut2_10_z_8s r 1 h11)
    (cut5_1_z_10s r 2 h9)
    (cut5_2_z_us r 2 1 h18)
    (cut5_8_z_us r 2 5 h14)
    (cut5_10_z_8s r 2 h6)
    (cut8_1_z_10p r 5 h19)
    (cut8_2_z_us r 5 1 h17)
    (cut8_5_z_us r 5 2 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_5_z_up r 8 2)
    (cut10_8_z_up r 8 5)

theorem seed25435 (r : Model) : Yes (asgn r) (seeds 25435) :=
  moveClause r 25435 (sparseMask 0x223028102d40331038f03e2041904ea063d065506d008fd095709e30a8b0ac33101310331c731c931cb31cd323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h18)
    (cut1_5_z_us r 3 2 h16)
    (cut1_9_z_5s r 3 h13)
    (cut1_3_z_9s r 3 h11)
    (cut2_1_z_us r 1 3 h20)
    (cut2_5_z_us r 1 2 h15)
    (cut2_9_z_5s r 1 h12)
    (cut2_3_z_9s r 1 h10)
    (cut5_1_z_us r 2 3 h19)
    (cut5_2_z_us r 2 1 h17)
    (cut5_9_z_us r 2 5 h14)
    (cut5_3_z_9s r 2 h5)
    (cut9_1_z_up r 5 3 h21)
    (cut9_2_z_up r 5 1 h22)
    (cut9_5_z_up r 5 2 h24)
    (cut9_3_z_up r 5 9 h23)
    (cut3_1_9_us r 3 h9)
    (cut3_2_9_us r 1 h8)
    (cut3_5_9_us r 2 h6)
    (cut3_9_z_5s r 9 h7)

theorem seed25436 (r : Model) : Yes (asgn r) (seeds 25436) :=
  moveClause r 25436 (sparseMask 0x1e502d4038f03e2065506d006f9079e08fd0957096109e30a8b31033121312531df31e131e331e5323d323f3377337934ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7075 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h9)
    (cut1_5_6_us r 2 h15)
    (cut1_9_6_5s r h5)
    (cut1_6_z_9s r 6 h13)
    (cut2_1_z_6s r 1 h8)
    (cut2_5_z_us r 1 2 h19)
    (cut2_9_z_5s r 1 h16)
    (cut2_6_z_9s r 1 h12)
    (cut5_1_z_6s r 2 h14)
    (cut5_2_z_us r 2 1 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut5_6_z_9s r 2 h7)
    (cut9_1_z_up r 5 6 h21)
    (cut9_2_z_up r 5 1 h22)
    (cut9_5_z_up r 5 2 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_1_9_us r 6 h11)
    (cut6_2_9_us r 1 h10)
    (cut6_5_9_us r 2 h6)
    (cut6_9_z_us r 9 5 h17)

theorem seed25437 (r : Model) : Yes (asgn r) (seeds 25437) :=
  moveClause r 25437 (sparseMask 0x1fd038f03e2065506d008fd0957098109e30a8b310331f731f9320b320f3297329933873541) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7116 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_5_10_us r 2 h10)
    (cut1_9_10_5s r h5)
    (cut1_10_z_9s r 10 h12)
    (cut2_1_z_10s r 1 h7)
    (cut2_5_z_us r 1 2 h15)
    (cut2_9_z_5s r 1 h13)
    (cut2_10_z_9s r 1 h11)
    (cut5_1_z_10s r 2 h9)
    (cut5_2_z_us r 2 1 h16)
    (cut5_9_z_us r 2 5 h14)
    (cut5_10_z_9s r 2 h6)
    (cut9_1_z_10p r 5)
    (cut9_2_z_up r 5 1 h17)
    (cut9_5_z_up r 5 2 h18)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_2_z_up r 9 1)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)

theorem seed25438 (r : Model) : Yes (asgn r) (seeds 25438) :=
  moveClause r 25438 (sparseMask 0x22302810331038f041f063d0655097109bf09e30a8b0ac3310b310d31fb31fd31ff3201323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h18)
    (cut1_5_z_us r 3 2 h16)
    (cut1_10_z_5s r 3 h13)
    (cut1_3_z_10s r 3 h11)
    (cut2_1_z_us r 1 3 h20)
    (cut2_5_z_us r 1 2 h15)
    (cut2_10_z_5s r 1 h12)
    (cut2_3_z_10s r 1 h10)
    (cut5_1_z_us r 2 3 h19)
    (cut5_2_z_us r 2 1 h17)
    (cut5_10_z_us r 2 5 h14)
    (cut5_3_z_10s r 2 h5)
    (cut10_1_z_up r 5 3)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h9)
    (cut3_2_10_us r 1 h8)
    (cut3_5_10_us r 2 h6)
    (cut3_10_z_5s r 10 h7)

theorem seed25439 (r : Model) : Yes (asgn r) (seeds 25439) :=
  moveClause r 25439 (sparseMask 0x22302810331038f0527063d0655097109bf09e30a8b0b25310b310d320332053207320932b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h18)
    (cut1_5_z_us r 4 2 h16)
    (cut1_10_z_5s r 4 h13)
    (cut1_4_z_10s r 4 h11)
    (cut2_1_z_us r 1 4 h20)
    (cut2_5_z_us r 1 2 h15)
    (cut2_10_z_5s r 1 h12)
    (cut2_4_z_10s r 1 h10)
    (cut5_1_z_us r 2 4 h19)
    (cut5_2_z_us r 2 1 h17)
    (cut5_10_z_us r 2 5 h14)
    (cut5_4_z_10s r 2 h5)
    (cut10_1_z_up r 5 4)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut4_1_10_us r 4 h9)
    (cut4_2_10_us r 1 h8)
    (cut4_5_10_us r 2 h6)
    (cut4_10_z_5s r 10 h7)

end ElevenFiveSAT
