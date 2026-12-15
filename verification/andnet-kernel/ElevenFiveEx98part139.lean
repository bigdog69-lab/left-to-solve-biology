import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22250 (r : Model) : Yes (asgn r) (seeds 22250) :=
  moveClause r 22250 (sparseMask 0x33016d02230299033103a70609069b0719072f076f09e109e30a97306f30713075307730df30e130e73121312331253127) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6591 r) rfl
  let h6 := neg h (eq6590 r) rfl
  let h7 := neg h (eq6589 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6500 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 2 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_2_5_us r 1 h14)
    (cut0_6_5_us r 2 h10)
    (cut0_5_z_6s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_2_z_us r 0 1 h21)
    (cut1_6_z_us r 0 2 h18)
    (cut1_5_z_6s r 0 h8)
    (cut2_0_z_5s r 1 h12)
    (cut2_1_z_us r 1 0 h23)
    (cut2_6_z_us r 1 2 h17)
    (cut2_5_z_6s r 1 h7)
    (cut6_0_z_us r 2 5 h24)
    (cut6_1_z_us r 2 0 h22)
    (cut6_2_z_us r 2 1 h20)
    (cut6_5_z_us r 2 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_1_6_us r 0 h6)
    (cut5_2_6_us r 1 h5)
    (cut5_6_z_us r 6 2 h16)

theorem seed22261 (r : Model) : Yes (asgn r) (seeds 22261) :=
  moveClause r 22261 (sparseMask 0x47018f0223029902af033103a703bd0719072f078107b5083d09e109e30a9730873089308d308f3129312b312d312f3131) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6596 r) rfl
  let h6 := neg h (eq6595 r) rfl
  let h7 := neg h (eq6594 r) rfl
  let h8 := neg h (eq6593 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6514 r) rfl
  let h12 := neg h (eq6512 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 2 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_2_7_us r 1 h12)
    (cut0_6_7_us r 2 h9)
    (cut0_7_z_6s r 7 h8)
    (cut1_0_z_7s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_6_z_us r 0 2 h17)
    (cut1_7_z_6s r 0 h7)
    (cut2_0_z_7s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_6_z_us r 1 2 h16)
    (cut2_7_z_6s r 1 h6)
    (cut6_0_z_7s r 2 h5)
    (cut6_1_z_us r 2 0 h22)
    (cut6_2_z_us r 2 1 h19)
    (cut6_7_z_us r 2 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_1_z_us r 6 0 h21)
    (cut7_2_z_us r 6 1 h18)
    (cut7_6_z_us r 6 2 h15)

theorem seed22269 (r : Model) : Yes (asgn r) (seeds 22269) :=
  moveClause r 22269 (sparseMask 0x5101ab0223029902c3033103a703d10719072f0791086908e309e109e30a97309330953099309b3133313531373139313b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6601 r) rfl
  let h6 := neg h (eq6600 r) rfl
  let h7 := neg h (eq6599 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 2 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_2_8_us r 1 h12)
    (cut0_6_8_us r 2 h9)
    (cut0_8_z_6s r 8 h8)
    (cut1_0_z_8s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_6_z_us r 0 2 h17)
    (cut1_8_z_6s r 0 h7)
    (cut2_0_z_8s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_6_z_us r 1 2 h16)
    (cut2_8_z_6s r 1 h6)
    (cut6_0_z_8s r 2 h5)
    (cut6_1_z_us r 2 0 h22)
    (cut6_2_z_us r 2 1 h19)
    (cut6_8_z_us r 2 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_1_z_us r 6 0 h21)
    (cut8_2_z_us r 6 1 h18)
    (cut8_6_z_us r 6 2 h15)

theorem seed22307 (r : Model) : Yes (asgn r) (seeds 22307) :=
  moveClause r 22307 (sparseMask 0x33018f022302af033103bd060f06af07df07f3082d09e109e30aa1306f30713075307730e930eb30f13161316331653167) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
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
  fiveTest r.q 0 1 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_2_5_us r 1 h14)
    (cut0_7_5_us r 2 h10)
    (cut0_5_z_7s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_2_z_us r 0 1 h21)
    (cut1_7_z_us r 0 2 h18)
    (cut1_5_z_7s r 0 h8)
    (cut2_0_z_5s r 1 h12)
    (cut2_1_z_us r 1 0 h23)
    (cut2_7_z_us r 1 2 h17)
    (cut2_5_z_7s r 1 h7)
    (cut7_0_z_us r 2 5 h24)
    (cut7_1_z_us r 2 0 h22)
    (cut7_2_z_us r 2 1 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_1_7_us r 0 h6)
    (cut5_2_7_us r 1 h5)
    (cut5_7_z_us r 7 2 h16)

theorem seed22320 (r : Model) : Yes (asgn r) (seeds 22320) :=
  moveClause r 22320 (sparseMask 0x5101ab022302af02c3033103bd03d107df07f3084b086d08ef09e109e30aa1309330953099309b31713173317531773179) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6632 r) rfl
  let h6 := neg h (eq6631 r) rfl
  let h7 := neg h (eq6630 r) rfl
  let h8 := neg h (eq6629 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 2 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_2_8_us r 1 h12)
    (cut0_7_8_us r 2 h9)
    (cut0_8_z_7s r 8 h8)
    (cut1_0_z_8s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_7_z_us r 0 2 h17)
    (cut1_8_z_7s r 0 h7)
    (cut2_0_z_8s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_7_z_us r 1 2 h16)
    (cut2_8_z_7s r 1 h6)
    (cut7_0_z_8s r 2 h5)
    (cut7_1_z_us r 2 0 h22)
    (cut7_2_z_us r 2 1 h19)
    (cut7_8_z_us r 2 7 h14)
    (cut8_0_z_us r 7 8 h24)
    (cut8_1_z_us r 7 0 h21)
    (cut8_2_z_us r 7 1 h18)
    (cut8_7_z_us r 7 2 h15)

theorem seed22355 (r : Model) : Yes (asgn r) (seeds 22355) :=
  moveClause r 22355 (sparseMask 0x3301ab022302c3033103d1061506c1088f08a108d509e109e30aa9306f30713075307730f330f530fb319f31a131a331a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6654 r) rfl
  let h6 := neg h (eq6653 r) rfl
  let h7 := neg h (eq6652 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6500 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 2 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_2_5_us r 1 h14)
    (cut0_8_5_us r 2 h10)
    (cut0_5_z_8s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_2_z_us r 0 1 h21)
    (cut1_8_z_us r 0 2 h18)
    (cut1_5_z_8s r 0 h8)
    (cut2_0_z_5s r 1 h12)
    (cut2_1_z_us r 1 0 h23)
    (cut2_8_z_us r 1 2 h17)
    (cut2_5_z_8s r 1 h7)
    (cut8_0_z_us r 2 5 h24)
    (cut8_1_z_us r 2 0 h22)
    (cut8_2_z_us r 2 1 h20)
    (cut8_5_z_us r 2 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_1_8_us r 0 h6)
    (cut5_2_8_us r 1 h5)
    (cut5_8_z_us r 8 2 h16)

theorem seed22362 (r : Model) : Yes (asgn r) (seeds 22362) :=
  moveClause r 22362 (sparseMask 0x3d01ab022302c3033103d106f30791088f08a108e309e109e30aa9307b307d3081308331333135313b31a731a931ab31ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6658 r) rfl
  let h6 := neg h (eq6657 r) rfl
  let h7 := neg h (eq6656 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6506 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 2 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_2_6_us r 1 h14)
    (cut0_8_6_us r 2 h10)
    (cut0_6_z_8s r 6 h11)
    (cut1_0_z_6s r 0 h13)
    (cut1_2_z_us r 0 1 h21)
    (cut1_8_z_us r 0 2 h18)
    (cut1_6_z_8s r 0 h8)
    (cut2_0_z_6s r 1 h12)
    (cut2_1_z_us r 1 0 h23)
    (cut2_8_z_us r 1 2 h17)
    (cut2_6_z_8s r 1 h7)
    (cut8_0_z_us r 2 6 h24)
    (cut8_1_z_us r 2 0 h22)
    (cut8_2_z_us r 2 1 h20)
    (cut8_6_z_us r 2 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_1_8_us r 0 h6)
    (cut6_2_8_us r 1 h5)
    (cut6_8_z_us r 8 2 h16)

theorem seed22387 (r : Model) : Yes (asgn r) (seeds 22387) :=
  moveClause r 22387 (sparseMask 0x6900a301c00201022302d40315033103e2052105ec09130921092f094b09e109e309fd0aaf30c730c931cf31d131d331d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6678 r) rfl
  let h6 := neg h (eq6677 r) rfl
  let h7 := neg h (eq6676 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq275 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq83 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 1 2 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_2_z_us r 4 1 h16)
    (cut0_9_z_us r 4 2 h14)
    (cut0_4_z_9s r 4 h10)
    (cut1_0_z_us r 0 4 h20)
    (cut1_2_z_us r 0 1 h15)
    (cut1_9_z_us r 0 2 h13)
    (cut1_4_z_9s r 0 h8)
    (cut2_0_z_us r 1 4 h19)
    (cut2_1_z_us r 1 0 h17)
    (cut2_9_z_us r 1 2 h12)
    (cut2_4_z_9s r 1 h7)
    (cut9_0_z_up r 2 4 h21)
    (cut9_1_z_up r 2 0 h22)
    (cut9_2_z_up r 2 1 h23)
    (cut9_4_z_up r 2 9 h24)
    (cut4_0_9_us r 4 h9)
    (cut4_1_9_us r 0 h6)
    (cut4_2_9_us r 1 h5)
    (cut4_9_z_us r 9 2 h11)

theorem seed22393 (r : Model) : Yes (asgn r) (seeds 22393) :=
  moveClause r 22393 (sparseMask 0x3301c0022302d4033103e2061b06d00921092f095709e109e30aaf306f30713075307730fd30ff310531d731d931db31dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6682 r) rfl
  let h6 := neg h (eq6681 r) rfl
  let h7 := neg h (eq6680 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6500 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 2 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_2_5_us r 1 h14)
    (cut0_9_5_us r 2 h10)
    (cut0_5_z_9s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_2_z_us r 0 1 h19)
    (cut1_9_z_us r 0 2 h18)
    (cut1_5_z_9s r 0 h8)
    (cut2_0_z_5s r 1 h12)
    (cut2_1_z_us r 1 0 h20)
    (cut2_9_z_us r 1 2 h17)
    (cut2_5_z_9s r 1 h7)
    (cut9_0_z_up r 2 5 h21)
    (cut9_1_z_up r 2 0 h22)
    (cut9_2_z_up r 2 1 h23)
    (cut9_5_z_up r 2 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_1_9_us r 0 h6)
    (cut5_2_9_us r 1 h5)
    (cut5_9_z_us r 9 2 h16)

end ElevenFiveSAT
