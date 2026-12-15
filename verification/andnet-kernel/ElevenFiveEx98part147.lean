import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23520 (r : Model) : Yes (asgn r) (seeds 23520) :=
  moveClause r 23520 (sparseMask 0x47018f0267029902af054705b105c70719075b078107b5083d0a2b0b230b253087308d30bf30c13129312b312d313132bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6596 r) rfl
  let h7 := neg h (eq6594 r) rfl
  let h8 := neg h (eq6593 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 1 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h11)
    (cut0_1_7_us r 4 h13)
    (cut0_6_7_us r 1 h9)
    (cut0_7_z_6s r 7 h8)
    (cut4_0_z_7s r 0 h10)
    (cut4_1_z_us r 0 4 h23)
    (cut4_6_z_us r 0 1 h16)
    (cut4_7_z_6s r 0 h5)
    (cut1_0_z_7s r 4 h12)
    (cut1_4_z_us r 4 0 h20)
    (cut1_6_z_us r 4 1 h17)
    (cut1_7_z_6s r 4 h7)
    (cut6_0_z_7s r 1 h6)
    (cut6_4_z_us r 1 0 h19)
    (cut6_1_z_us r 1 4 h22)
    (cut6_7_z_us r 1 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_4_z_us r 6 0 h18)
    (cut7_1_z_us r 6 4 h21)
    (cut7_6_z_us r 6 1 h15)

theorem seed23521 (r : Model) : Yes (asgn r) (seeds 23521) :=
  moveClause r 23521 (sparseMask 0x5101ab0267029902c3054705b105db0719075b0791086908e30a2b0b230b253093309930c330c5313331353137313b32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6601 r) rfl
  let h7 := neg h (eq6599 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 1 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_1_8_us r 4 h13)
    (cut0_6_8_us r 1 h9)
    (cut0_8_z_6s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_1_z_us r 0 4 h23)
    (cut4_6_z_us r 0 1 h16)
    (cut4_8_z_6s r 0 h5)
    (cut1_0_z_8s r 4 h12)
    (cut1_4_z_us r 4 0 h20)
    (cut1_6_z_us r 4 1 h17)
    (cut1_8_z_6s r 4 h7)
    (cut6_0_z_8s r 1 h6)
    (cut6_4_z_us r 1 0 h19)
    (cut6_1_z_us r 1 4 h22)
    (cut6_8_z_us r 1 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_4_z_us r 6 0 h18)
    (cut8_1_z_us r 6 4 h21)
    (cut8_6_z_us r 6 1 h15)

theorem seed23522 (r : Model) : Yes (asgn r) (seeds 23522) :=
  moveClause r 23522 (sparseMask 0x5b01c00267029902d4054705b105ec0719075b079e090109610a2b0b230b25309f30a530c730c9313d313f3141314532c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6796 r) rfl
  let h6 := neg h (eq6606 r) rfl
  let h7 := neg h (eq6604 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 1 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_1_9_us r 4 h13)
    (cut0_6_9_us r 1 h9)
    (cut0_9_z_6s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_1_z_us r 0 4 h20)
    (cut4_6_z_us r 0 1 h15)
    (cut4_9_z_6s r 0 h5)
    (cut1_0_z_9s r 4 h12)
    (cut1_4_z_us r 4 0 h18)
    (cut1_6_z_us r 4 1 h16)
    (cut1_9_z_6s r 4 h7)
    (cut6_0_z_9s r 1 h6)
    (cut6_4_z_us r 1 0 h17)
    (cut6_1_z_us r 1 4 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_4_z_up r 6 0 h23)
    (cut9_1_z_up r 6 4 h22)
    (cut9_6_z_up r 6 1 h24)

theorem seed23523 (r : Model) : Yes (asgn r) (seeds 23523) :=
  moveClause r 23523 (sparseMask 0x33018f026702af054705c7060f06af07df081b082d0a370b230b25306f307530b730b930e930eb30f13161316532c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 1 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h13)
    (cut0_1_5_us r 4 h15)
    (cut0_7_5_us r 1 h10)
    (cut0_5_z_7s r 5 h11)
    (cut4_0_z_5s r 0 h12)
    (cut4_1_z_us r 0 4 h23)
    (cut4_7_z_us r 0 1 h17)
    (cut4_5_z_7s r 0 h6)
    (cut1_0_z_5s r 4 h14)
    (cut1_4_z_us r 4 0 h21)
    (cut1_7_z_us r 4 1 h18)
    (cut1_5_z_7s r 4 h8)
    (cut7_0_z_us r 1 5 h24)
    (cut7_4_z_us r 1 0 h20)
    (cut7_1_z_us r 1 4 h22)
    (cut7_5_z_us r 1 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_4_7_us r 0 h5)
    (cut5_1_7_us r 4 h7)
    (cut5_7_z_us r 7 1 h16)

theorem seed23524 (r : Model) : Yes (asgn r) (seeds 23524) :=
  moveClause r 23524 (sparseMask 0x5101ab026702af02c3054705c705db07df081b084b086d08ef0a370b230b253093309930c330c5317131733175317932cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6802 r) rfl
  let h6 := neg h (eq6632 r) rfl
  let h7 := neg h (eq6630 r) rfl
  let h8 := neg h (eq6629 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1039 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 1 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_1_8_us r 4 h13)
    (cut0_7_8_us r 1 h9)
    (cut0_8_z_7s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_1_z_us r 0 4 h23)
    (cut4_7_z_us r 0 1 h16)
    (cut4_8_z_7s r 0 h5)
    (cut1_0_z_8s r 4 h12)
    (cut1_4_z_us r 4 0 h20)
    (cut1_7_z_us r 4 1 h17)
    (cut1_8_z_7s r 4 h7)
    (cut7_0_z_8s r 1 h6)
    (cut7_4_z_us r 1 0 h19)
    (cut7_1_z_us r 1 4 h22)
    (cut7_8_z_us r 1 7 h14)
    (cut8_0_z_us r 7 8 h24)
    (cut8_4_z_us r 7 0 h18)
    (cut8_1_z_us r 7 4 h21)
    (cut8_7_z_us r 7 1 h15)

theorem seed23525 (r : Model) : Yes (asgn r) (seeds 23525) :=
  moveClause r 23525 (sparseMask 0x5b01c0026702af02d4054705c705ec07df081b0856090509690a370b230b25309f30a530c730c9317b317d317f318332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6637 r) rfl
  let h7 := neg h (eq6635 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 1 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_1_9_us r 4 h13)
    (cut0_7_9_us r 1 h9)
    (cut0_9_z_7s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_1_z_us r 0 4 h20)
    (cut4_7_z_us r 0 1 h15)
    (cut4_9_z_7s r 0 h5)
    (cut1_0_z_9s r 4 h12)
    (cut1_4_z_us r 4 0 h18)
    (cut1_7_z_us r 4 1 h16)
    (cut1_9_z_7s r 4 h7)
    (cut7_0_z_9s r 1 h6)
    (cut7_4_z_us r 1 0 h17)
    (cut7_1_z_us r 1 4 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_4_z_up r 7 0 h23)
    (cut9_1_z_up r 7 4 h22)
    (cut9_7_z_up r 7 1 h24)

theorem seed23526 (r : Model) : Yes (asgn r) (seeds 23526) :=
  moveClause r 23526 (sparseMask 0x65026702af054705c707df081b097909cd0a370b230b2530ab30b130cb30cd318531873189318d32d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6642 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 0 4 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h11)
    (cut0_1_10_us r 4 h13)
    (cut0_7_10_us r 1 h9)
    (cut0_10_z_7s r 10 h8)
    (cut4_0_z_10s r 0 h10)
    (cut4_1_z_us r 0 4 h20)
    (cut4_7_z_us r 0 1 h15)
    (cut4_10_z_7s r 0 h5)
    (cut1_0_z_10s r 4 h12)
    (cut1_4_z_us r 4 0 h18)
    (cut1_7_z_us r 4 1 h16)
    (cut1_10_z_7s r 4 h7)
    (cut7_0_z_10s r 1 h6)
    (cut7_4_z_us r 1 0 h17)
    (cut7_1_z_us r 1 4 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)

theorem seed23527 (r : Model) : Yes (asgn r) (seeds 23527) :=
  moveClause r 23527 (sparseMask 0x3d01ab026702c3054705db06f30791088f08c508e30a410b230b25307b308130bb30bd31333135313b31a731ab32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 1 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_1_6_us r 4 h15)
    (cut0_8_6_us r 1 h10)
    (cut0_6_z_8s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_1_z_us r 0 4 h23)
    (cut4_8_z_us r 0 1 h17)
    (cut4_6_z_8s r 0 h6)
    (cut1_0_z_6s r 4 h14)
    (cut1_4_z_us r 4 0 h21)
    (cut1_8_z_us r 4 1 h18)
    (cut1_6_z_8s r 4 h8)
    (cut8_0_z_us r 1 6 h24)
    (cut8_4_z_us r 1 0 h20)
    (cut8_1_z_us r 1 4 h22)
    (cut8_6_z_us r 1 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_4_8_us r 0 h5)
    (cut6_1_8_us r 4 h7)
    (cut6_8_z_us r 8 1 h16)

theorem seed23528 (r : Model) : Yes (asgn r) (seeds 23528) :=
  moveClause r 23528 (sparseMask 0x4701ab026702c3054705db07bb084b088f08c508ef0a410b230b253087308d30bf30c131713173317931af31b332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 1 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_1_7_us r 4 h15)
    (cut0_8_7_us r 1 h10)
    (cut0_7_z_8s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_1_z_us r 0 4 h23)
    (cut4_8_z_us r 0 1 h17)
    (cut4_7_z_8s r 0 h6)
    (cut1_0_z_7s r 4 h14)
    (cut1_4_z_us r 4 0 h21)
    (cut1_8_z_us r 4 1 h18)
    (cut1_7_z_8s r 4 h8)
    (cut8_0_z_us r 1 7 h24)
    (cut8_4_z_us r 1 0 h20)
    (cut8_1_z_us r 1 4 h22)
    (cut8_7_z_us r 1 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_4_8_us r 0 h5)
    (cut7_1_8_us r 4 h7)
    (cut7_8_z_us r 8 1 h16)

theorem seed23529 (r : Model) : Yes (asgn r) (seeds 23529) :=
  moveClause r 23529 (sparseMask 0x5b01aa01c0026702c302d4054705db05ec088f08c508f60909096e0a410b230b25309f30a530c730c931b731b931bb32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6665 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 1 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h10)
    (cut0_1_9_us r 4 h12)
    (cut0_8_9_us r 1 h8)
    (cut0_9_z_8s r 9 h7)
    (cut4_0_z_9s r 0 h9)
    (cut4_1_z_us r 0 4 h18)
    (cut4_8_z_us r 0 1 h13)
    (cut4_9_z_8s r 0 h5)
    (cut1_0_z_9s r 4 h11)
    (cut1_4_z_us r 4 0 h16)
    (cut1_8_z_us r 4 1 h14)
    (cut1_9_z_8s r 4 h6)
    (cut8_0_z_9p r 1 h19)
    (cut8_4_z_us r 1 0 h15)
    (cut8_1_z_us r 1 4 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_4_z_up r 8 0 h22)
    (cut9_1_z_up r 8 4 h21)
    (cut9_8_z_up r 8 1 h23)

theorem seed23530 (r : Model) : Yes (asgn r) (seeds 23530) :=
  moveClause r 23530 (sparseMask 0x6501a6026702c3054705db088f08c5097d09d00a410b230b2530ab30b130cb30cd31bf31c131c332e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6669 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 1 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h10)
    (cut0_1_10_us r 4 h12)
    (cut0_8_10_us r 1 h8)
    (cut0_10_z_8s r 10 h7)
    (cut4_0_z_10s r 0 h9)
    (cut4_1_z_us r 0 4 h18)
    (cut4_8_z_us r 0 1 h13)
    (cut4_10_z_8s r 0 h5)
    (cut1_0_z_10s r 4 h11)
    (cut1_4_z_us r 4 0 h16)
    (cut1_8_z_us r 4 1 h14)
    (cut1_10_z_8s r 4 h6)
    (cut8_0_z_10p r 1 h19)
    (cut8_4_z_us r 1 0 h15)
    (cut8_1_z_us r 1 4 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)

theorem seed23531 (r : Model) : Yes (asgn r) (seeds 23531) :=
  moveClause r 23531 (sparseMask 0x3d01c0026702d4054705ec06f9079e0921094b09610a490b230b25307b308130bb30bd313d313f314531df31e332e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 1 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_1_6_us r 4 h15)
    (cut0_9_6_us r 1 h10)
    (cut0_6_z_9s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_1_z_us r 0 4 h20)
    (cut4_9_z_us r 0 1 h17)
    (cut4_6_z_9s r 0 h6)
    (cut1_0_z_6s r 4 h14)
    (cut1_4_z_us r 4 0 h19)
    (cut1_9_z_us r 4 1 h18)
    (cut1_6_z_9s r 4 h8)
    (cut9_0_z_up r 1 6 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_1_z_up r 1 4 h22)
    (cut9_6_z_up r 1 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_4_9_us r 0 h5)
    (cut6_1_9_us r 4 h7)
    (cut6_9_z_us r 9 1 h16)

theorem seed23532 (r : Model) : Yes (asgn r) (seeds 23532) :=
  moveClause r 23532 (sparseMask 0x4701c0026702d4054705ec07c108560921094b09690a490b230b253087308d30bf30c1317b317d318331e731eb32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 1 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_1_7_us r 4 h15)
    (cut0_9_7_us r 1 h10)
    (cut0_7_z_9s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_1_z_us r 0 4 h20)
    (cut4_9_z_us r 0 1 h17)
    (cut4_7_z_9s r 0 h6)
    (cut1_0_z_7s r 4 h14)
    (cut1_4_z_us r 4 0 h19)
    (cut1_9_z_us r 4 1 h18)
    (cut1_7_z_9s r 4 h8)
    (cut9_0_z_up r 1 7 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_1_z_up r 1 4 h22)
    (cut9_7_z_up r 1 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_4_9_us r 0 h5)
    (cut7_1_9_us r 4 h7)
    (cut7_9_z_us r 9 1 h16)

theorem seed23533 (r : Model) : Yes (asgn r) (seeds 23533) :=
  moveClause r 23533 (sparseMask 0x5101aa01c0026702c202d4054705da05ec087308f60921094b096e0a490b230b253093309930c330c531b731b931ef32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 1 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_1_8_us r 4 h12)
    (cut0_9_8_us r 1 h7)
    (cut0_8_z_9s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_1_z_us r 0 4 h16)
    (cut4_9_z_us r 0 1 h13)
    (cut4_8_z_9s r 0 h5)
    (cut1_0_z_8s r 4 h11)
    (cut1_4_z_us r 4 0 h15)
    (cut1_9_z_us r 4 1 h14)
    (cut1_8_z_9s r 4 h6)
    (cut9_0_z_up r 1 8 h18)
    (cut9_4_z_up r 1 0 h22)
    (cut9_1_z_up r 1 4 h20)
    (cut9_8_z_up r 1 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_1_9_up r 4 h19)
    (cut8_9_z_up r 9 1 h24)

theorem seed23534 (r : Model) : Yes (asgn r) (seeds 23534) :=
  moveClause r 23534 (sparseMask 0x65026702d4054705ec0921094b09810a490b230b2530ab30b130cb30cd31f331f531f732f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6695 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 1 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h10)
    (cut0_1_10_us r 4 h12)
    (cut0_9_10_us r 1 h8)
    (cut0_10_z_9s r 10 h7)
    (cut4_0_z_10s r 0 h9)
    (cut4_1_z_us r 0 4 h16)
    (cut4_9_z_us r 0 1 h13)
    (cut4_10_z_9s r 0 h5)
    (cut1_0_z_10s r 4 h11)
    (cut1_4_z_us r 4 0 h15)
    (cut1_9_z_us r 4 1 h14)
    (cut1_10_z_9s r 4 h6)
    (cut9_0_z_10p r 1)
    (cut9_4_z_up r 1 0 h18)
    (cut9_1_z_up r 1 4 h17)
    (cut9_10_z_up r 1 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_1_z_up r 9 4)
    (cut10_9_z_up r 9 1)

theorem seed23535 (r : Model) : Yes (asgn r) (seeds 23535) :=
  moveClause r 23535 (sparseMask 0x470267054707c7099109b509cd0a4d0b230b253087308d30bf30c131853187318d321b321f32fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 0 4 1 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_1_7_us r 4 h15)
    (cut0_10_7_us r 1 h10)
    (cut0_7_z_10s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_1_z_us r 0 4 h20)
    (cut4_10_z_us r 0 1 h17)
    (cut4_7_z_10s r 0 h6)
    (cut1_0_z_7s r 4 h14)
    (cut1_4_z_us r 4 0 h19)
    (cut1_10_z_us r 4 1 h18)
    (cut1_7_z_10s r 4 h8)
    (cut10_0_z_up r 1 7)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut7_0_10_us r 7 h9)
    (cut7_4_10_us r 0 h5)
    (cut7_1_10_us r 4 h7)
    (cut7_10_z_us r 10 1 h16)

theorem seed23536 (r : Model) : Yes (asgn r) (seeds 23536) :=
  moveClause r 23536 (sparseMask 0x5101a6026702c0054705d80879099109b509d00a4d0b230b253093309930c330c531bf31c1322332ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 1 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_1_8_us r 4 h12)
    (cut0_10_8_us r 1 h7)
    (cut0_8_z_10s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_1_z_us r 0 4 h16)
    (cut4_10_z_us r 0 1 h13)
    (cut4_8_z_10s r 0 h5)
    (cut1_0_z_8s r 4 h11)
    (cut1_4_z_us r 4 0 h15)
    (cut1_10_z_us r 4 1 h14)
    (cut1_8_z_10s r 4 h6)
    (cut10_0_z_up r 1 8)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)
    (cut10_8_z_up r 1 10)
    (cut8_0_10_up r 8 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_1_10_up r 4 h18)
    (cut8_10_z_up r 10 1 h20)

theorem seed23537 (r : Model) : Yes (asgn r) (seeds 23537) :=
  moveClause r 23537 (sparseMask 0x5b02670547090f099109b50a4d0b230b25309f30a530c730c931f331f532273301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  fiveTest r.q 0 4 1 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h10)
    (cut0_1_9_us r 4 h12)
    (cut0_10_9_us r 1 h7)
    (cut0_9_z_10s r 9 h8)
    (cut4_0_z_9s r 0 h9)
    (cut4_1_z_us r 0 4 h16)
    (cut4_10_z_us r 0 1 h13)
    (cut4_9_z_10s r 0 h5)
    (cut1_0_z_9s r 4 h11)
    (cut1_4_z_us r 4 0 h15)
    (cut1_10_z_us r 4 1 h14)
    (cut1_9_z_10s r 4 h6)
    (cut10_0_z_up r 1 9)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)

theorem seed23538 (r : Model) : Yes (asgn r) (seeds 23538) :=
  moveClause r 23538 (sparseMask 0x5101ab0353037503d1045b047d04d90563057f05db087d08a108b308c50a6d0b0b0b230b3330953097309b309d30c330c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1336 r) rfl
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
  fiveTest r.q 0 4 2 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h6)
    (cut0_2_8_us r 4 h10)
    (cut0_3_8_us r 2 h9)
    (cut0_8_z_us r 8 3 h14)
    (cut4_0_z_8s r 0 h5)
    (cut4_2_z_us r 0 4 h22)
    (cut4_3_z_us r 0 2 h19)
    (cut4_8_z_us r 0 3 h11)
    (cut2_0_z_8s r 4 h8)
    (cut2_4_z_us r 4 0 h17)
    (cut2_3_z_us r 4 2 h20)
    (cut2_8_z_us r 4 3 h13)
    (cut3_0_z_8s r 2 h7)
    (cut3_4_z_us r 2 0 h16)
    (cut3_2_z_us r 2 4 h23)
    (cut3_8_z_us r 2 3 h12)
    (cut8_0_z_us r 3 8 h24)
    (cut8_4_z_us r 3 0 h15)
    (cut8_2_z_us r 3 4 h21)
    (cut8_3_z_us r 3 2 h18)

theorem seed23539 (r : Model) : Yes (asgn r) (seeds 23539) :=
  moveClause r 23539 (sparseMask 0x5b01c00375038f03e20563059905ec0655068506d008fd09570a8b0b230b3330a130a730c730c930fd30ff3103310532b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6574 r) rfl
  let h7 := neg h (eq6573 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 4 2 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_2_9_us r 4 h13)
    (cut0_5_9_us r 2 h9)
    (cut0_9_z_5s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_2_z_us r 0 4 h20)
    (cut4_5_z_us r 0 2 h15)
    (cut4_9_z_5s r 0 h5)
    (cut2_0_z_9s r 4 h12)
    (cut2_4_z_us r 4 0 h18)
    (cut2_5_z_us r 4 2 h16)
    (cut2_9_z_5s r 4 h7)
    (cut5_0_z_9s r 2 h6)
    (cut5_4_z_us r 2 0 h17)
    (cut5_2_z_us r 2 4 h19)
    (cut5_9_z_us r 2 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_4_z_up r 5 0 h23)
    (cut9_2_z_up r 5 4 h22)
    (cut9_5_z_up r 5 2 h24)

theorem seed23540 (r : Model) : Yes (asgn r) (seeds 23540) :=
  moveClause r 23540 (sparseMask 0x47018f037503a703bd056305b105c7072f075b078107b5083d0a970b230b333089308f30bf30c13129312b312f313132bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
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
  fiveTest r.q 0 4 2 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h11)
    (cut0_2_7_us r 4 h13)
    (cut0_6_7_us r 2 h9)
    (cut0_7_z_6s r 7 h8)
    (cut4_0_z_7s r 0 h10)
    (cut4_2_z_us r 0 4 h23)
    (cut4_6_z_us r 0 2 h16)
    (cut4_7_z_6s r 0 h5)
    (cut2_0_z_7s r 4 h12)
    (cut2_4_z_us r 4 0 h20)
    (cut2_6_z_us r 4 2 h17)
    (cut2_7_z_6s r 4 h7)
    (cut6_0_z_7s r 2 h6)
    (cut6_4_z_us r 2 0 h19)
    (cut6_2_z_us r 2 4 h22)
    (cut6_7_z_us r 2 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_4_z_us r 6 0 h18)
    (cut7_2_z_us r 6 4 h21)
    (cut7_6_z_us r 6 2 h15)

theorem seed23541 (r : Model) : Yes (asgn r) (seeds 23541) :=
  moveClause r 23541 (sparseMask 0x5101ab037503a703d1056305b105db072f075b0791086908e30a970b230b333095309b30c330c5313331353139313b32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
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
  fiveTest r.q 0 4 2 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_2_8_us r 4 h13)
    (cut0_6_8_us r 2 h9)
    (cut0_8_z_6s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_2_z_us r 0 4 h23)
    (cut4_6_z_us r 0 2 h16)
    (cut4_8_z_6s r 0 h5)
    (cut2_0_z_8s r 4 h12)
    (cut2_4_z_us r 4 0 h20)
    (cut2_6_z_us r 4 2 h17)
    (cut2_8_z_6s r 4 h7)
    (cut6_0_z_8s r 2 h6)
    (cut6_4_z_us r 2 0 h19)
    (cut6_2_z_us r 2 4 h22)
    (cut6_8_z_us r 2 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_4_z_us r 6 0 h18)
    (cut8_2_z_us r 6 4 h21)
    (cut8_6_z_us r 6 2 h15)

theorem seed23542 (r : Model) : Yes (asgn r) (seeds 23542) :=
  moveClause r 23542 (sparseMask 0x5b01c0037503a703e2056305b105ec072f075b079e090109610a970b230b3330a130a730c730c9313d313f3143314532c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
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
  fiveTest r.q 0 4 2 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_2_9_us r 4 h13)
    (cut0_6_9_us r 2 h9)
    (cut0_9_z_6s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_2_z_us r 0 4 h20)
    (cut4_6_z_us r 0 2 h15)
    (cut4_9_z_6s r 0 h5)
    (cut2_0_z_9s r 4 h12)
    (cut2_4_z_us r 4 0 h18)
    (cut2_6_z_us r 4 2 h16)
    (cut2_9_z_6s r 4 h7)
    (cut6_0_z_9s r 2 h6)
    (cut6_4_z_us r 2 0 h17)
    (cut6_2_z_us r 2 4 h19)
    (cut6_9_z_us r 2 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_4_z_up r 6 0 h23)
    (cut9_2_z_up r 6 4 h22)
    (cut9_6_z_up r 6 2 h24)

theorem seed23543 (r : Model) : Yes (asgn r) (seeds 23543) :=
  moveClause r 23543 (sparseMask 0x5101ab037503bd03d1056305c705db07f3081b084b086d08ef0aa10b230b333095309b30c330c5317131733177317932cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6802 r) rfl
  let h6 := neg h (eq6632 r) rfl
  let h7 := neg h (eq6631 r) rfl
  let h8 := neg h (eq6629 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1039 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 2 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_2_8_us r 4 h13)
    (cut0_7_8_us r 2 h9)
    (cut0_8_z_7s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_2_z_us r 0 4 h23)
    (cut4_7_z_us r 0 2 h16)
    (cut4_8_z_7s r 0 h5)
    (cut2_0_z_8s r 4 h12)
    (cut2_4_z_us r 4 0 h20)
    (cut2_7_z_us r 4 2 h17)
    (cut2_8_z_7s r 4 h7)
    (cut7_0_z_8s r 2 h6)
    (cut7_4_z_us r 2 0 h19)
    (cut7_2_z_us r 2 4 h22)
    (cut7_8_z_us r 2 7 h14)
    (cut8_0_z_us r 7 8 h24)
    (cut8_4_z_us r 7 0 h18)
    (cut8_2_z_us r 7 4 h21)
    (cut8_7_z_us r 7 2 h15)

theorem seed23544 (r : Model) : Yes (asgn r) (seeds 23544) :=
  moveClause r 23544 (sparseMask 0x5b01c0037503bd03e2056305c705ec07f3081b0856090509690aa10b230b3330a130a730c730c9317b317d3181318332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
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
  fiveTest r.q 0 4 2 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_2_9_us r 4 h13)
    (cut0_7_9_us r 2 h9)
    (cut0_9_z_7s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_2_z_us r 0 4 h20)
    (cut4_7_z_us r 0 2 h15)
    (cut4_9_z_7s r 0 h5)
    (cut2_0_z_9s r 4 h12)
    (cut2_4_z_us r 4 0 h18)
    (cut2_7_z_us r 4 2 h16)
    (cut2_9_z_7s r 4 h7)
    (cut7_0_z_9s r 2 h6)
    (cut7_4_z_us r 2 0 h17)
    (cut7_2_z_us r 2 4 h19)
    (cut7_9_z_us r 2 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_4_z_up r 7 0 h23)
    (cut9_2_z_up r 7 4 h22)
    (cut9_7_z_up r 7 2 h24)

theorem seed23545 (r : Model) : Yes (asgn r) (seeds 23545) :=
  moveClause r 23545 (sparseMask 0x65037503bd056305c707f3081b097909cd0aa10b230b3330ad30b330cb30cd31853187318b318d32d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6642 r) rfl
  let h7 := neg h (eq6641 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 0 4 2 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h11)
    (cut0_2_10_us r 4 h13)
    (cut0_7_10_us r 2 h9)
    (cut0_10_z_7s r 10 h8)
    (cut4_0_z_10s r 0 h10)
    (cut4_2_z_us r 0 4 h20)
    (cut4_7_z_us r 0 2 h15)
    (cut4_10_z_7s r 0 h5)
    (cut2_0_z_10s r 4 h12)
    (cut2_4_z_us r 4 0 h18)
    (cut2_7_z_us r 4 2 h16)
    (cut2_10_z_7s r 4 h7)
    (cut7_0_z_10s r 2 h6)
    (cut7_4_z_us r 2 0 h17)
    (cut7_2_z_us r 2 4 h19)
    (cut7_10_z_us r 2 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_2_z_up r 7 4)
    (cut10_7_z_up r 7 2)

theorem seed23546 (r : Model) : Yes (asgn r) (seeds 23546) :=
  moveClause r 23546 (sparseMask 0x5b01aa01c0037503d103e2056305db05ec08a108c508f60909096e0aa90b230b3330a130a730c730c931b731b931bd32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6666 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 2 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h10)
    (cut0_2_9_us r 4 h12)
    (cut0_8_9_us r 2 h8)
    (cut0_9_z_8s r 9 h7)
    (cut4_0_z_9s r 0 h9)
    (cut4_2_z_us r 0 4 h18)
    (cut4_8_z_us r 0 2 h13)
    (cut4_9_z_8s r 0 h5)
    (cut2_0_z_9s r 4 h11)
    (cut2_4_z_us r 4 0 h16)
    (cut2_8_z_us r 4 2 h14)
    (cut2_9_z_8s r 4 h6)
    (cut8_0_z_9p r 2 h19)
    (cut8_4_z_us r 2 0 h15)
    (cut8_2_z_us r 2 4 h17)
    (cut8_9_z_up r 2 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_4_z_up r 8 0 h22)
    (cut9_2_z_up r 8 4 h21)
    (cut9_8_z_up r 8 2 h23)

theorem seed23547 (r : Model) : Yes (asgn r) (seeds 23547) :=
  moveClause r 23547 (sparseMask 0x4701c0037503e2056305ec07c10856092f094b09690aaf0b230b333089308f30bf30c1317b317d318331e931ed32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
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
  fiveTest r.q 0 4 2 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_2_7_us r 4 h15)
    (cut0_9_7_us r 2 h10)
    (cut0_7_z_9s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_2_z_us r 0 4 h20)
    (cut4_9_z_us r 0 2 h17)
    (cut4_7_z_9s r 0 h6)
    (cut2_0_z_7s r 4 h14)
    (cut2_4_z_us r 4 0 h19)
    (cut2_9_z_us r 4 2 h18)
    (cut2_7_z_9s r 4 h8)
    (cut9_0_z_up r 2 7 h21)
    (cut9_4_z_up r 2 0 h23)
    (cut9_2_z_up r 2 4 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_4_9_us r 0 h5)
    (cut7_2_9_us r 4 h7)
    (cut7_9_z_us r 9 2 h16)

theorem seed23548 (r : Model) : Yes (asgn r) (seeds 23548) :=
  moveClause r 23548 (sparseMask 0x5101aa01c0037503d003e2056305da05ec087308f6092f094b096e0aaf0b230b333095309b30c330c531b731b931f132ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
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
  fiveTest r.q 0 4 2 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_2_8_us r 4 h12)
    (cut0_9_8_us r 2 h7)
    (cut0_8_z_9s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_2_z_us r 0 4 h16)
    (cut4_9_z_us r 0 2 h13)
    (cut4_8_z_9s r 0 h5)
    (cut2_0_z_8s r 4 h11)
    (cut2_4_z_us r 4 0 h15)
    (cut2_9_z_us r 4 2 h14)
    (cut2_8_z_9s r 4 h6)
    (cut9_0_z_up r 2 8 h18)
    (cut9_4_z_up r 2 0 h22)
    (cut9_2_z_up r 2 4 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_2_9_up r 4 h19)
    (cut8_9_z_up r 9 2 h24)

theorem seed23549 (r : Model) : Yes (asgn r) (seeds 23549) :=
  moveClause r 23549 (sparseMask 0x3d0375056306ff099d09b509c70ab30b230b33307d308330bb30bd31473149314f3215321932f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 4 2 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_2_6_us r 4 h15)
    (cut0_10_6_us r 2 h10)
    (cut0_6_z_10s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_2_z_us r 0 4 h20)
    (cut4_10_z_us r 0 2 h17)
    (cut4_6_z_10s r 0 h6)
    (cut2_0_z_6s r 4 h14)
    (cut2_4_z_us r 4 0 h19)
    (cut2_10_z_us r 4 2 h18)
    (cut2_6_z_10s r 4 h8)
    (cut10_0_z_up r 2 6)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)
    (cut10_6_z_up r 2 10)
    (cut6_0_10_us r 6 h9)
    (cut6_4_10_us r 0 h5)
    (cut6_2_10_us r 4 h7)
    (cut6_10_z_us r 10 2 h16)

theorem seed23550 (r : Model) : Yes (asgn r) (seeds 23550) :=
  moveClause r 23550 (sparseMask 0x470375056307c7099d09b509cd0ab30b230b333089308f30bf30c131853187318d321d322132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 4 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_2_7_us r 4 h15)
    (cut0_10_7_us r 2 h10)
    (cut0_7_z_10s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_2_z_us r 0 4 h20)
    (cut4_10_z_us r 0 2 h17)
    (cut4_7_z_10s r 0 h6)
    (cut2_0_z_7s r 4 h14)
    (cut2_4_z_us r 4 0 h19)
    (cut2_10_z_us r 4 2 h18)
    (cut2_7_z_10s r 4 h8)
    (cut10_0_z_up r 2 7)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut7_0_10_us r 7 h9)
    (cut7_4_10_us r 0 h5)
    (cut7_2_10_us r 4 h7)
    (cut7_10_z_us r 10 2 h16)

theorem seed23551 (r : Model) : Yes (asgn r) (seeds 23551) :=
  moveClause r 23551 (sparseMask 0x5101a6037503ce056305d80879099d09b509d00ab30b230b333095309b30c330c531bf31c1322532ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 4 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_2_8_us r 4 h12)
    (cut0_10_8_us r 2 h7)
    (cut0_8_z_10s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_2_z_us r 0 4 h16)
    (cut4_10_z_us r 0 2 h13)
    (cut4_8_z_10s r 0 h5)
    (cut2_0_z_8s r 4 h11)
    (cut2_4_z_us r 4 0 h15)
    (cut2_10_z_us r 4 2 h14)
    (cut2_8_z_10s r 4 h6)
    (cut10_0_z_up r 2 8)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut8_0_10_up r 8 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_2_10_up r 4 h18)
    (cut8_10_z_up r 10 2 h20)

theorem seed23552 (r : Model) : Yes (asgn r) (seeds 23552) :=
  moveClause r 23552 (sparseMask 0x5b03750563090f099d09b50ab30b230b3330a130a730c730c931f331f532293301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 4 2 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h10)
    (cut0_2_9_us r 4 h12)
    (cut0_10_9_us r 2 h7)
    (cut0_9_z_10s r 9 h8)
    (cut4_0_z_9s r 0 h9)
    (cut4_2_z_us r 0 4 h16)
    (cut4_10_z_us r 0 2 h13)
    (cut4_9_z_10s r 0 h5)
    (cut2_0_z_9s r 4 h11)
    (cut2_4_z_us r 4 0 h15)
    (cut2_10_z_us r 4 2 h14)
    (cut2_9_z_10s r 4 h6)
    (cut10_0_z_up r 2 9)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)

theorem seed23553 (r : Model) : Yes (asgn r) (seeds 23553) :=
  moveClause r 23553 (sparseMask 0x5101ab047d049704d9057f059905db066d068506c1086508d50aed0b230b413097309d30c330c530f330f530fb323732b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6789 r) rfl
  let h6 := neg h (eq6727 r) rfl
  let h7 := neg h (eq6569 r) rfl
  let h8 := neg h (eq6566 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_3_8_us r 4 h13)
    (cut0_5_8_us r 3 h9)
    (cut0_8_z_5s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_3_z_us r 0 4 h23)
    (cut4_5_z_us r 0 3 h16)
    (cut4_8_z_5s r 0 h5)
    (cut3_0_z_8s r 4 h12)
    (cut3_4_z_us r 4 0 h20)
    (cut3_5_z_us r 4 3 h17)
    (cut3_8_z_5s r 4 h6)
    (cut5_0_z_8s r 3 h7)
    (cut5_4_z_us r 3 0 h19)
    (cut5_3_z_us r 3 4 h22)
    (cut5_8_z_us r 3 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_4_z_us r 5 0 h18)
    (cut8_3_z_us r 5 4 h21)
    (cut8_5_z_us r 5 3 h15)

theorem seed23554 (r : Model) : Yes (asgn r) (seeds 23554) :=
  moveClause r 23554 (sparseMask 0x5b01c0047d049704ea057f059905ec066d068506d008fd09570aed0b230b4130a330a930c730c930fd30ff3105323932b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6728 r) rfl
  let h7 := neg h (eq6574 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 4 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_3_9_us r 4 h13)
    (cut0_5_9_us r 3 h9)
    (cut0_9_z_5s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_3_z_us r 0 4 h20)
    (cut4_5_z_us r 0 3 h15)
    (cut4_9_z_5s r 0 h5)
    (cut3_0_z_9s r 4 h12)
    (cut3_4_z_us r 4 0 h18)
    (cut3_5_z_us r 4 3 h16)
    (cut3_9_z_5s r 4 h6)
    (cut5_0_z_9s r 3 h7)
    (cut5_4_z_us r 3 0 h17)
    (cut5_3_z_us r 3 4 h19)
    (cut5_9_z_us r 3 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_4_z_up r 5 0 h23)
    (cut9_3_z_up r 5 4 h22)
    (cut9_5_z_up r 5 3 h24)

theorem seed23555 (r : Model) : Yes (asgn r) (seeds 23555) :=
  moveClause r 23555 (sparseMask 0x3d018f047d04c5057f05c706ed07810807081b083d0b030b230b41307f308530bb30bd3129312b3131325d325f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_3_6_us r 4 h15)
    (cut0_7_6_us r 3 h10)
    (cut0_6_z_7s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_3_z_us r 0 4 h23)
    (cut4_7_z_us r 0 3 h17)
    (cut4_6_z_7s r 0 h6)
    (cut3_0_z_6s r 4 h14)
    (cut3_4_z_us r 4 0 h21)
    (cut3_7_z_us r 4 3 h18)
    (cut3_6_z_7s r 4 h8)
    (cut7_0_z_us r 3 6 h24)
    (cut7_4_z_us r 3 0 h20)
    (cut7_3_z_us r 3 4 h22)
    (cut7_6_z_us r 3 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_4_7_us r 0 h5)
    (cut6_3_7_us r 4 h7)
    (cut6_7_z_us r 7 3 h16)

theorem seed23556 (r : Model) : Yes (asgn r) (seeds 23556) :=
  moveClause r 23556 (sparseMask 0x5b01c0047d04c504ea057f05c705ec0807081b0856090509690b030b230b4130a330a930c730c9317b317d3183326332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6749 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_3_9_us r 4 h13)
    (cut0_7_9_us r 3 h9)
    (cut0_9_z_7s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_3_z_us r 0 4 h20)
    (cut4_7_z_us r 0 3 h15)
    (cut4_9_z_7s r 0 h5)
    (cut3_0_z_9s r 4 h12)
    (cut3_4_z_us r 4 0 h18)
    (cut3_7_z_us r 4 3 h16)
    (cut3_9_z_7s r 4 h6)
    (cut7_0_z_9s r 3 h7)
    (cut7_4_z_us r 3 0 h17)
    (cut7_3_z_us r 3 4 h19)
    (cut7_9_z_us r 3 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_4_z_up r 7 0 h23)
    (cut9_3_z_up r 7 4 h22)
    (cut9_7_z_up r 7 3 h24)

theorem seed23557 (r : Model) : Yes (asgn r) (seeds 23557) :=
  moveClause r 23557 (sparseMask 0x65047d04c5057f05c70807081b097909cd0b030b230b4130af30b530cb30cd31853187318d326532d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6750 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 0 4 3 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h11)
    (cut0_3_10_us r 4 h13)
    (cut0_7_10_us r 3 h9)
    (cut0_10_z_7s r 10 h8)
    (cut4_0_z_10s r 0 h10)
    (cut4_3_z_us r 0 4 h20)
    (cut4_7_z_us r 0 3 h15)
    (cut4_10_z_7s r 0 h5)
    (cut3_0_z_10s r 4 h12)
    (cut3_4_z_us r 4 0 h18)
    (cut3_7_z_us r 4 3 h16)
    (cut3_10_z_7s r 4 h6)
    (cut7_0_z_10s r 3 h7)
    (cut7_4_z_us r 3 0 h17)
    (cut7_3_z_us r 3 4 h19)
    (cut7_10_z_us r 3 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_3_z_up r 7 4)
    (cut10_7_z_up r 7 3)

theorem seed23558 (r : Model) : Yes (asgn r) (seeds 23558) :=
  moveClause r 23558 (sparseMask 0x3d01ab047d04d9057f05db06f3079108b308c508e30b0b0b230b41307f308530bb30bd31333135313b3273327532d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 3 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_3_6_us r 4 h15)
    (cut0_8_6_us r 3 h10)
    (cut0_6_z_8s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_3_z_us r 0 4 h23)
    (cut4_8_z_us r 0 3 h17)
    (cut4_6_z_8s r 0 h6)
    (cut3_0_z_6s r 4 h14)
    (cut3_4_z_us r 4 0 h21)
    (cut3_8_z_us r 4 3 h18)
    (cut3_6_z_8s r 4 h8)
    (cut8_0_z_us r 3 6 h24)
    (cut8_4_z_us r 3 0 h20)
    (cut8_3_z_us r 3 4 h22)
    (cut8_6_z_us r 3 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_4_8_us r 0 h5)
    (cut6_3_8_us r 4 h7)
    (cut6_8_z_us r 8 3 h16)

theorem seed23559 (r : Model) : Yes (asgn r) (seeds 23559) :=
  moveClause r 23559 (sparseMask 0x4701ab047d04d9057f05db07bb084b08b308c508ef0b0b0b230b41308b309130bf30c13171317331793277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_3_7_us r 4 h15)
    (cut0_8_7_us r 3 h10)
    (cut0_7_z_8s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_3_z_us r 0 4 h23)
    (cut4_8_z_us r 0 3 h17)
    (cut4_7_z_8s r 0 h6)
    (cut3_0_z_7s r 4 h14)
    (cut3_4_z_us r 4 0 h21)
    (cut3_8_z_us r 4 3 h18)
    (cut3_7_z_8s r 4 h8)
    (cut8_0_z_us r 3 7 h24)
    (cut8_4_z_us r 3 0 h20)
    (cut8_3_z_us r 3 4 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_4_8_us r 0 h5)
    (cut7_3_8_us r 4 h7)
    (cut7_8_z_us r 8 3 h16)

theorem seed23560 (r : Model) : Yes (asgn r) (seeds 23560) :=
  moveClause r 23560 (sparseMask 0x4701c0047d04ea057f05ec07c10856093d094b09690b110b230b41308b309130bf30c1317b317d3183328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_3_7_us r 4 h15)
    (cut0_9_7_us r 3 h10)
    (cut0_7_z_9s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_3_z_us r 0 4 h20)
    (cut4_9_z_us r 0 3 h17)
    (cut4_7_z_9s r 0 h6)
    (cut3_0_z_7s r 4 h14)
    (cut3_4_z_us r 4 0 h19)
    (cut3_9_z_us r 4 3 h18)
    (cut3_7_z_9s r 4 h8)
    (cut9_0_z_up r 3 7 h21)
    (cut9_4_z_up r 3 0 h23)
    (cut9_3_z_up r 3 4 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_4_9_us r 0 h5)
    (cut7_3_9_us r 4 h7)
    (cut7_9_z_us r 9 3 h16)

theorem seed23561 (r : Model) : Yes (asgn r) (seeds 23561) :=
  moveClause r 23561 (sparseMask 0x5101aa01c0047d04d804ea057f05da05ec087308f6093d094b096e0b110b230b413097309d30c330c531b731b9329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 3 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_3_8_us r 4 h12)
    (cut0_9_8_us r 3 h7)
    (cut0_8_z_9s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_3_z_us r 0 4 h16)
    (cut4_9_z_us r 0 3 h13)
    (cut4_8_z_9s r 0 h5)
    (cut3_0_z_8s r 4 h11)
    (cut3_4_z_us r 4 0 h15)
    (cut3_9_z_us r 4 3 h14)
    (cut3_8_z_9s r 4 h6)
    (cut9_0_z_up r 3 8 h18)
    (cut9_4_z_up r 3 0 h22)
    (cut9_3_z_up r 3 4 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_3_9_up r 4 h19)
    (cut8_9_z_up r 9 3 h24)

theorem seed23562 (r : Model) : Yes (asgn r) (seeds 23562) :=
  moveClause r 23562 (sparseMask 0x3d047d057f06ff09a909b509c70b150b230b41307f308530bb30bd31473149314f32a332a532f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 0 4 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_3_6_us r 4 h15)
    (cut0_10_6_us r 3 h10)
    (cut0_6_z_10s r 6 h11)
    (cut4_0_z_6s r 0 h12)
    (cut4_3_z_us r 0 4 h20)
    (cut4_10_z_us r 0 3 h17)
    (cut4_6_z_10s r 0 h6)
    (cut3_0_z_6s r 4 h14)
    (cut3_4_z_us r 4 0 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_6_z_10s r 4 h8)
    (cut10_0_z_up r 3 6)
    (cut10_4_z_up r 3 0)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut6_0_10_us r 6 h9)
    (cut6_4_10_us r 0 h5)
    (cut6_3_10_us r 4 h7)
    (cut6_10_z_us r 10 3 h16)

theorem seed23563 (r : Model) : Yes (asgn r) (seeds 23563) :=
  moveClause r 23563 (sparseMask 0x47047d057f07c709a909b509cd0b150b230b41308b309130bf30c131853187318d32a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 0 4 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_3_7_us r 4 h15)
    (cut0_10_7_us r 3 h10)
    (cut0_7_z_10s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_3_z_us r 0 4 h20)
    (cut4_10_z_us r 0 3 h17)
    (cut4_7_z_10s r 0 h6)
    (cut3_0_z_7s r 4 h14)
    (cut3_4_z_us r 4 0 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_7_z_10s r 4 h8)
    (cut10_0_z_up r 3 7)
    (cut10_4_z_up r 3 0)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut7_0_10_us r 7 h9)
    (cut7_4_10_us r 0 h5)
    (cut7_3_10_us r 4 h7)
    (cut7_10_z_us r 10 3 h16)

theorem seed23564 (r : Model) : Yes (asgn r) (seeds 23564) :=
  moveClause r 23564 (sparseMask 0x5101a6047d04d6057f05d8087909a909b509d00b150b230b413097309d30c330c531bf31c132ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h10)
    (cut0_3_8_us r 4 h12)
    (cut0_10_8_us r 3 h7)
    (cut0_8_z_10s r 8 h8)
    (cut4_0_z_8s r 0 h9)
    (cut4_3_z_us r 0 4 h16)
    (cut4_10_z_us r 0 3 h13)
    (cut4_8_z_10s r 0 h5)
    (cut3_0_z_8s r 4 h11)
    (cut3_4_z_us r 4 0 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_8_z_10s r 4 h6)
    (cut10_0_z_up r 3 8)
    (cut10_4_z_up r 3 0)
    (cut10_3_z_up r 3 4)
    (cut10_8_z_up r 3 10)
    (cut8_0_10_up r 8 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_3_10_up r 4 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed23565 (r : Model) : Yes (asgn r) (seeds 23565) :=
  moveClause r 23565 (sparseMask 0x5b047d057f090f09a909b50b150b230b4130a330a930c730c931f331f532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  fiveTest r.q 0 4 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h10)
    (cut0_3_9_us r 4 h12)
    (cut0_10_9_us r 3 h7)
    (cut0_9_z_10s r 9 h8)
    (cut4_0_z_9s r 0 h9)
    (cut4_3_z_us r 0 4 h16)
    (cut4_10_z_us r 0 3 h13)
    (cut4_9_z_10s r 0 h5)
    (cut3_0_z_9s r 4 h11)
    (cut3_4_z_us r 4 0 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_9_z_10s r 4 h6)
    (cut10_0_z_up r 3 9)
    (cut10_4_z_up r 3 0)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)

theorem seed23566 (r : Model) : Yes (asgn r) (seeds 23566) :=
  moveClause r 23566 (sparseMask 0x1170145016d040704af052b059905b106250685069b06e7076f09e90b230b4d307f308530e13233324132433245324732af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6735 r) rfl
  let h7 := neg h (eq6734 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h20)
    (cut0_5_z_us r 3 4 h17)
    (cut0_6_z_5s r 3 h11)
    (cut0_3_z_6s r 3 h13)
    (cut4_0_z_us r 0 3 h24)
    (cut4_5_z_us r 0 4 h16)
    (cut4_6_z_5s r 0 h5)
    (cut4_3_z_6s r 0 h8)
    (cut5_0_z_us r 4 3 h23)
    (cut5_4_z_us r 4 0 h19)
    (cut5_6_z_us r 4 5 h14)
    (cut5_3_z_6s r 4 h6)
    (cut6_0_z_us r 5 3 h22)
    (cut6_4_z_us r 5 0 h18)
    (cut6_5_z_us r 5 4 h15)
    (cut6_3_z_us r 5 6 h21)
    (cut3_0_6_us r 3 h12)
    (cut3_4_6_us r 0 h9)
    (cut3_5_6_us r 4 h7)
    (cut3_6_z_5s r 6 h10)

theorem seed23567 (r : Model) : Yes (asgn r) (seeds 23567) :=
  moveClause r 23567 (sparseMask 0x1170145018f02ff03bd052b059905c70625068506af07b1082d09d10b230b4d3089308f30eb30ef315b315f3163316732b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6623 r) rfl
  let h7 := neg h (eq6621 r) rfl
  let h8 := neg h (eq6619 r) rfl
  let h9 := neg h (eq6617 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h20)
    (cut0_5_z_us r 2 4 h17)
    (cut0_7_z_5s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut4_0_z_us r 0 2 h24)
    (cut4_5_z_us r 0 4 h16)
    (cut4_7_z_5s r 0 h5)
    (cut4_2_z_7s r 0 h8)
    (cut5_0_z_us r 4 2 h23)
    (cut5_4_z_us r 4 0 h19)
    (cut5_7_z_us r 4 5 h14)
    (cut5_2_z_7s r 4 h6)
    (cut7_0_z_us r 5 2 h22)
    (cut7_4_z_us r 5 0 h18)
    (cut7_5_z_us r 5 4 h15)
    (cut7_2_z_us r 5 7 h21)
    (cut2_0_7_us r 2 h12)
    (cut2_4_7_us r 0 h9)
    (cut2_5_7_us r 4 h7)
    (cut2_7_z_5s r 7 h10)

theorem seed23568 (r : Model) : Yes (asgn r) (seeds 23568) :=
  moveClause r 23568 (sparseMask 0x1170145018f040d04c5052b059905c70625068506af07b1082d09e90b230b4d308b309130eb3235325532573259325b32b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6745 r) rfl
  let h7 := neg h (eq6744 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h20)
    (cut0_5_z_us r 3 4 h17)
    (cut0_7_z_5s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut4_0_z_us r 0 3 h24)
    (cut4_5_z_us r 0 4 h16)
    (cut4_7_z_5s r 0 h5)
    (cut4_3_z_7s r 0 h8)
    (cut5_0_z_us r 4 3 h23)
    (cut5_4_z_us r 4 0 h19)
    (cut5_7_z_us r 4 5 h14)
    (cut5_3_z_7s r 4 h6)
    (cut7_0_z_us r 5 3 h22)
    (cut7_4_z_us r 5 0 h18)
    (cut7_5_z_us r 5 4 h15)
    (cut7_3_z_us r 5 7 h21)
    (cut3_0_7_us r 3 h12)
    (cut3_4_7_us r 0 h9)
    (cut3_5_7_us r 4 h7)
    (cut3_7_z_5s r 7 h10)

theorem seed23569 (r : Model) : Yes (asgn r) (seeds 23569) :=
  moveClause r 23569 (sparseMask 0x117014501ab030503d1052b059905db0625068506c1086508d509d10b230b4d3095309b30f530f93199319d31a131a532b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6789 r) rfl
  let h6 := neg h (eq6654 r) rfl
  let h7 := neg h (eq6652 r) rfl
  let h8 := neg h (eq6650 r) rfl
  let h9 := neg h (eq6648 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h20)
    (cut0_5_z_us r 2 4 h17)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut4_0_z_us r 0 2 h24)
    (cut4_5_z_us r 0 4 h16)
    (cut4_8_z_5s r 0 h5)
    (cut4_2_z_8s r 0 h8)
    (cut5_0_z_us r 4 2 h23)
    (cut5_4_z_us r 4 0 h19)
    (cut5_8_z_us r 4 5 h14)
    (cut5_2_z_8s r 4 h6)
    (cut8_0_z_us r 5 2 h22)
    (cut8_4_z_us r 5 0 h18)
    (cut8_5_z_us r 5 4 h15)
    (cut8_2_z_us r 5 8 h21)
    (cut2_0_8_us r 2 h12)
    (cut2_4_8_us r 0 h9)
    (cut2_5_8_us r 4 h7)
    (cut2_8_z_5s r 8 h10)

theorem seed23570 (r : Model) : Yes (asgn r) (seeds 23570) :=
  moveClause r 23570 (sparseMask 0x3d01ab059905db068506c106f30791086508d508e30b230b4d30bb30bd30df30e73133313b32b332d732d9336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_5_6_us r 4 h14)
    (cut0_8_6_5s r h7)
    (cut0_6_z_8s r 6 h12)
    (cut4_0_z_6s r 0 h15)
    (cut4_5_z_us r 0 4 h21)
    (cut4_8_z_5s r 0 h10)
    (cut4_6_z_8s r 0 h9)
    (cut5_0_z_6s r 4 h13)
    (cut5_4_z_us r 4 0 h23)
    (cut5_8_z_us r 4 5 h18)
    (cut5_6_z_8s r 4 h6)
    (cut8_0_z_us r 5 6 h24)
    (cut8_4_z_us r 5 0 h22)
    (cut8_5_z_us r 5 4 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_0_8_us r 6 h11)
    (cut6_4_8_us r 0 h8)
    (cut6_5_8_us r 4 h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed23571 (r : Model) : Yes (asgn r) (seeds 23571) :=
  moveClause r 23571 (sparseMask 0x3d01c0059905ec068506d006f9079e08fd095709610b230b4d30bb30bd30df30e7313d314532b532e732e9337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_5_6_us r 4 h14)
    (cut0_9_6_5s r h7)
    (cut0_6_z_9s r 6 h12)
    (cut4_0_z_6s r 0 h15)
    (cut4_5_z_us r 0 4 h19)
    (cut4_9_z_5s r 0 h10)
    (cut4_6_z_9s r 0 h9)
    (cut5_0_z_6s r 4 h13)
    (cut5_4_z_us r 4 0 h20)
    (cut5_9_z_us r 4 5 h18)
    (cut5_6_z_9s r 4 h6)
    (cut9_0_z_up r 5 6 h21)
    (cut9_4_z_up r 5 0 h22)
    (cut9_5_z_up r 5 4 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_0_9_us r 6 h11)
    (cut6_4_9_us r 0 h8)
    (cut6_5_9_us r 4 h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed23572 (r : Model) : Yes (asgn r) (seeds 23572) :=
  moveClause r 23572 (sparseMask 0x3d0599068506ff097109bf09c70b230b4d30bb30bd30df30e73147314f32b732f732f93389338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTest r.q 0 4 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_5_6_us r 4 h14)
    (cut0_10_6_5s r h7)
    (cut0_6_z_10s r 6 h12)
    (cut4_0_z_6s r 0 h15)
    (cut4_5_z_us r 0 4 h19)
    (cut4_10_z_5s r 0 h10)
    (cut4_6_z_10s r 0 h9)
    (cut5_0_z_6s r 4 h13)
    (cut5_4_z_us r 4 0 h20)
    (cut5_10_z_us r 4 5 h18)
    (cut5_6_z_10s r 4 h6)
    (cut10_0_z_up r 5 6)
    (cut10_4_z_up r 5 0)
    (cut10_5_z_up r 5 4)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h11)
    (cut6_4_10_us r 0 h8)
    (cut6_5_10_us r 4 h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed23573 (r : Model) : Yes (asgn r) (seeds 23573) :=
  moveClause r 23573 (sparseMask 0x690117016d020102670299040704af052b054705b1070307190745075b0a4f0ac30b230b59307f30853111311532413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6582 r) rfl
  let h8 := neg h (eq6580 r) rfl
  let h9 := neg h (eq6510 r) rfl
  let h10 := neg h (eq6507 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 4 6 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h17)
    (cut0_6_z_us r 1 4 h14)
    (cut0_3_z_6s r 1 h10)
    (cut0_1_z_us r 1 3 h21)
    (cut4_0_z_us r 0 1 h23)
    (cut4_6_z_us r 0 4 h11)
    (cut4_3_z_6s r 0 h5)
    (cut4_1_z_us r 0 3 h20)
    (cut6_0_z_us r 4 1 h22)
    (cut6_4_z_us r 4 0 h15)
    (cut6_3_z_us r 4 6 h18)
    (cut6_1_z_us r 4 3 h19)
    (cut3_0_6_us r 1 h9)
    (cut3_4_6_us r 0 h6)
    (cut3_6_z_us r 6 4 h12)
    (cut3_1_6_us r 3 h7)
    (cut1_0_z_us r 3 1 h24)
    (cut1_4_z_us r 3 0 h16)
    (cut1_6_z_us r 3 4 h13)
    (cut1_3_z_6s r 3 h8)

theorem seed23574 (r : Model) : Yes (asgn r) (seeds 23574) :=
  moveClause r 23574 (sparseMask 0x330145016d040704af059905b106250685069b0745075b076f0aed0b230b5930b730b930e1324132433245324733173319) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6840 r) rfl
  let h6 := neg h (eq6839 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6733 r) rfl
  let h10 := neg h (eq6732 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 4 6 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_5_us r 0 h13)
    (cut0_6_5_us r 4 h11)
    (cut0_3_5_6s r h6)
    (cut0_5_z_us r 5 3 h19)
    (cut4_0_z_5s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_3_z_6s r 0 h9)
    (cut4_5_z_us r 0 3 h18)
    (cut6_0_z_us r 4 5 h23)
    (cut6_4_z_us r 4 0 h20)
    (cut6_3_z_us r 4 6 h22)
    (cut6_5_z_us r 4 3 h17)
    (cut3_0_6_5s r h5)
    (cut3_4_6_us r 0 h10)
    (cut3_6_z_us r 6 4 h16)
    (cut3_5_6_us r 3 h8)
    (cut5_0_z_us r 3 5 h24)
    (cut5_4_z_us r 3 0 h21)
    (cut5_6_z_us r 3 4 h14)
    (cut5_3_z_6s r 3 h7)

theorem seed23575 (r : Model) : Yes (asgn r) (seeds 23575) :=
  moveClause r 23575 (sparseMask 0x117016d01df0299052b05b10609069b0703075b076f0a4f0b230b59306f307530d730db30df30e330e73121312532b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h21)
    (cut0_6_z_us r 1 4 h18)
    (cut0_5_z_6s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut4_0_z_us r 0 1 h24)
    (cut4_6_z_us r 0 4 h17)
    (cut4_5_z_6s r 0 h6)
    (cut4_1_z_5s r 0 h12)
    (cut6_0_z_us r 4 1 h23)
    (cut6_4_z_us r 4 0 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_1_z_us r 4 5 h22)
    (cut5_0_6_us r 1 h9)
    (cut5_4_6_us r 0 h5)
    (cut5_6_z_us r 6 4 h16)
    (cut5_1_6_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_4_5_us r 0 h13)
    (cut1_6_5_us r 4 h10)
    (cut1_5_z_6s r 5 h8)

theorem seed23576 (r : Model) : Yes (asgn r) (seeds 23576) :=
  moveClause r 23576 (sparseMask 0x117016d02f303a7052b05b10609069b0703075b076f09d10b230b593071307730d930dd30df30e530e73123312732b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h21)
    (cut0_6_z_us r 2 4 h18)
    (cut0_5_z_6s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut4_0_z_us r 0 2 h24)
    (cut4_6_z_us r 0 4 h17)
    (cut4_5_z_6s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut6_0_z_us r 4 2 h23)
    (cut6_4_z_us r 4 0 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_2_z_us r 4 5 h22)
    (cut5_0_6_us r 2 h9)
    (cut5_4_6_us r 0 h5)
    (cut5_6_z_us r 6 4 h16)
    (cut5_2_6_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_6_5_us r 4 h10)
    (cut2_5_z_6s r 5 h8)

theorem seed23577 (r : Model) : Yes (asgn r) (seeds 23577) :=
  moveClause r 23577 (sparseMask 0x117016d040104af052b05b10609069b0703075b076f09e90b230b593073307930df30e7322f323132333245324732b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_6_z_us r 3 4 h18)
    (cut0_5_z_6s r 3 h13)
    (cut0_3_z_5s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_6_z_us r 0 4 h17)
    (cut4_5_z_6s r 0 h6)
    (cut4_3_z_5s r 0 h10)
    (cut6_0_z_us r 4 3 h23)
    (cut6_4_z_us r 4 0 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_3_z_us r 4 5 h22)
    (cut5_0_6_us r 3 h12)
    (cut5_4_6_us r 0 h5)
    (cut5_6_z_us r 6 4 h16)
    (cut5_3_6_us r 5 h7)
    (cut3_0_5_us r 3 h14)
    (cut3_4_5_us r 0 h11)
    (cut3_6_5_us r 4 h9)
    (cut3_5_z_6s r 5 h8)

theorem seed23578 (r : Model) : Yes (asgn r) (seeds 23578) :=
  moveClause r 23578 (sparseMask 0x47018f05b105c70609069b06af075b076f078107b1083d0b230b5930bf30c130eb3129313132b132b932bb334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6592 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_6_7_us r 4 h12)
    (cut0_5_7_6s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_6_z_us r 0 4 h19)
    (cut4_5_z_6s r 0 h9)
    (cut4_7_z_5s r 0 h10)
    (cut6_0_z_7s r 4 h11)
    (cut6_4_z_us r 4 0 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_7_z_us r 4 5 h16)
    (cut5_0_6_7s r h5)
    (cut5_4_6_us r 0 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_0_z_us r 5 7 h24)
    (cut7_4_z_us r 5 0 h22)
    (cut7_6_z_us r 5 4 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed23579 (r : Model) : Yes (asgn r) (seeds 23579) :=
  moveClause r 23579 (sparseMask 0x5101ab05b105db0609069b06c1075b076f0791086508e30b230b5930c330c530f53133313b32b332b932bb334533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h15)
    (cut0_6_8_us r 4 h12)
    (cut0_5_8_6s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut4_0_z_8s r 0 h14)
    (cut4_6_z_us r 0 4 h19)
    (cut4_5_z_6s r 0 h9)
    (cut4_8_z_5s r 0 h10)
    (cut6_0_z_8s r 4 h11)
    (cut6_4_z_us r 4 0 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_8_z_us r 4 5 h16)
    (cut5_0_6_8s r h5)
    (cut5_4_6_us r 0 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_4_z_us r 5 0 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed23580 (r : Model) : Yes (asgn r) (seeds 23580) :=
  moveClause r 23580 (sparseMask 0x5b01c005b105ec0609069b06d0075b076f079e08fd09610b230b5930c730c930ff313d314532b532b932bb334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6544 r) rfl
  let h15 := neg h (eq6543 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h15)
    (cut0_6_9_us r 4 h12)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut4_0_z_9s r 0 h14)
    (cut4_6_z_us r 0 4 h18)
    (cut4_5_z_6s r 0 h9)
    (cut4_9_z_5s r 0 h10)
    (cut6_0_z_9s r 4 h11)
    (cut6_4_z_us r 4 0 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_9_z_us r 4 5 h16)
    (cut5_0_6_9s r h5)
    (cut5_4_6_us r 0 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut5_9_6_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_4_z_up r 5 0 h22)
    (cut9_6_z_up r 5 4 h24)
    (cut9_5_z_up r 5 6 h23)

theorem seed23581 (r : Model) : Yes (asgn r) (seeds 23581) :=
  moveClause r 23581 (sparseMask 0x6505b10609069b075b076f097109c70b230b5930cb30cd31093147314f32b732b932bb334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 0 4 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h15)
    (cut0_6_10_us r 4 h12)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut4_0_z_10s r 0 h14)
    (cut4_6_z_us r 0 4 h18)
    (cut4_5_z_6s r 0 h9)
    (cut4_10_z_5s r 0 h10)
    (cut6_0_z_10s r 4 h11)
    (cut6_4_z_us r 4 0 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_10_z_us r 4 5 h16)
    (cut5_0_6_10s r h5)
    (cut5_4_6_us r 0 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut5_10_6_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_4_z_up r 5 0)
    (cut10_6_z_up r 5 4)
    (cut10_5_z_up r 5 6)

theorem seed23582 (r : Model) : Yes (asgn r) (seeds 23582) :=
  moveClause r 23582 (sparseMask 0x117016d018f01eb02af052b05b105c70703075b078107b5083d0a4f0b230b593087308d312b312d3159315d3169316d32bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6626 r) rfl
  let h7 := neg h (eq6624 r) rfl
  let h8 := neg h (eq6618 r) rfl
  let h9 := neg h (eq6616 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h20)
    (cut0_6_z_us r 1 4 h17)
    (cut0_7_z_6s r 1 h11)
    (cut0_1_z_7s r 1 h13)
    (cut4_0_z_us r 0 1 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_7_z_6s r 0 h5)
    (cut4_1_z_7s r 0 h8)
    (cut6_0_z_us r 4 1 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut6_1_z_7s r 4 h6)
    (cut7_0_z_us r 6 1 h22)
    (cut7_4_z_us r 6 0 h18)
    (cut7_6_z_us r 6 4 h15)
    (cut7_1_z_us r 6 7 h21)
    (cut1_0_7_us r 1 h12)
    (cut1_4_7_us r 0 h9)
    (cut1_6_7_us r 4 h7)
    (cut1_7_z_6s r 7 h10)

theorem seed23583 (r : Model) : Yes (asgn r) (seeds 23583) :=
  moveClause r 23583 (sparseMask 0x117016d018f02ff03bd052b05b105c70703075b078107b5083d09d10b230b593089308f312b312f315b315f316b316f32bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6627 r) rfl
  let h7 := neg h (eq6625 r) rfl
  let h8 := neg h (eq6619 r) rfl
  let h9 := neg h (eq6617 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h20)
    (cut0_6_z_us r 2 4 h17)
    (cut0_7_z_6s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut4_0_z_us r 0 2 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_7_z_6s r 0 h5)
    (cut4_2_z_7s r 0 h8)
    (cut6_0_z_us r 4 2 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut6_2_z_7s r 4 h6)
    (cut7_0_z_us r 6 2 h22)
    (cut7_4_z_us r 6 0 h18)
    (cut7_6_z_us r 6 4 h15)
    (cut7_2_z_us r 6 7 h21)
    (cut2_0_7_us r 2 h12)
    (cut2_4_7_us r 0 h9)
    (cut2_6_7_us r 4 h7)
    (cut2_7_z_6s r 7 h10)

theorem seed23584 (r : Model) : Yes (asgn r) (seeds 23584) :=
  moveClause r 23584 (sparseMask 0x117016d018f040d04c5052b05b105c70703075b078107b5083d09e90b230b59308b3091312b324932553257325d325f32bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6747 r) rfl
  let h7 := neg h (eq6746 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h20)
    (cut0_6_z_us r 3 4 h17)
    (cut0_7_z_6s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut4_0_z_us r 0 3 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_7_z_6s r 0 h5)
    (cut4_3_z_7s r 0 h8)
    (cut6_0_z_us r 4 3 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut6_3_z_7s r 4 h6)
    (cut7_0_z_us r 6 3 h22)
    (cut7_4_z_us r 6 0 h18)
    (cut7_6_z_us r 6 4 h15)
    (cut7_3_z_us r 6 7 h21)
    (cut3_0_7_us r 3 h12)
    (cut3_4_7_us r 0 h9)
    (cut3_6_7_us r 4 h7)
    (cut3_7_z_6s r 7 h10)

theorem seed23585 (r : Model) : Yes (asgn r) (seeds 23585) :=
  moveClause r 23585 (sparseMask 0x33016d018f05b105c7060f06af075b078107b5083d0b230b5930b730b930e130e930f132bd32c532c73341334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h16)
    (cut0_6_5_us r 4 h14)
    (cut0_7_5_6s r h7)
    (cut0_5_z_7s r 5 h13)
    (cut4_0_z_5s r 0 h15)
    (cut4_6_z_us r 0 4 h19)
    (cut4_7_z_6s r 0 h11)
    (cut4_5_z_7s r 0 h10)
    (cut6_0_z_us r 4 5 h24)
    (cut6_4_z_us r 4 0 h22)
    (cut6_7_z_us r 4 6 h17)
    (cut6_5_z_7s r 4 h5)
    (cut7_0_z_us r 6 5 h23)
    (cut7_4_z_us r 6 0 h21)
    (cut7_6_z_us r 6 4 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_4_7_us r 0 h9)
    (cut5_6_7_us r 4 h6)
    (cut5_7_z_6s r 7 h8)

theorem seed23586 (r : Model) : Yes (asgn r) (seeds 23586) :=
  moveClause r 23586 (sparseMask 0x117016d01ab01f102c3052b05b105db0703075b0791086908e30a4f0b230b5930933099313531373197319b31a731ab32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6657 r) rfl
  let h7 := neg h (eq6655 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h20)
    (cut0_6_z_us r 1 4 h17)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut4_0_z_us r 0 1 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_8_z_6s r 0 h5)
    (cut4_1_z_8s r 0 h8)
    (cut6_0_z_us r 4 1 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_8_z_us r 4 6 h14)
    (cut6_1_z_8s r 4 h6)
    (cut8_0_z_us r 6 1 h22)
    (cut8_4_z_us r 6 0 h18)
    (cut8_6_z_us r 6 4 h15)
    (cut8_1_z_us r 6 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_4_8_us r 0 h9)
    (cut1_6_8_us r 4 h7)
    (cut1_8_z_6s r 8 h10)

theorem seed23587 (r : Model) : Yes (asgn r) (seeds 23587) :=
  moveClause r 23587 (sparseMask 0x117016d01ab030503d1052b05b105db0703075b0791086908e309d10b230b593095309b313531393199319d31a931ad32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6658 r) rfl
  let h7 := neg h (eq6656 r) rfl
  let h8 := neg h (eq6650 r) rfl
  let h9 := neg h (eq6648 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h20)
    (cut0_6_z_us r 2 4 h17)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut4_0_z_us r 0 2 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_8_z_6s r 0 h5)
    (cut4_2_z_8s r 0 h8)
    (cut6_0_z_us r 4 2 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_8_z_us r 4 6 h14)
    (cut6_2_z_8s r 4 h6)
    (cut8_0_z_us r 6 2 h22)
    (cut8_4_z_us r 6 0 h18)
    (cut8_6_z_us r 6 4 h15)
    (cut8_2_z_us r 6 8 h21)
    (cut2_0_8_us r 2 h12)
    (cut2_4_8_us r 0 h9)
    (cut2_6_8_us r 4 h7)
    (cut2_8_z_6s r 8 h10)

theorem seed23588 (r : Model) : Yes (asgn r) (seeds 23588) :=
  moveClause r 23588 (sparseMask 0x117016d01ab041304d9052b05b105db0703075b0791086908e309e90b230b593097309d3135324b326b326d3273327532bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6758 r) rfl
  let h7 := neg h (eq6757 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h20)
    (cut0_6_z_us r 3 4 h17)
    (cut0_8_z_6s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut4_0_z_us r 0 3 h24)
    (cut4_6_z_us r 0 4 h16)
    (cut4_8_z_6s r 0 h5)
    (cut4_3_z_8s r 0 h8)
    (cut6_0_z_us r 4 3 h23)
    (cut6_4_z_us r 4 0 h19)
    (cut6_8_z_us r 4 6 h14)
    (cut6_3_z_8s r 4 h6)
    (cut8_0_z_us r 6 3 h22)
    (cut8_4_z_us r 6 0 h18)
    (cut8_6_z_us r 6 4 h15)
    (cut8_3_z_us r 6 8 h21)
    (cut3_0_8_us r 3 h12)
    (cut3_4_8_us r 0 h9)
    (cut3_6_8_us r 4 h7)
    (cut3_8_z_6s r 8 h10)

theorem seed23589 (r : Model) : Yes (asgn r) (seeds 23589) :=
  moveClause r 23589 (sparseMask 0x33016d01ab05b105db061506c1075b0791086908e30b230b5930b730b930e130f330fb32bf32d332d53345336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h16)
    (cut0_6_5_us r 4 h14)
    (cut0_8_5_6s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut4_0_z_5s r 0 h15)
    (cut4_6_z_us r 0 4 h19)
    (cut4_8_z_6s r 0 h11)
    (cut4_5_z_8s r 0 h10)
    (cut6_0_z_us r 4 5 h24)
    (cut6_4_z_us r 4 0 h22)
    (cut6_8_z_us r 4 6 h17)
    (cut6_5_z_8s r 4 h5)
    (cut8_0_z_us r 6 5 h23)
    (cut8_4_z_us r 6 0 h21)
    (cut8_6_z_us r 6 4 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_4_8_us r 0 h9)
    (cut5_6_8_us r 4 h6)
    (cut5_8_z_6s r 8 h8)

theorem seed23590 (r : Model) : Yes (asgn r) (seeds 23590) :=
  moveClause r 23590 (sparseMask 0x4701ab05b105db075b079107bb084b086908e308ef0b230b5930bf30c1312931313171317932bf32db32dd33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h16)
    (cut0_6_7_us r 4 h14)
    (cut0_8_7_6s r h7)
    (cut0_7_z_8s r 7 h12)
    (cut4_0_z_7s r 0 h15)
    (cut4_6_z_us r 0 4 h21)
    (cut4_8_z_6s r 0 h10)
    (cut4_7_z_8s r 0 h9)
    (cut6_0_z_7s r 4 h13)
    (cut6_4_z_us r 4 0 h23)
    (cut6_8_z_us r 4 6 h18)
    (cut6_7_z_8s r 4 h6)
    (cut8_0_z_us r 6 7 h24)
    (cut8_4_z_us r 6 0 h22)
    (cut8_6_z_us r 6 4 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_0_8_us r 7 h11)
    (cut7_4_8_us r 0 h8)
    (cut7_6_8_us r 4 h5)
    (cut7_8_z_us r 8 6 h17)

theorem seed23591 (r : Model) : Yes (asgn r) (seeds 23591) :=
  moveClause r 23591 (sparseMask 0x6501a605b105db075b0791086908e3097d09d00b230b5930cb30cd3147314f31c132bf32e133f333f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6950 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6795 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h13)
    (cut0_6_10_us r 4 h11)
    (cut0_8_10_6s r h6)
    (cut0_10_z_8s r 10 h9)
    (cut4_0_z_10s r 0 h12)
    (cut4_6_z_us r 0 4 h16)
    (cut4_8_z_6s r 0 h8)
    (cut4_10_z_8s r 0 h7)
    (cut6_0_z_10s r 4 h10)
    (cut6_4_z_us r 4 0 h18)
    (cut6_8_z_us r 4 6 h14)
    (cut6_10_z_8s r 4 h5)
    (cut8_0_z_10p r 6 h19)
    (cut8_4_z_us r 6 0 h17)
    (cut8_6_z_us r 6 4 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_6_z_up r 8 4)
    (cut10_8_z_up r 8 6)

theorem seed23592 (r : Model) : Yes (asgn r) (seeds 23592) :=
  moveClause r 23592 (sparseMask 0x4701c005b105ec075b079e07c108560901096109690b230b5930bf30c131293131317b318332c132eb32ed33f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h16)
    (cut0_6_7_us r 4 h14)
    (cut0_9_7_6s r h7)
    (cut0_7_z_9s r 7 h12)
    (cut4_0_z_7s r 0 h15)
    (cut4_6_z_us r 0 4 h19)
    (cut4_9_z_6s r 0 h10)
    (cut4_7_z_9s r 0 h9)
    (cut6_0_z_7s r 4 h13)
    (cut6_4_z_us r 4 0 h20)
    (cut6_9_z_us r 4 6 h18)
    (cut6_7_z_9s r 4 h6)
    (cut9_0_z_up r 6 7 h21)
    (cut9_4_z_up r 6 0 h22)
    (cut9_6_z_up r 6 4 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_0_9_us r 7 h11)
    (cut7_4_9_us r 0 h8)
    (cut7_6_9_us r 4 h5)
    (cut7_9_z_us r 9 6 h17)

theorem seed23593 (r : Model) : Yes (asgn r) (seeds 23593) :=
  moveClause r 23593 (sparseMask 0x5101aa01c005b105da05ec075b0790079e087308f609010961096e0b230b5930c330c53133313b31b732c132ef33fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTest r.q 0 4 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h13)
    (cut0_6_8_us r 4 h11)
    (cut0_9_8_6s r h6)
    (cut0_8_z_9s r 8 h9)
    (cut4_0_z_8s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_9_z_6s r 0 h8)
    (cut4_8_z_9s r 0 h7)
    (cut6_0_z_8s r 4 h10)
    (cut6_4_z_us r 4 0 h16)
    (cut6_9_z_us r 4 6 h14)
    (cut6_8_z_9s r 4 h5)
    (cut9_0_z_up r 6 8 h18)
    (cut9_4_z_up r 6 0 h20)
    (cut9_6_z_up r 6 4 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_4_9_up r 0 h19)
    (cut8_6_9_up r 4 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed23594 (r : Model) : Yes (asgn r) (seeds 23594) :=
  moveClause r 23594 (sparseMask 0x4705b1075b07c7097509c709cd0b230b5930bf30c1312931313185318d32c332fb32fd340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 0 4 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h16)
    (cut0_6_7_us r 4 h14)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h12)
    (cut4_0_z_7s r 0 h15)
    (cut4_6_z_us r 0 4 h19)
    (cut4_10_z_6s r 0 h10)
    (cut4_7_z_10s r 0 h9)
    (cut6_0_z_7s r 4 h13)
    (cut6_4_z_us r 4 0 h20)
    (cut6_10_z_us r 4 6 h18)
    (cut6_7_z_10s r 4 h6)
    (cut10_0_z_up r 6 7)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h11)
    (cut7_4_10_us r 0 h8)
    (cut7_6_10_us r 4 h5)
    (cut7_10_z_us r 10 6 h17)

theorem seed23595 (r : Model) : Yes (asgn r) (seeds 23595) :=
  moveClause r 23595 (sparseMask 0x5b05b1075b090f097509c70b230b5930c730c9313d314531f332c33301340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTest r.q 0 4 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h13)
    (cut0_6_9_us r 4 h11)
    (cut0_10_9_6s r h6)
    (cut0_9_z_10s r 9 h9)
    (cut4_0_z_9s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_10_z_6s r 0 h8)
    (cut4_9_z_10s r 0 h7)
    (cut6_0_z_9s r 4 h10)
    (cut6_4_z_us r 4 0 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut6_9_z_10s r 4 h5)
    (cut10_0_z_up r 6 9)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)

theorem seed23596 (r : Model) : Yes (asgn r) (seeds 23596) :=
  moveClause r 23596 (sparseMask 0x5b01c001eb02af02d405c705ec07df081b08560913094b09690a490b230b6330c730c93159315d317b317f318334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1318 r) rfl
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
  fiveTest r.q 0 4 7 1 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h13)
    (cut0_7_9_us r 4 h9)
    (cut0_1_9_7s r h6)
    (cut0_9_z_us r 9 1 h16)
    (cut4_0_z_9s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut4_1_z_7s r 0 h10)
    (cut4_9_z_us r 0 1 h15)
    (cut7_0_z_9s r 4 h7)
    (cut7_4_z_us r 4 0 h19)
    (cut7_1_z_us r 4 7 h20)
    (cut7_9_z_us r 4 1 h14)
    (cut1_0_7_9s r h5)
    (cut1_4_7_us r 0 h11)
    (cut1_7_z_us r 7 4 h18)
    (cut1_9_7_us r 1 h8)
    (cut9_0_z_up r 1 9 h21)
    (cut9_4_z_up r 1 0 h23)
    (cut9_7_z_up r 1 4 h24)
    (cut9_1_z_up r 1 7 h22)

theorem seed23597 (r : Model) : Yes (asgn r) (seeds 23597) :=
  moveClause r 23597 (sparseMask 0xa30117018f0315037503bd040d04c5052b056305c707cb07f30807081b09d10ad10b230b63308b30913153315732553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6615 r) rfl
  let h8 := neg h (eq6613 r) rfl
  let h9 := neg h (eq6516 r) rfl
  let h10 := neg h (eq6513 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 4 7 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h17)
    (cut0_7_z_us r 2 4 h14)
    (cut0_3_z_7s r 2 h10)
    (cut0_2_z_us r 2 3 h21)
    (cut4_0_z_us r 0 2 h23)
    (cut4_7_z_us r 0 4 h11)
    (cut4_3_z_7s r 0 h5)
    (cut4_2_z_us r 0 3 h20)
    (cut7_0_z_us r 4 2 h22)
    (cut7_4_z_us r 4 0 h15)
    (cut7_3_z_us r 4 7 h18)
    (cut7_2_z_us r 4 3 h19)
    (cut3_0_7_us r 2 h9)
    (cut3_4_7_us r 0 h6)
    (cut3_7_z_us r 7 4 h12)
    (cut3_2_7_us r 3 h7)
    (cut2_0_z_us r 3 2 h24)
    (cut2_4_z_us r 3 0 h16)
    (cut2_7_z_us r 3 4 h13)
    (cut2_3_z_7s r 3 h8)

theorem seed23598 (r : Model) : Yes (asgn r) (seeds 23598) :=
  moveClause r 23598 (sparseMask 0x5b01c0040d04c504ea05c705ec0807081b08560913094b09690b110b230b6330c730c9317b318332553257326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 7 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h13)
    (cut0_7_9_us r 4 h11)
    (cut0_3_9_7s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut4_0_z_9s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut4_3_z_7s r 0 h8)
    (cut4_9_z_us r 0 3 h15)
    (cut7_0_z_9s r 4 h10)
    (cut7_4_z_us r 4 0 h19)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h14)
    (cut3_0_7_9s r h5)
    (cut3_4_7_us r 0 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut3_9_7_us r 3 h7)
    (cut9_0_z_up r 3 9 h21)
    (cut9_4_z_up r 3 0 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut9_3_z_up r 3 7 h22)

theorem seed23599 (r : Model) : Yes (asgn r) (seeds 23599) :=
  moveClause r 23599 (sparseMask 0x65040d04c505c70807081b098509b509cd0b150b230b6330cb30cd3185318d32553257326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 0 4 7 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h13)
    (cut0_7_10_us r 4 h11)
    (cut0_3_10_7s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut4_0_z_10s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut4_3_z_7s r 0 h8)
    (cut4_10_z_us r 0 3 h15)
    (cut7_0_z_10s r 4 h10)
    (cut7_4_z_us r 4 0 h19)
    (cut7_3_z_us r 4 7 h20)
    (cut7_10_z_us r 4 3 h14)
    (cut3_0_7_10s r h5)
    (cut3_4_7_us r 0 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut3_10_7_us r 3 h7)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_7_z_up r 3 4)
    (cut10_3_z_up r 3 7)

theorem seed23600 (r : Model) : Yes (asgn r) (seeds 23600) :=
  moveClause r 23600 (sparseMask 0x117018f01df02af052b05c7060f06af07cb081b082d0a4f0b230b63306f307530d730db30e930ed30f13161316532c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h21)
    (cut0_7_z_us r 1 4 h18)
    (cut0_5_z_7s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut4_0_z_us r 0 1 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_5_z_7s r 0 h6)
    (cut4_1_z_5s r 0 h12)
    (cut7_0_z_us r 4 1 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_1_z_us r 4 5 h22)
    (cut5_0_7_us r 1 h9)
    (cut5_4_7_us r 0 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut5_1_7_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_4_5_us r 0 h13)
    (cut1_7_5_us r 4 h10)
    (cut1_5_z_7s r 5 h8)

theorem seed23601 (r : Model) : Yes (asgn r) (seeds 23601) :=
  moveClause r 23601 (sparseMask 0x117018f02f303bd052b05c7060f06af07cb081b082d09d10b230b633071307730d930dd30e930ef30f13163316732c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h21)
    (cut0_7_z_us r 2 4 h18)
    (cut0_5_z_7s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut4_0_z_us r 0 2 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_5_z_7s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut7_0_z_us r 4 2 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_2_z_us r 4 5 h22)
    (cut5_0_7_us r 2 h9)
    (cut5_4_7_us r 0 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut5_2_7_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_7_5_us r 4 h10)
    (cut2_5_z_7s r 5 h8)

theorem seed23602 (r : Model) : Yes (asgn r) (seeds 23602) :=
  moveClause r 23602 (sparseMask 0x117018f040104c5052b05c7060f06af07cb081b082d09e90b230b633073307930e930f1322f323132353259325b32c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_7_z_us r 3 4 h18)
    (cut0_5_z_7s r 3 h13)
    (cut0_3_z_5s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_5_z_7s r 0 h6)
    (cut4_3_z_5s r 0 h10)
    (cut7_0_z_us r 4 3 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_3_z_us r 4 5 h22)
    (cut5_0_7_us r 3 h12)
    (cut5_4_7_us r 0 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut5_3_7_us r 5 h7)
    (cut3_0_5_us r 3 h14)
    (cut3_4_5_us r 0 h11)
    (cut3_7_5_us r 4 h9)
    (cut3_5_z_7s r 5 h8)

theorem seed23603 (r : Model) : Yes (asgn r) (seeds 23603) :=
  moveClause r 23603 (sparseMask 0x3d016d018f05b105c7060f06af06e70781081b082d083d0b230b6330bb30bd30e1312b32af32c532c73351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_7_6_us r 4 h12)
    (cut0_5_6_7s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_7_z_us r 0 4 h18)
    (cut4_5_z_7s r 0 h10)
    (cut4_6_z_5s r 0 h11)
    (cut7_0_z_us r 4 6 h23)
    (cut7_4_z_us r 4 0 h21)
    (cut7_5_z_us r 4 7 h20)
    (cut7_6_z_us r 4 5 h19)
    (cut5_0_7_6s r h5)
    (cut5_4_7_us r 0 h9)
    (cut5_7_z_us r 7 4 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_4_z_us r 5 0 h22)
    (cut6_7_z_us r 5 4 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed23604 (r : Model) : Yes (asgn r) (seeds 23604) :=
  moveClause r 23604 (sparseMask 0x5101ab05c705db060f06af06c1081b082d084b086508ef0b230b6330c330c530f53171317932b332c532c7335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h15)
    (cut0_7_8_us r 4 h12)
    (cut0_5_8_7s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut4_0_z_8s r 0 h14)
    (cut4_7_z_us r 0 4 h19)
    (cut4_5_z_7s r 0 h9)
    (cut4_8_z_5s r 0 h10)
    (cut7_0_z_8s r 4 h11)
    (cut7_4_z_us r 4 0 h23)
    (cut7_5_z_us r 4 7 h21)
    (cut7_8_z_us r 4 5 h16)
    (cut5_0_7_8s r h5)
    (cut5_4_7_us r 0 h8)
    (cut5_7_z_us r 7 4 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_4_z_us r 5 0 h22)
    (cut8_7_z_us r 5 4 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed23605 (r : Model) : Yes (asgn r) (seeds 23605) :=
  moveClause r 23605 (sparseMask 0x5b01c005c705ec060f06af06d0081b082d085608fd09690b230b6330c730c930ff317b318332b532c532c7335b343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6544 r) rfl
  let h15 := neg h (eq6543 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h15)
    (cut0_7_9_us r 4 h12)
    (cut0_5_9_7s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut4_0_z_9s r 0 h14)
    (cut4_7_z_us r 0 4 h18)
    (cut4_5_z_7s r 0 h9)
    (cut4_9_z_5s r 0 h10)
    (cut7_0_z_9s r 4 h11)
    (cut7_4_z_us r 4 0 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_9_z_us r 4 5 h16)
    (cut5_0_7_9s r h5)
    (cut5_4_7_us r 0 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_9_7_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_4_z_up r 5 0 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut9_5_z_up r 5 7 h23)

theorem seed23606 (r : Model) : Yes (asgn r) (seeds 23606) :=
  moveClause r 23606 (sparseMask 0x6505c7060f06af081b082d097109cd0b230b6330cb30cd31093185318d32b732c532c7335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 0 4 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h15)
    (cut0_7_10_us r 4 h12)
    (cut0_5_10_7s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut4_0_z_10s r 0 h14)
    (cut4_7_z_us r 0 4 h18)
    (cut4_5_z_7s r 0 h9)
    (cut4_10_z_5s r 0 h10)
    (cut7_0_z_10s r 4 h11)
    (cut7_4_z_us r 4 0 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_10_z_us r 4 5 h16)
    (cut5_0_7_10s r h5)
    (cut5_4_7_us r 0 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_4_z_up r 5 0)
    (cut10_7_z_up r 5 4)
    (cut10_5_z_up r 5 7)

theorem seed23607 (r : Model) : Yes (asgn r) (seeds 23607) :=
  moveClause r 23607 (sparseMask 0x117018f01e502af052b05c706ed078107cb081b083d0a4f0b230b63307b30813119311d3129312d31313169316d32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h21)
    (cut0_7_z_us r 1 4 h18)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut4_0_z_us r 0 1 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_6_z_7s r 0 h6)
    (cut4_1_z_6s r 0 h12)
    (cut7_0_z_us r 4 1 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_1_z_us r 4 6 h22)
    (cut6_0_7_us r 1 h9)
    (cut6_4_7_us r 0 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut6_1_7_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_4_6_us r 0 h13)
    (cut1_7_6_us r 4 h10)
    (cut1_6_z_7s r 6 h8)

theorem seed23608 (r : Model) : Yes (asgn r) (seeds 23608) :=
  moveClause r 23608 (sparseMask 0x117018f02f903bd052b05c706ed078107cb081b083d09d10b230b63307d3083311b311f3129312f3131316b316f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h21)
    (cut0_7_z_us r 2 4 h18)
    (cut0_6_z_7s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut4_0_z_us r 0 2 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_6_z_7s r 0 h6)
    (cut4_2_z_6s r 0 h12)
    (cut7_0_z_us r 4 2 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_2_z_us r 4 6 h22)
    (cut6_0_7_us r 2 h9)
    (cut6_4_7_us r 0 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut6_2_7_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_4_6_us r 0 h13)
    (cut2_7_6_us r 4 h10)
    (cut2_6_z_7s r 6 h8)

theorem seed23609 (r : Model) : Yes (asgn r) (seeds 23609) :=
  moveClause r 23609 (sparseMask 0x117018f040704c5052b05c706ed078107cb081b083d09e90b230b63307f308531293131324132433249325d325f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_7_z_us r 3 4 h18)
    (cut0_6_z_7s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut4_6_z_7s r 0 h6)
    (cut4_3_z_6s r 0 h10)
    (cut7_0_z_us r 4 3 h23)
    (cut7_4_z_us r 4 0 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_3_z_us r 4 6 h22)
    (cut6_0_7_us r 3 h12)
    (cut6_4_7_us r 0 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut6_3_7_us r 6 h7)
    (cut3_0_6_us r 3 h14)
    (cut3_4_6_us r 0 h11)
    (cut3_7_6_us r 4 h9)
    (cut3_6_z_7s r 6 h8)

theorem seed23610 (r : Model) : Yes (asgn r) (seeds 23610) :=
  moveClause r 23610 (sparseMask 0x5101ab05c705db06ed07810791081b083d084b086908ef0b230b6330c330c531353171317932bf32c932cb33df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h15)
    (cut0_7_8_us r 4 h12)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut4_0_z_8s r 0 h14)
    (cut4_7_z_us r 0 4 h19)
    (cut4_6_z_7s r 0 h9)
    (cut4_8_z_6s r 0 h10)
    (cut7_0_z_8s r 4 h11)
    (cut7_4_z_us r 4 0 h23)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h16)
    (cut6_0_7_8s r h5)
    (cut6_4_7_us r 0 h8)
    (cut6_7_z_us r 7 4 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_0_z_us r 6 8 h24)
    (cut8_4_z_us r 6 0 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed23611 (r : Model) : Yes (asgn r) (seeds 23611) :=
  moveClause r 23611 (sparseMask 0x117018f01ab041304d9052b05c705db07cb081b084b086d08ef09e90b230b633097309d31733261326b326d3277327932cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6802 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1039 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h20)
    (cut0_7_z_us r 3 4 h17)
    (cut0_8_z_7s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut4_0_z_us r 0 3 h24)
    (cut4_7_z_us r 0 4 h16)
    (cut4_8_z_7s r 0 h5)
    (cut4_3_z_8s r 0 h8)
    (cut7_0_z_us r 4 3 h23)
    (cut7_4_z_us r 4 0 h19)
    (cut7_8_z_us r 4 7 h14)
    (cut7_3_z_8s r 4 h6)
    (cut8_0_z_us r 7 3 h22)
    (cut8_4_z_us r 7 0 h18)
    (cut8_7_z_us r 7 4 h15)
    (cut8_3_z_us r 7 8 h21)
    (cut3_0_8_us r 3 h12)
    (cut3_4_8_us r 0 h9)
    (cut3_7_8_us r 4 h7)
    (cut3_8_z_7s r 8 h10)

theorem seed23612 (r : Model) : Yes (asgn r) (seeds 23612) :=
  moveClause r 23612 (sparseMask 0x3d018f01ab05c705db06f30791081b084b086d08ef0b230b6330bb30bd312b3133313b32cd32d732d933df33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_7_6_us r 4 h14)
    (cut0_8_6_7s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut4_0_z_6s r 0 h15)
    (cut4_7_z_us r 0 4 h19)
    (cut4_8_z_7s r 0 h11)
    (cut4_6_z_8s r 0 h10)
    (cut7_0_z_us r 4 6 h24)
    (cut7_4_z_us r 4 0 h22)
    (cut7_8_z_us r 4 7 h17)
    (cut7_6_z_8s r 4 h5)
    (cut8_0_z_us r 7 6 h23)
    (cut8_4_z_us r 7 0 h21)
    (cut8_7_z_us r 7 4 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_0_8_us r 6 h12)
    (cut6_4_8_us r 0 h9)
    (cut6_7_8_us r 4 h6)
    (cut6_8_z_7s r 8 h8)

theorem seed23613 (r : Model) : Yes (asgn r) (seeds 23613) :=
  moveClause r 23613 (sparseMask 0x5b01aa01c005c705db05ec081b084b0856086d08ef08f609090968096e0b230b6330c730c9317b318331b932cd32df344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h12)
    (cut0_7_9_us r 4 h10)
    (cut0_8_9_7s r h5)
    (cut0_9_z_8s r 9 h8)
    (cut4_0_z_9s r 0 h11)
    (cut4_7_z_us r 0 4 h15)
    (cut4_8_z_7s r 0 h7)
    (cut4_9_z_8s r 0 h6)
    (cut7_0_z_9s r 4 h9)
    (cut7_4_z_us r 4 0 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_9_z_8p r 4 h23)
    (cut8_0_z_9p r 7 h18)
    (cut8_4_z_us r 7 0 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut9_0_z_up r 8 9 h19)
    (cut9_4_z_up r 8 0 h20)
    (cut9_7_z_up r 8 4 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed23614 (r : Model) : Yes (asgn r) (seeds 23614) :=
  moveClause r 23614 (sparseMask 0x6501a605c705db081b084b086d08ef097d09cc09d00b230b6330cb30cd3185318d31c132cd32e13451) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h12)
    (cut0_7_10_us r 4 h10)
    (cut0_8_10_7s r h5)
    (cut0_10_z_8s r 10 h8)
    (cut4_0_z_10s r 0 h11)
    (cut4_7_z_us r 0 4 h15)
    (cut4_8_z_7s r 0 h7)
    (cut4_10_z_8s r 0 h6)
    (cut7_0_z_10s r 4 h9)
    (cut7_4_z_us r 4 0 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_10_z_8p r 4 h19)
    (cut8_0_z_10p r 7 h18)
    (cut8_4_z_us r 7 0 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed23615 (r : Model) : Yes (asgn r) (seeds 23615) :=
  moveClause r 23615 (sparseMask 0x117018f01c0041904ea052b05c705ec07cb081b08560905096909e90b230b6330a330a9317d326332833285328f329132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h18)
    (cut0_7_z_us r 3 4 h16)
    (cut0_9_z_7s r 3 h11)
    (cut0_3_z_9s r 3 h13)
    (cut4_0_z_us r 0 3 h20)
    (cut4_7_z_us r 0 4 h15)
    (cut4_9_z_7s r 0 h5)
    (cut4_3_z_9s r 0 h8)
    (cut7_0_z_us r 4 3 h19)
    (cut7_4_z_us r 4 0 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut7_3_z_9s r 4 h6)
    (cut9_0_z_up r 7 3 h21)
    (cut9_4_z_up r 7 0 h23)
    (cut9_7_z_up r 7 4 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut3_0_9_us r 3 h12)
    (cut3_4_9_us r 0 h9)
    (cut3_7_9_us r 4 h7)
    (cut3_9_z_7s r 9 h10)

theorem seed23616 (r : Model) : Yes (asgn r) (seeds 23616) :=
  moveClause r 23616 (sparseMask 0x33018f01c005c705ec061b06d0081b0856090509690b230b6330b730b930eb30fd310532cf32e332e5335b337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h16)
    (cut0_7_5_us r 4 h14)
    (cut0_9_5_7s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut4_0_z_5s r 0 h15)
    (cut4_7_z_us r 0 4 h18)
    (cut4_9_z_7s r 0 h11)
    (cut4_5_z_9s r 0 h10)
    (cut7_0_z_us r 4 5 h20)
    (cut7_4_z_us r 4 0 h19)
    (cut7_9_z_us r 4 7 h17)
    (cut7_5_z_9s r 4 h5)
    (cut9_0_z_up r 7 5 h21)
    (cut9_4_z_up r 7 0 h22)
    (cut9_7_z_up r 7 4 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut5_0_9_us r 5 h12)
    (cut5_4_9_us r 0 h9)
    (cut5_7_9_us r 4 h6)
    (cut5_9_z_7s r 9 h8)

theorem seed23617 (r : Model) : Yes (asgn r) (seeds 23617) :=
  moveClause r 23617 (sparseMask 0x3d018f01c005c705ec06f9079e081b0856090509690b230b6330bb30bd312b313d314532cf32e732e933e333f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_7_6_us r 4 h14)
    (cut0_9_6_7s r h7)
    (cut0_6_z_9s r 6 h13)
    (cut4_0_z_6s r 0 h15)
    (cut4_7_z_us r 0 4 h18)
    (cut4_9_z_7s r 0 h11)
    (cut4_6_z_9s r 0 h10)
    (cut7_0_z_us r 4 6 h20)
    (cut7_4_z_us r 4 0 h19)
    (cut7_9_z_us r 4 7 h17)
    (cut7_6_z_9s r 4 h5)
    (cut9_0_z_up r 7 6 h21)
    (cut9_4_z_up r 7 0 h22)
    (cut9_7_z_up r 7 4 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_0_9_us r 6 h12)
    (cut6_4_9_us r 0 h9)
    (cut6_7_9_us r 4 h6)
    (cut6_9_z_7s r 9 h8)

theorem seed23618 (r : Model) : Yes (asgn r) (seeds 23618) :=
  moveClause r 23618 (sparseMask 0x5101aa01c005c705da05ec081b084a0856087308ee08f609050969096e0b230b6330c330c53171317931b732cf32ef3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_7_8_us r 4 h10)
    (cut0_9_8_7s r h5)
    (cut0_8_z_9s r 8 h8)
    (cut4_0_z_8s r 0 h11)
    (cut4_7_z_us r 0 4 h14)
    (cut4_9_z_7s r 0 h7)
    (cut4_8_z_9s r 0 h6)
    (cut7_0_z_8s r 4 h9)
    (cut7_4_z_us r 4 0 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_8_z_9p r 4 h22)
    (cut9_0_z_up r 7 8 h17)
    (cut9_4_z_up r 7 0 h19)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_4_9_up r 0 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed23619 (r : Model) : Yes (asgn r) (seeds 23619) :=
  moveClause r 23619 (sparseMask 0x6505c705ec081b085609050969098109ca0b230b6330cb30cd3185318d31f532cf32f13455) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 4 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h12)
    (cut0_7_10_us r 4 h10)
    (cut0_9_10_7s r h5)
    (cut0_10_z_9s r 10 h8)
    (cut4_0_z_10s r 0 h11)
    (cut4_7_z_us r 0 4 h14)
    (cut4_9_z_7s r 0 h7)
    (cut4_10_z_9s r 0 h6)
    (cut7_0_z_10s r 4 h9)
    (cut7_4_z_us r 4 0 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_10_z_9p r 4 h18)
    (cut9_0_z_10p r 7)
    (cut9_4_z_up r 7 0 h16)
    (cut9_7_z_up r 7 4 h17)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed23620 (r : Model) : Yes (asgn r) (seeds 23620) :=
  moveClause r 23620 (sparseMask 0x117018f041f052b05c707cb081b097909cd09e90b230b6330af30b531873265329b329d32a732a932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h18)
    (cut0_7_z_us r 3 4 h16)
    (cut0_10_z_7s r 3 h11)
    (cut0_3_z_10s r 3 h13)
    (cut4_0_z_us r 0 3 h20)
    (cut4_7_z_us r 0 4 h15)
    (cut4_10_z_7s r 0 h5)
    (cut4_3_z_10s r 0 h8)
    (cut7_0_z_us r 4 3 h19)
    (cut7_4_z_us r 4 0 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut7_3_z_10s r 4 h6)
    (cut10_0_z_up r 7 3)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)
    (cut10_3_z_up r 7 10)
    (cut3_0_10_us r 3 h12)
    (cut3_4_10_us r 0 h9)
    (cut3_7_10_us r 4 h7)
    (cut3_10_z_7s r 10 h10)

theorem seed23621 (r : Model) : Yes (asgn r) (seeds 23621) :=
  moveClause r 23621 (sparseMask 0x3d018f05c706ff081b097909cd0b230b6330bb30bd312b3147314f32d132f732f933e7340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h16)
    (cut0_7_6_us r 4 h14)
    (cut0_10_6_7s r h7)
    (cut0_6_z_10s r 6 h13)
    (cut4_0_z_6s r 0 h15)
    (cut4_7_z_us r 0 4 h18)
    (cut4_10_z_7s r 0 h11)
    (cut4_6_z_10s r 0 h10)
    (cut7_0_z_us r 4 6 h20)
    (cut7_4_z_us r 4 0 h19)
    (cut7_10_z_us r 4 7 h17)
    (cut7_6_z_10s r 4 h5)
    (cut10_0_z_up r 7 6)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h12)
    (cut6_4_10_us r 0 h9)
    (cut6_7_10_us r 4 h6)
    (cut6_10_z_7s r 10 h8)

theorem seed23622 (r : Model) : Yes (asgn r) (seeds 23622) :=
  moveClause r 23622 (sparseMask 0x5101a605c705d8081b0848087908ec097909cd09d00b230b6330c330c53171317931bf32d132ff3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_7_8_us r 4 h10)
    (cut0_10_8_7s r h5)
    (cut0_8_z_10s r 8 h8)
    (cut4_0_z_8s r 0 h11)
    (cut4_7_z_us r 0 4 h14)
    (cut4_10_z_7s r 0 h7)
    (cut4_8_z_10s r 0 h6)
    (cut7_0_z_8s r 4 h9)
    (cut7_4_z_us r 4 0 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_8_z_10p r 4 h19)
    (cut10_0_z_up r 7 8)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h16)
    (cut8_4_10_up r 0 h17)
    (cut8_7_10_up r 4 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed23623 (r : Model) : Yes (asgn r) (seeds 23623) :=
  moveClause r 23623 (sparseMask 0x5b05c7081b090f0966097909cd0b230b6330c730c9317b318331f332d133013459) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 4 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h12)
    (cut0_7_9_us r 4 h10)
    (cut0_10_9_7s r h5)
    (cut0_9_z_10s r 9 h8)
    (cut4_0_z_9s r 0 h11)
    (cut4_7_z_us r 0 4 h14)
    (cut4_10_z_7s r 0 h7)
    (cut4_9_z_10s r 0 h6)
    (cut7_0_z_9s r 4 h9)
    (cut7_4_z_us r 4 0 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_9_z_10p r 4 h16)
    (cut10_0_z_up r 7 9)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed23624 (r : Model) : Yes (asgn r) (seeds 23624) :=
  moveClause r 23624 (sparseMask 0x69011701ab0201026702c3030503d1052b054705db087d088f08a108c50a4f0a5f0b230b6b3095309b3199319d32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6650 r) rfl
  let h8 := neg h (eq6648 r) rfl
  let h9 := neg h (eq6521 r) rfl
  let h10 := neg h (eq6518 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 4 8 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h17)
    (cut0_8_z_us r 1 4 h14)
    (cut0_2_z_8s r 1 h10)
    (cut0_1_z_us r 1 2 h21)
    (cut4_0_z_us r 0 1 h23)
    (cut4_8_z_us r 0 4 h11)
    (cut4_2_z_8s r 0 h7)
    (cut4_1_z_us r 0 2 h20)
    (cut8_0_z_us r 4 1 h22)
    (cut8_4_z_us r 4 0 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_1_z_us r 4 2 h19)
    (cut2_0_8_us r 1 h9)
    (cut2_4_8_us r 0 h8)
    (cut2_8_z_us r 8 4 h12)
    (cut2_1_8_us r 2 h5)
    (cut1_0_z_us r 2 1 h24)
    (cut1_4_z_us r 2 0 h16)
    (cut1_8_z_us r 2 4 h13)
    (cut1_2_z_8s r 2 h6)

theorem seed23625 (r : Model) : Yes (asgn r) (seeds 23625) :=
  moveClause r 23625 (sparseMask 0x69011701ab0201026702c3041304d9052b054705db087d088f08b308c50a4f0ac30b230b6b3097309d318f3193326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6645 r) rfl
  let h8 := neg h (eq6643 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6519 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 4 8 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h17)
    (cut0_8_z_us r 1 4 h14)
    (cut0_3_z_8s r 1 h10)
    (cut0_1_z_us r 1 3 h21)
    (cut4_0_z_us r 0 1 h23)
    (cut4_8_z_us r 0 4 h11)
    (cut4_3_z_8s r 0 h5)
    (cut4_1_z_us r 0 3 h20)
    (cut8_0_z_us r 4 1 h22)
    (cut8_4_z_us r 4 0 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_1_z_us r 4 3 h19)
    (cut3_0_8_us r 1 h9)
    (cut3_4_8_us r 0 h6)
    (cut3_8_z_us r 8 4 h12)
    (cut3_1_8_us r 3 h7)
    (cut1_0_z_us r 3 1 h24)
    (cut1_4_z_us r 3 0 h16)
    (cut1_8_z_us r 3 4 h13)
    (cut1_3_z_8s r 3 h8)

theorem seed23626 (r : Model) : Yes (asgn r) (seeds 23626) :=
  moveClause r 23626 (sparseMask 0x3d016d01ab041304d905b105db0703075b079108b308c508e30af90b230b6b30bb30bd3135326b326d3273327533b133b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6917 r) rfl
  let h6 := neg h (eq6916 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 8 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_8_6_us r 4 h11)
    (cut0_3_6_8s r h6)
    (cut0_6_z_us r 6 3 h19)
    (cut4_0_z_6s r 0 h12)
    (cut4_8_z_us r 0 4 h15)
    (cut4_3_z_8s r 0 h9)
    (cut4_6_z_us r 0 3 h18)
    (cut8_0_z_us r 4 6 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_6_z_us r 4 3 h17)
    (cut3_0_8_6s r h5)
    (cut3_4_8_us r 0 h10)
    (cut3_8_z_us r 8 4 h16)
    (cut3_6_8_us r 3 h8)
    (cut6_0_z_us r 3 6 h24)
    (cut6_4_z_us r 3 0 h21)
    (cut6_8_z_us r 3 4 h14)
    (cut6_3_z_8s r 3 h7)

theorem seed23627 (r : Model) : Yes (asgn r) (seeds 23627) :=
  moveClause r 23627 (sparseMask 0x47018f01ab041304d905c705db07cb081b084b08b308c508ef0b030b230b6b30bf30c13173326b326d32773279341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_8_7_us r 4 h11)
    (cut0_3_7_8s r h6)
    (cut0_7_z_us r 7 3 h19)
    (cut4_0_z_7s r 0 h12)
    (cut4_8_z_us r 0 4 h15)
    (cut4_3_z_8s r 0 h9)
    (cut4_7_z_us r 0 3 h18)
    (cut8_0_z_us r 4 7 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_7_z_us r 4 3 h17)
    (cut3_0_8_7s r h5)
    (cut3_4_8_us r 0 h10)
    (cut3_8_z_us r 8 4 h16)
    (cut3_7_8_us r 3 h8)
    (cut7_0_z_us r 3 7 h24)
    (cut7_4_z_us r 3 0 h21)
    (cut7_8_z_us r 3 4 h14)
    (cut7_3_z_8s r 3 h7)

theorem seed23628 (r : Model) : Yes (asgn r) (seeds 23628) :=
  moveClause r 23628 (sparseMask 0x11701ab02f303d1052b05db061506c1087d08c508d509d10b230b6b3071307730d930dd30f330f930fb31a131a532d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h21)
    (cut0_8_z_us r 2 4 h18)
    (cut0_5_z_8s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut4_0_z_us r 0 2 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_5_z_8s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut8_0_z_us r 4 2 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut8_2_z_us r 4 5 h22)
    (cut5_0_8_us r 2 h9)
    (cut5_4_8_us r 0 h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_2_8_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_8_5_us r 4 h10)
    (cut2_5_z_8s r 5 h8)

theorem seed23629 (r : Model) : Yes (asgn r) (seeds 23629) :=
  moveClause r 23629 (sparseMask 0x11701ab040104d9052b05db061506c1087d08c508d509e90b230b6b3073307930f330fb322f32313237326f327132d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6756 r) rfl
  let h8 := neg h (eq6755 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_8_z_us r 3 4 h18)
    (cut0_5_z_8s r 3 h13)
    (cut0_3_z_5s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_5_z_8s r 0 h6)
    (cut4_3_z_5s r 0 h10)
    (cut8_0_z_us r 4 3 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut8_3_z_us r 4 5 h22)
    (cut5_0_8_us r 3 h12)
    (cut5_4_8_us r 0 h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_3_8_us r 5 h7)
    (cut3_0_5_us r 3 h14)
    (cut3_4_5_us r 0 h11)
    (cut3_8_5_us r 4 h9)
    (cut3_5_z_8s r 5 h8)

theorem seed23630 (r : Model) : Yes (asgn r) (seeds 23630) :=
  moveClause r 23630 (sparseMask 0x3d016d01ab05b105db061506c106e7079108c508d508e30b230b6b30bb30bd30e1313532af32d332d53363336533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_8_6_us r 4 h12)
    (cut0_5_6_8s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_8_z_us r 0 4 h18)
    (cut4_5_z_8s r 0 h10)
    (cut4_6_z_5s r 0 h11)
    (cut8_0_z_us r 4 6 h23)
    (cut8_4_z_us r 4 0 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_6_z_us r 4 5 h19)
    (cut5_0_8_6s r h5)
    (cut5_4_8_us r 0 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_6_8_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_4_z_us r 5 0 h22)
    (cut6_8_z_us r 5 4 h16)
    (cut6_5_z_8s r 5 h7)

theorem seed23631 (r : Model) : Yes (asgn r) (seeds 23631) :=
  moveClause r 23631 (sparseMask 0x47018f01ab05c705db061506c107b1084b08c508d508ef0b230b6b30bf30c130eb317332b132d332d53369336b34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_8_7_us r 4 h12)
    (cut0_5_7_8s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_8_z_us r 0 4 h18)
    (cut4_5_z_8s r 0 h10)
    (cut4_7_z_5s r 0 h11)
    (cut8_0_z_us r 4 7 h23)
    (cut8_4_z_us r 4 0 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_7_z_us r 4 5 h19)
    (cut5_0_8_7s r h5)
    (cut5_4_8_us r 0 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_0_z_us r 5 7 h24)
    (cut7_4_z_us r 5 0 h22)
    (cut7_8_z_us r 5 4 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed23632 (r : Model) : Yes (asgn r) (seeds 23632) :=
  moveClause r 23632 (sparseMask 0x5b01aa01c005db05ec061506c106d008c508d508f608fd096e0b230b6b30c730c930ff31b732b532d332d5336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h14)
    (cut0_8_9_us r 4 h11)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut4_0_z_9s r 0 h13)
    (cut4_8_z_us r 0 4 h16)
    (cut4_5_z_8s r 0 h9)
    (cut4_9_z_5s r 0 h10)
    (cut8_0_z_9p r 4 h19)
    (cut8_4_z_us r 4 0 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut5_0_8_9s r h5)
    (cut5_4_8_us r 0 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_0_z_up r 5 9 h20)
    (cut9_4_z_up r 5 0 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed23633 (r : Model) : Yes (asgn r) (seeds 23633) :=
  moveClause r 23633 (sparseMask 0x11701ab01e502c3052b05db06f30791087d08c508e30a4f0b230b6b307b30813119311d31333137313b31a731ab32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h21)
    (cut0_8_z_us r 1 4 h18)
    (cut0_6_z_8s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut4_0_z_us r 0 1 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_6_z_8s r 0 h6)
    (cut4_1_z_6s r 0 h12)
    (cut8_0_z_us r 4 1 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut8_1_z_us r 4 6 h22)
    (cut6_0_8_us r 1 h9)
    (cut6_4_8_us r 0 h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_1_8_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_4_6_us r 0 h13)
    (cut1_8_6_us r 4 h10)
    (cut1_6_z_8s r 6 h8)

theorem seed23634 (r : Model) : Yes (asgn r) (seeds 23634) :=
  moveClause r 23634 (sparseMask 0x11701ab02f903d1052b05db06f30791087d08c508e309d10b230b6b307d3083311b311f31333139313b31a931ad32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6656 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h21)
    (cut0_8_z_us r 2 4 h18)
    (cut0_6_z_8s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut4_0_z_us r 0 2 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_6_z_8s r 0 h6)
    (cut4_2_z_6s r 0 h12)
    (cut8_0_z_us r 4 2 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut8_2_z_us r 4 6 h22)
    (cut6_0_8_us r 2 h9)
    (cut6_4_8_us r 0 h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_2_8_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_4_6_us r 0 h13)
    (cut2_8_6_us r 4 h10)
    (cut2_6_z_8s r 6 h8)

theorem seed23635 (r : Model) : Yes (asgn r) (seeds 23635) :=
  moveClause r 23635 (sparseMask 0x11701ab040704d9052b05db06f30791087d08c508e309e90b230b6b307f30853133313b32413243324b3273327532d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_8_z_us r 3 4 h18)
    (cut0_6_z_8s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_6_z_8s r 0 h6)
    (cut4_3_z_6s r 0 h10)
    (cut8_0_z_us r 4 3 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut8_3_z_us r 4 6 h22)
    (cut6_0_8_us r 3 h12)
    (cut6_4_8_us r 0 h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_3_8_us r 6 h7)
    (cut3_0_6_us r 3 h14)
    (cut3_4_6_us r 0 h11)
    (cut3_8_6_us r 4 h9)
    (cut3_6_z_8s r 6 h8)

theorem seed23636 (r : Model) : Yes (asgn r) (seeds 23636) :=
  moveClause r 23636 (sparseMask 0x3301ab05db060906c106f3079108c508e30b230b6b30b730b930df30e730f5313b32b932bb32d732d93343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h18)
    (cut0_8_5_us r 4 h14)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut4_0_z_5s r 0 h17)
    (cut4_8_z_us r 0 4 h20)
    (cut4_6_z_8s r 0 h10)
    (cut4_5_z_6s r 0 h12)
    (cut8_0_z_us r 4 5 h24)
    (cut8_4_z_us r 4 0 h23)
    (cut8_6_z_us r 4 8 h21)
    (cut8_5_z_us r 4 6 h22)
    (cut6_0_8_us r 5 h13)
    (cut6_4_8_us r 0 h9)
    (cut6_8_z_us r 8 4 h19)
    (cut6_5_8_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_4_6_us r 0 h11)
    (cut5_8_6_us r 4 h7)
    (cut5_6_z_8s r 6 h6)

theorem seed23637 (r : Model) : Yes (asgn r) (seeds 23637) :=
  moveClause r 23637 (sparseMask 0x47018f01ab05c705db06f3079107b5084b08c508e308ef0b230b6b30bf30c1312b317332bd32d732d933eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_8_7_us r 4 h12)
    (cut0_6_7_8s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_8_z_us r 0 4 h18)
    (cut4_6_z_8s r 0 h10)
    (cut4_7_z_6s r 0 h11)
    (cut8_0_z_us r 4 7 h23)
    (cut8_4_z_us r 4 0 h21)
    (cut8_6_z_us r 4 8 h20)
    (cut8_7_z_us r 4 6 h19)
    (cut6_0_8_7s r h5)
    (cut6_4_8_us r 0 h9)
    (cut6_8_z_us r 8 4 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_0_z_us r 6 7 h24)
    (cut7_4_z_us r 6 0 h22)
    (cut7_8_z_us r 6 4 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed23638 (r : Model) : Yes (asgn r) (seeds 23638) :=
  moveClause r 23638 (sparseMask 0x5b01aa01c005db05ec06f30791079e08c508e308f60901096e0b230b6b30c730c9313f31b732c132d732d933f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h14)
    (cut0_8_9_us r 4 h11)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut4_0_z_9s r 0 h13)
    (cut4_8_z_us r 0 4 h16)
    (cut4_6_z_8s r 0 h9)
    (cut4_9_z_6s r 0 h10)
    (cut8_0_z_9p r 4 h19)
    (cut8_4_z_us r 4 0 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_4_8_us r 0 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_0_z_up r 6 9 h20)
    (cut9_4_z_up r 6 0 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed23639 (r : Model) : Yes (asgn r) (seeds 23639) :=
  moveClause r 23639 (sparseMask 0x11701ab01eb02c3052b05db07bb084b087d08c508ef0a4f0b230b6b3087308d3159315d31713175317931af31b332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h21)
    (cut0_8_z_us r 1 4 h18)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut4_0_z_us r 0 1 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_7_z_8s r 0 h6)
    (cut4_1_z_7s r 0 h12)
    (cut8_0_z_us r 4 1 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut8_1_z_us r 4 7 h22)
    (cut7_0_8_us r 1 h9)
    (cut7_4_8_us r 0 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut7_1_8_us r 7 h7)
    (cut1_0_7_us r 1 h14)
    (cut1_4_7_us r 0 h13)
    (cut1_8_7_us r 4 h10)
    (cut1_7_z_8s r 7 h8)

theorem seed23640 (r : Model) : Yes (asgn r) (seeds 23640) :=
  moveClause r 23640 (sparseMask 0x11701ab040d04d9052b05db07bb084b087d08c508ef09e90b230b6b308b3091317131793255325732613277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h21)
    (cut0_8_z_us r 3 4 h18)
    (cut0_7_z_8s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut4_0_z_us r 0 3 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut4_7_z_8s r 0 h6)
    (cut4_3_z_7s r 0 h10)
    (cut8_0_z_us r 4 3 h23)
    (cut8_4_z_us r 4 0 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut8_3_z_us r 4 7 h22)
    (cut7_0_8_us r 3 h12)
    (cut7_4_8_us r 0 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut7_3_8_us r 7 h7)
    (cut3_0_7_us r 3 h14)
    (cut3_4_7_us r 0 h11)
    (cut3_8_7_us r 4 h9)
    (cut3_7_z_8s r 7 h8)

theorem seed23641 (r : Model) : Yes (asgn r) (seeds 23641) :=
  moveClause r 23641 (sparseMask 0x3d01ab05db06ed079107bb084b08c508ef0b230b6b30bb30bd312931313135317932c932cb32db32dd33dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6538 r) rfl
  let h18 := neg h (eq6537 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 4 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h18)
    (cut0_8_6_us r 4 h14)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut4_0_z_6s r 0 h17)
    (cut4_8_z_us r 0 4 h20)
    (cut4_7_z_8s r 0 h10)
    (cut4_6_z_7s r 0 h12)
    (cut8_0_z_us r 4 6 h24)
    (cut8_4_z_us r 4 0 h23)
    (cut8_7_z_us r 4 8 h21)
    (cut8_6_z_us r 4 7 h22)
    (cut7_0_8_us r 6 h13)
    (cut7_4_8_us r 0 h9)
    (cut7_8_z_us r 8 4 h19)
    (cut7_6_8_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_4_7_us r 0 h11)
    (cut6_8_7_us r 4 h7)
    (cut6_7_z_8s r 7 h6)

theorem seed23642 (r : Model) : Yes (asgn r) (seeds 23642) :=
  moveClause r 23642 (sparseMask 0x5b018e01aa01c005db05ec07bb084b085608c508ef08f609050968096e0b230b6b30c730c9317d31b732cf32db32dd3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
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
  fiveTest r.q 0 4 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h12)
    (cut0_8_9_us r 4 h9)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut4_0_z_9s r 0 h11)
    (cut4_8_z_us r 0 4 h14)
    (cut4_7_z_8s r 0 h7)
    (cut4_9_z_7s r 0 h8)
    (cut8_0_z_9p r 4 h18)
    (cut8_4_z_us r 4 0 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut7_0_8_9p r h17)
    (cut7_4_8_us r 0 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_0_z_up r 7 9 h19)
    (cut9_4_z_up r 7 0 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed23643 (r : Model) : Yes (asgn r) (seeds 23643) :=
  moveClause r 23643 (sparseMask 0x65018a01a605db07bb084b08c508ef097909cc09d00b230b6b30cb30cd318731bf32d132db32dd3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTest r.q 0 4 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h12)
    (cut0_8_10_us r 4 h9)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut4_0_z_10s r 0 h11)
    (cut4_8_z_us r 0 4 h14)
    (cut4_7_z_8s r 0 h7)
    (cut4_10_z_7s r 0 h8)
    (cut8_0_z_10p r 4 h18)
    (cut8_4_z_us r 4 0 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut7_0_8_10p r h17)
    (cut7_4_8_us r 0 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)

theorem seed23644 (r : Model) : Yes (asgn r) (seeds 23644) :=
  moveClause r 23644 (sparseMask 0x11701ab01c001f702c202d4052b05db05ec087d08c508f60909096e0a4f0b230b6b309f30a531b931bb31cf31d331ef32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h16)
    (cut0_8_z_us r 1 4 h14)
    (cut0_9_z_8s r 1 h10)
    (cut0_1_z_9s r 1 h12)
    (cut4_0_z_us r 0 1 h18)
    (cut4_8_z_us r 0 4 h13)
    (cut4_9_z_8s r 0 h5)
    (cut4_1_z_9s r 0 h7)
    (cut8_0_z_us r 4 1 h17)
    (cut8_4_z_us r 4 0 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_1_z_9p r 4 h20)
    (cut9_0_z_up r 8 1 h19)
    (cut9_4_z_up r 8 0 h22)
    (cut9_8_z_up r 8 4 h23)
    (cut9_1_z_up r 8 9 h21)
    (cut1_0_9_us r 1 h11)
    (cut1_4_9_us r 0 h8)
    (cut1_8_9_us r 4 h6)
    (cut1_9_z_8s r 9 h9)

theorem seed23645 (r : Model) : Yes (asgn r) (seeds 23645) :=
  moveClause r 23645 (sparseMask 0x11701ab01c0041904d804ea052b05db05ec087d08c508f60909096e09e90b230b6b30a330a931b9327b32833285329332df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h16)
    (cut0_8_z_us r 3 4 h14)
    (cut0_9_z_8s r 3 h10)
    (cut0_3_z_9s r 3 h12)
    (cut4_0_z_us r 0 3 h18)
    (cut4_8_z_us r 0 4 h13)
    (cut4_9_z_8s r 0 h5)
    (cut4_3_z_9s r 0 h7)
    (cut8_0_z_us r 4 3 h17)
    (cut8_4_z_us r 4 0 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_3_z_9p r 4 h20)
    (cut9_0_z_up r 8 3 h19)
    (cut9_4_z_up r 8 0 h22)
    (cut9_8_z_up r 8 4 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_0_9_us r 3 h11)
    (cut3_4_9_us r 0 h8)
    (cut3_8_9_us r 4 h6)
    (cut3_9_z_8s r 9 h9)

theorem seed23646 (r : Model) : Yes (asgn r) (seeds 23646) :=
  moveClause r 23646 (sparseMask 0x4701ab01c005db05ec07c1084a085608c508ee08f609090968096e0b230b6b30bf30c13173317b318332df32eb32ed3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_8_7_us r 4 h11)
    (cut0_9_7_8s r h5)
    (cut0_7_z_9s r 7 h10)
    (cut4_0_z_7s r 0 h12)
    (cut4_8_z_us r 0 4 h14)
    (cut4_9_z_8s r 0 h8)
    (cut4_7_z_9s r 0 h7)
    (cut8_0_z_us r 4 7 h16)
    (cut8_4_z_us r 4 0 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_7_z_9p r 4 h19)
    (cut9_0_z_up r 8 7 h17)
    (cut9_4_z_up r 8 0 h18)
    (cut9_8_z_up r 8 4 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_0_9_us r 7 h9)
    (cut7_4_9_us r 0 h6)
    (cut7_8_9_up r 4 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed23647 (r : Model) : Yes (asgn r) (seeds 23647) :=
  moveClause r 23647 (sparseMask 0x6501a605db05ec08c508f60909096e09810b230b6b30cb30cd31bf31f532df32f13487) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7023 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq212 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h11)
    (cut0_8_10_us r 4 h9)
    (cut0_9_10_8s r h5)
    (cut0_10_z_9s r 10 h8)
    (cut4_0_z_10s r 0 h10)
    (cut4_8_z_us r 0 4 h12)
    (cut4_9_z_8s r 0 h7)
    (cut4_10_z_9s r 0 h6)
    (cut8_0_z_10p r 4 h14)
    (cut8_4_z_us r 4 0 h13)
    (cut8_9_z_up r 4 8 h17)
    (cut8_10_z_9p r 4)
    (cut9_0_z_10p r 8)
    (cut9_4_z_up r 8 0 h15)
    (cut9_8_z_up r 8 4 h16)
    (cut9_10_z_up r 8 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)

theorem seed23648 (r : Model) : Yes (asgn r) (seeds 23648) :=
  moveClause r 23648 (sparseMask 0x11701ab041f04d6052b05db087d08c5097d09d009e90b230b6b30af30b531c1327d329b329d32ab32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h16)
    (cut0_8_z_us r 3 4 h14)
    (cut0_10_z_8s r 3 h10)
    (cut0_3_z_10s r 3 h12)
    (cut4_0_z_us r 0 3 h18)
    (cut4_8_z_us r 0 4 h13)
    (cut4_10_z_8s r 0 h5)
    (cut4_3_z_10s r 0 h7)
    (cut8_0_z_us r 4 3 h17)
    (cut8_4_z_us r 4 0 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_3_z_10p r 4 h19)
    (cut10_0_z_up r 8 3)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_3_z_up r 8 10)
    (cut3_0_10_us r 3 h11)
    (cut3_4_10_us r 0 h8)
    (cut3_8_10_us r 4 h6)
    (cut3_10_z_8s r 10 h9)

theorem seed23649 (r : Model) : Yes (asgn r) (seeds 23649) :=
  moveClause r 23649 (sparseMask 0x3301ab05db062106be08c5097d09d00b230b6b30b730b930f53107310f32e132f332f5337333953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6903 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h15)
    (cut0_8_5_us r 4 h13)
    (cut0_10_5_8s r h6)
    (cut0_5_z_10s r 5 h12)
    (cut4_0_z_5s r 0 h14)
    (cut4_8_z_us r 0 4 h16)
    (cut4_10_z_8s r 0 h10)
    (cut4_5_z_10s r 0 h9)
    (cut8_0_z_us r 4 5 h18)
    (cut8_4_z_us r 4 0 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut8_5_z_10p r 4 h19)
    (cut10_0_z_up r 8 5)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_5_z_up r 8 10)
    (cut5_0_10_us r 5 h11)
    (cut5_4_10_us r 0 h8)
    (cut5_8_10_us r 4 h5)
    (cut5_10_z_8s r 10 h7)

theorem seed23650 (r : Model) : Yes (asgn r) (seeds 23650) :=
  moveClause r 23650 (sparseMask 0x3d01ab05db06ff078e08c5097d09d00b230b6b30bb30bd31353147314f32e132f732f933f5340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_8_6_us r 4 h13)
    (cut0_10_6_8s r h6)
    (cut0_6_z_10s r 6 h12)
    (cut4_0_z_6s r 0 h14)
    (cut4_8_z_us r 0 4 h16)
    (cut4_10_z_8s r 0 h10)
    (cut4_6_z_10s r 0 h9)
    (cut8_0_z_us r 4 6 h18)
    (cut8_4_z_us r 4 0 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut8_6_z_10p r 4 h19)
    (cut10_0_z_up r 8 6)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut6_0_10_us r 6 h11)
    (cut6_4_10_us r 0 h8)
    (cut6_8_10_us r 4 h5)
    (cut6_10_z_8s r 10 h7)

theorem seed23651 (r : Model) : Yes (asgn r) (seeds 23651) :=
  moveClause r 23651 (sparseMask 0x4701ab05db07c7084808c508ec097d09cc09d00b230b6b30bf30c131733185318d32e132fb32fd3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_8_7_us r 4 h11)
    (cut0_10_7_8s r h5)
    (cut0_7_z_10s r 7 h10)
    (cut4_0_z_7s r 0 h12)
    (cut4_8_z_us r 0 4 h14)
    (cut4_10_z_8s r 0 h8)
    (cut4_7_z_10s r 0 h7)
    (cut8_0_z_us r 4 7 h16)
    (cut8_4_z_us r 4 0 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h17)
    (cut10_0_z_up r 8 7)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_0_10_us r 7 h9)
    (cut7_4_10_us r 0 h6)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed23652 (r : Model) : Yes (asgn r) (seeds 23652) :=
  moveClause r 23652 (sparseMask 0x5b01aa05db08c5090f097d09d00b230b6b30c730c931b731f332e133013489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_8_9_us r 4 h9)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h8)
    (cut4_0_z_9s r 0 h10)
    (cut4_8_z_us r 0 4 h12)
    (cut4_10_z_8s r 0 h7)
    (cut4_9_z_10s r 0 h6)
    (cut8_0_z_9p r 4 h14)
    (cut8_4_z_us r 4 0 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_0_z_up r 8 9)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed23653 (r : Model) : Yes (asgn r) (seeds 23653) :=
  moveClause r 23653 (sparseMask 0x69011701c00201026702d4030b03e2052b054705ec09130921092f094b0a4f0a5f0b230b7130a130a731d131d5327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6524 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h16)
    (cut0_9_z_us r 1 4 h14)
    (cut0_2_z_9s r 1 h10)
    (cut0_1_z_us r 1 2 h18)
    (cut4_0_z_us r 0 1 h19)
    (cut4_9_z_us r 0 4 h11)
    (cut4_2_z_9s r 0 h7)
    (cut4_1_z_us r 0 2 h17)
    (cut9_0_z_up r 4 1 h21)
    (cut9_4_z_up r 4 0 h24)
    (cut9_2_z_up r 4 9 h23)
    (cut9_1_z_up r 4 2 h22)
    (cut2_0_9_us r 1 h9)
    (cut2_4_9_us r 0 h8)
    (cut2_9_z_us r 9 4 h12)
    (cut2_1_9_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_4_z_us r 2 0 h15)
    (cut1_9_z_us r 2 4 h13)
    (cut1_2_z_9s r 2 h6)

theorem seed23654 (r : Model) : Yes (asgn r) (seeds 23654) :=
  moveClause r 23654 (sparseMask 0xdd011701c0030b03e20423047d04ea052b057f05ec0913092f093d094b09e90a6d0b230b7130a130a731c931cd31d131d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6678 r) rfl
  let h6 := neg h (eq6676 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6672 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6524 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_z_us r 3 0 h16)
    (cut0_9_z_us r 3 4 h14)
    (cut0_2_z_9s r 3 h10)
    (cut0_3_z_us r 3 2 h18)
    (cut4_0_z_us r 0 3 h19)
    (cut4_9_z_us r 0 4 h11)
    (cut4_2_z_9s r 0 h5)
    (cut4_3_z_us r 0 2 h17)
    (cut9_0_z_up r 4 3 h21)
    (cut9_4_z_up r 4 0 h24)
    (cut9_2_z_up r 4 9 h22)
    (cut9_3_z_up r 4 2 h23)
    (cut2_0_9_us r 3 h9)
    (cut2_4_9_us r 0 h6)
    (cut2_9_z_us r 9 4 h13)
    (cut2_3_9_us r 2 h8)
    (cut3_0_z_us r 2 3 h20)
    (cut3_4_z_us r 2 0 h15)
    (cut3_9_z_us r 2 4 h12)
    (cut3_2_z_9s r 2 h7)

theorem seed23655 (r : Model) : Yes (asgn r) (seeds 23655) :=
  moveClause r 23655 (sparseMask 0x3d016d01c0030b03e205b105ec0703075b079e092f094b09610a970b230b7130bb30bd313f31d131d531e131e533a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6686 r) rfl
  let h8 := neg h (eq6684 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 9 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_9_6_us r 4 h11)
    (cut0_2_6_9s r h6)
    (cut0_6_z_us r 6 2 h18)
    (cut4_0_z_6s r 0 h12)
    (cut4_9_z_us r 0 4 h15)
    (cut4_2_z_9s r 0 h9)
    (cut4_6_z_us r 0 2 h17)
    (cut9_0_z_up r 4 6 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut9_6_z_up r 4 2 h24)
    (cut2_0_9_6s r h5)
    (cut2_4_9_us r 0 h10)
    (cut2_9_z_us r 9 4 h16)
    (cut2_6_9_us r 2 h8)
    (cut6_0_z_us r 2 6 h20)
    (cut6_4_z_us r 2 0 h19)
    (cut6_9_z_us r 2 4 h14)
    (cut6_2_z_9s r 2 h7)

theorem seed23656 (r : Model) : Yes (asgn r) (seeds 23656) :=
  moveClause r 23656 (sparseMask 0x69011701c00201026702d4041904ea052b054705ec09130921093d094b0a4f0ac30b230b7130a330a931c731cb32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6673 r) rfl
  let h8 := neg h (eq6671 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h16)
    (cut0_9_z_us r 1 4 h14)
    (cut0_3_z_9s r 1 h10)
    (cut0_1_z_us r 1 3 h18)
    (cut4_0_z_us r 0 1 h19)
    (cut4_9_z_us r 0 4 h11)
    (cut4_3_z_9s r 0 h5)
    (cut4_1_z_us r 0 3 h17)
    (cut9_0_z_up r 4 1 h21)
    (cut9_4_z_up r 4 0 h24)
    (cut9_3_z_up r 4 9 h23)
    (cut9_1_z_up r 4 3 h22)
    (cut3_0_9_us r 1 h9)
    (cut3_4_9_us r 0 h6)
    (cut3_9_z_us r 9 4 h12)
    (cut3_1_9_us r 3 h7)
    (cut1_0_z_us r 3 1 h20)
    (cut1_4_z_us r 3 0 h15)
    (cut1_9_z_us r 3 4 h13)
    (cut1_3_z_9s r 3 h8)

theorem seed23657 (r : Model) : Yes (asgn r) (seeds 23657) :=
  moveClause r 23657 (sparseMask 0xa3011701c00315037503e2041904ea052b056305ec0913092f093d094b09d10ad10b230b7130a330a931c931cd32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6672 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h16)
    (cut0_9_z_us r 2 4 h14)
    (cut0_3_z_9s r 2 h10)
    (cut0_2_z_us r 2 3 h18)
    (cut4_0_z_us r 0 2 h19)
    (cut4_9_z_us r 0 4 h11)
    (cut4_3_z_9s r 0 h5)
    (cut4_2_z_us r 0 3 h17)
    (cut9_0_z_up r 4 2 h21)
    (cut9_4_z_up r 4 0 h24)
    (cut9_3_z_up r 4 9 h23)
    (cut9_2_z_up r 4 3 h22)
    (cut3_0_9_us r 2 h9)
    (cut3_4_9_us r 0 h6)
    (cut3_9_z_us r 9 4 h12)
    (cut3_2_9_us r 3 h7)
    (cut2_0_z_us r 3 2 h20)
    (cut2_4_z_us r 3 0 h15)
    (cut2_9_z_us r 3 4 h13)
    (cut2_3_z_9s r 3 h8)

theorem seed23658 (r : Model) : Yes (asgn r) (seeds 23658) :=
  moveClause r 23658 (sparseMask 0x47018f01c0041904ea05c705ec07cb081b0856093d094b09690b030b230b7130bf30c1317d32833285328f329134233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_9_7_us r 4 h11)
    (cut0_3_7_9s r h6)
    (cut0_7_z_us r 7 3 h18)
    (cut4_0_z_7s r 0 h12)
    (cut4_9_z_us r 0 4 h15)
    (cut4_3_z_9s r 0 h9)
    (cut4_7_z_us r 0 3 h17)
    (cut9_0_z_up r 4 7 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut9_7_z_up r 4 3 h24)
    (cut3_0_9_7s r h5)
    (cut3_4_9_us r 0 h10)
    (cut3_9_z_us r 9 4 h16)
    (cut3_7_9_us r 3 h8)
    (cut7_0_z_us r 3 7 h20)
    (cut7_4_z_us r 3 0 h19)
    (cut7_9_z_us r 3 4 h14)
    (cut7_3_z_9s r 3 h7)

theorem seed23659 (r : Model) : Yes (asgn r) (seeds 23659) :=
  moveClause r 23659 (sparseMask 0x5101ab01c0041904d804ea05db05ec087d08c508f6093d094b096e0b0b0b230b7130c330c531b932833285329334633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_9_8_us r 4 h10)
    (cut0_3_8_9s r h6)
    (cut0_8_z_us r 8 3 h16)
    (cut4_0_z_8s r 0 h11)
    (cut4_9_z_us r 0 4 h13)
    (cut4_3_z_9s r 0 h8)
    (cut4_8_z_us r 0 3 h15)
    (cut9_0_z_up r 4 8 h19)
    (cut9_4_z_up r 4 0 h22)
    (cut9_3_z_up r 4 9 h21)
    (cut9_8_z_up r 4 3 h23)
    (cut3_0_9_8s r h5)
    (cut3_4_9_us r 0 h9)
    (cut3_9_z_us r 9 4 h14)
    (cut3_8_9_us r 3 h7)
    (cut8_0_z_us r 3 8 h18)
    (cut8_4_z_us r 3 0 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut8_3_z_9p r 3 h20)

theorem seed23660 (r : Model) : Yes (asgn r) (seeds 23660) :=
  moveClause r 23660 (sparseMask 0x11701c001df02d4052b05ec061b06d00913094b09570a4f0b230b71306f307530d730db30fd3101310531d731db32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 4 9 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h19)
    (cut0_9_z_us r 1 4 h18)
    (cut0_5_z_9s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut4_0_z_us r 0 1 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_5_z_9s r 0 h6)
    (cut4_1_z_5s r 0 h12)
    (cut9_0_z_up r 4 1 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut9_1_z_up r 4 5 h22)
    (cut5_0_9_us r 1 h9)
    (cut5_4_9_us r 0 h5)
    (cut5_9_z_us r 9 4 h16)
    (cut5_1_9_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_4_5_us r 0 h13)
    (cut1_9_5_us r 4 h10)
    (cut1_5_z_9s r 5 h8)

theorem seed23661 (r : Model) : Yes (asgn r) (seeds 23661) :=
  moveClause r 23661 (sparseMask 0x11701c002f303e2052b05ec061b06d00913094b095709d10b230b713071307730d930dd30fd3103310531d931dd32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 4 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h19)
    (cut0_9_z_us r 2 4 h18)
    (cut0_5_z_9s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut4_0_z_us r 0 2 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_5_z_9s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut9_0_z_up r 4 2 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut9_2_z_up r 4 5 h22)
    (cut5_0_9_us r 2 h9)
    (cut5_4_9_us r 0 h5)
    (cut5_9_z_us r 9 4 h16)
    (cut5_2_9_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_9_5_us r 4 h10)
    (cut2_5_z_9s r 5 h8)

theorem seed23662 (r : Model) : Yes (asgn r) (seeds 23662) :=
  moveClause r 23662 (sparseMask 0x3d016d01c005b105ec061b06d006e7079e094b095709610b230b7130bb30bd30e1313f32af32e332e53377337933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_9_6_us r 4 h12)
    (cut0_5_6_9s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_9_z_us r 0 4 h18)
    (cut4_5_z_9s r 0 h10)
    (cut4_6_z_5s r 0 h11)
    (cut9_0_z_up r 4 6 h21)
    (cut9_4_z_up r 4 0 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_6_z_up r 4 5 h24)
    (cut5_0_9_6s r h5)
    (cut5_4_9_us r 0 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_0_z_us r 5 6 h20)
    (cut6_4_z_us r 5 0 h19)
    (cut6_9_z_us r 5 4 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed23663 (r : Model) : Yes (asgn r) (seeds 23663) :=
  moveClause r 23663 (sparseMask 0x47018f01c005c705ec061b06d007b10856094b095709690b230b7130bf30c130eb317d32b132e332e5337d337f343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_9_7_us r 4 h12)
    (cut0_5_7_9s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_9_z_us r 0 4 h18)
    (cut4_5_z_9s r 0 h10)
    (cut4_7_z_5s r 0 h11)
    (cut9_0_z_up r 4 7 h21)
    (cut9_4_z_up r 4 0 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_7_z_up r 4 5 h24)
    (cut5_0_9_7s r h5)
    (cut5_4_9_us r 0 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_4_z_us r 5 0 h19)
    (cut7_9_z_us r 5 4 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed23664 (r : Model) : Yes (asgn r) (seeds 23664) :=
  moveClause r 23664 (sparseMask 0x5101ab01c005db05ec061b06c006d0086508f6094b0957096e0b230b7130c330c530f531b932b332e332e5338334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h14)
    (cut0_9_8_us r 4 h11)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h12)
    (cut4_0_z_8s r 0 h13)
    (cut4_9_z_us r 0 4 h16)
    (cut4_5_z_9s r 0 h9)
    (cut4_8_z_5s r 0 h10)
    (cut9_0_z_up r 4 8 h19)
    (cut9_4_z_up r 4 0 h20)
    (cut9_5_z_up r 4 9 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_4_9_us r 0 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_0_z_us r 5 8 h18)
    (cut8_4_z_us r 5 0 h17)
    (cut8_9_z_up r 5 4 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed23665 (r : Model) : Yes (asgn r) (seeds 23665) :=
  moveClause r 23665 (sparseMask 0x11701c001e502d4052b05ec06f9079e0913094b09610a4f0b230b71307b30813119311d313d3141314531df31e332e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 9 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h19)
    (cut0_9_z_us r 1 4 h18)
    (cut0_6_z_9s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut4_0_z_us r 0 1 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_6_z_9s r 0 h6)
    (cut4_1_z_6s r 0 h12)
    (cut9_0_z_up r 4 1 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut9_1_z_up r 4 6 h22)
    (cut6_0_9_us r 1 h9)
    (cut6_4_9_us r 0 h5)
    (cut6_9_z_us r 9 4 h16)
    (cut6_1_9_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_4_6_us r 0 h13)
    (cut1_9_6_us r 4 h10)
    (cut1_6_z_9s r 6 h8)

theorem seed23666 (r : Model) : Yes (asgn r) (seeds 23666) :=
  moveClause r 23666 (sparseMask 0x47018f01c005c705ec06f9079e07b50856094b096109690b230b7130bf30c1312b317d32bd32e732e933f933fb34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_9_7_us r 4 h12)
    (cut0_6_7_9s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_9_z_us r 0 4 h18)
    (cut4_6_z_9s r 0 h10)
    (cut4_7_z_6s r 0 h11)
    (cut9_0_z_up r 4 7 h21)
    (cut9_4_z_up r 4 0 h22)
    (cut9_6_z_up r 4 9 h23)
    (cut9_7_z_up r 4 6 h24)
    (cut6_0_9_7s r h5)
    (cut6_4_9_us r 0 h9)
    (cut6_9_z_us r 9 4 h17)
    (cut6_7_9_us r 6 h8)
    (cut7_0_z_us r 6 7 h20)
    (cut7_4_z_us r 6 0 h19)
    (cut7_9_z_us r 6 4 h16)
    (cut7_6_z_9s r 6 h7)

theorem seed23667 (r : Model) : Yes (asgn r) (seeds 23667) :=
  moveClause r 23667 (sparseMask 0x5101ab01c005db05ec06f90790079e086908f6094b0961096e0b230b7130c330c5313531b932bf32e732e933ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h14)
    (cut0_9_8_us r 4 h11)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut4_0_z_8s r 0 h13)
    (cut4_9_z_us r 0 4 h16)
    (cut4_6_z_9s r 0 h9)
    (cut4_8_z_6s r 0 h10)
    (cut9_0_z_up r 4 8 h19)
    (cut9_4_z_up r 4 0 h20)
    (cut9_6_z_up r 4 9 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_4_9_us r 0 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_4_z_us r 6 0 h17)
    (cut8_9_z_up r 6 4 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed23668 (r : Model) : Yes (asgn r) (seeds 23668) :=
  moveClause r 23668 (sparseMask 0x6505ec06f9079e094b096109750b230b7130cb30cd314931f332c332e732e93403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 4 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h14)
    (cut0_9_10_us r 4 h11)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut4_0_z_10s r 0 h13)
    (cut4_9_z_us r 0 4 h16)
    (cut4_6_z_9s r 0 h9)
    (cut4_10_z_6s r 0 h10)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut6_0_9_10s r h5)
    (cut6_4_9_us r 0 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed23669 (r : Model) : Yes (asgn r) (seeds 23669) :=
  moveClause r 23669 (sparseMask 0x11701c002ff03e2052b05ec07c108560913094b096909d10b230b713089308f315b315f317b3181318331e931ed32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h19)
    (cut0_9_z_us r 2 4 h18)
    (cut0_7_z_9s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut4_0_z_us r 0 2 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_7_z_9s r 0 h6)
    (cut4_2_z_7s r 0 h12)
    (cut9_0_z_up r 4 2 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut9_2_z_up r 4 7 h22)
    (cut7_0_9_us r 2 h9)
    (cut7_4_9_us r 0 h5)
    (cut7_9_z_us r 9 4 h16)
    (cut7_2_9_us r 7 h7)
    (cut2_0_7_us r 2 h14)
    (cut2_4_7_us r 0 h13)
    (cut2_9_7_us r 4 h10)
    (cut2_7_z_9s r 7 h8)

theorem seed23670 (r : Model) : Yes (asgn r) (seeds 23670) :=
  moveClause r 23670 (sparseMask 0x11701c0040d04ea052b05ec07c108560913094b096909e90b230b71308b3091317b3183325532573263328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h19)
    (cut0_9_z_us r 3 4 h18)
    (cut0_7_z_9s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut4_0_z_us r 0 3 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_7_z_9s r 0 h6)
    (cut4_3_z_7s r 0 h10)
    (cut9_0_z_up r 4 3 h21)
    (cut9_4_z_up r 4 0 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut7_0_9_us r 3 h12)
    (cut7_4_9_us r 0 h5)
    (cut7_9_z_us r 9 4 h16)
    (cut7_3_9_us r 7 h7)
    (cut3_0_7_us r 3 h14)
    (cut3_4_7_us r 0 h11)
    (cut3_9_7_us r 4 h9)
    (cut3_7_z_9s r 7 h8)

theorem seed23671 (r : Model) : Yes (asgn r) (seeds 23671) :=
  moveClause r 23671 (sparseMask 0x3d01c005ec06ed079e07c10856094b09690b230b7130bb30bd31293131313f318332c932cb32eb32ed33e133e333f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6538 r) rfl
  let h18 := neg h (eq6537 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 4 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h18)
    (cut0_9_6_us r 4 h14)
    (cut0_7_6_9s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut4_0_z_6s r 0 h17)
    (cut4_9_z_us r 0 4 h20)
    (cut4_7_z_9s r 0 h10)
    (cut4_6_z_7s r 0 h12)
    (cut9_0_z_up r 4 6 h21)
    (cut9_4_z_up r 4 0 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut7_0_9_us r 6 h13)
    (cut7_4_9_us r 0 h9)
    (cut7_9_z_us r 9 4 h19)
    (cut7_6_9_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_4_7_us r 0 h11)
    (cut6_9_7_us r 4 h7)
    (cut6_7_z_9s r 7 h6)

theorem seed23672 (r : Model) : Yes (asgn r) (seeds 23672) :=
  moveClause r 23672 (sparseMask 0x51018e01ab01c005db05ec07c1084a0856086d08ee08f6094b0969096e0b230b7130c330c5317331b932cd32eb32ed3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_9_8_us r 4 h9)
    (cut0_7_8_9s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut4_0_z_8s r 0 h11)
    (cut4_9_z_us r 0 4 h14)
    (cut4_7_z_9s r 0 h7)
    (cut4_8_z_7s r 0 h8)
    (cut9_0_z_up r 4 8 h18)
    (cut9_4_z_up r 4 0 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut7_0_9_8p r h17)
    (cut7_4_9_us r 0 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_0_z_us r 7 8 h16)
    (cut8_4_z_us r 7 0 h15)
    (cut8_9_z_up r 7 4 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed23673 (r : Model) : Yes (asgn r) (seeds 23673) :=
  moveClause r 23673 (sparseMask 0x65018605ec07c10856094b0969097909ca0b230b7130cb30cd318731f332d132eb32ed349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTest r.q 0 4 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h12)
    (cut0_9_10_us r 4 h9)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut4_0_z_10s r 0 h11)
    (cut4_9_z_us r 0 4 h14)
    (cut4_7_z_9s r 0 h7)
    (cut4_10_z_7s r 0 h8)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h16)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut7_0_9_10p r h15)
    (cut7_4_9_us r 0 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed23674 (r : Model) : Yes (asgn r) (seeds 23674) :=
  moveClause r 23674 (sparseMask 0x11701aa01c001f102c202d4052b05da05ec087308f60913094b096e0a4f0b230b71309330993197319b31b731bb31ef32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq250 r) rfl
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
  fiveTest r.q 0 4 9 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h15)
    (cut0_9_z_us r 1 4 h14)
    (cut0_8_z_9s r 1 h8)
    (cut0_1_z_8s r 1 h12)
    (cut4_0_z_us r 0 1 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut4_8_z_9s r 0 h5)
    (cut4_1_z_8s r 0 h9)
    (cut9_0_z_up r 4 1 h18)
    (cut9_4_z_up r 4 0 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut9_1_z_up r 4 8 h20)
    (cut8_0_9_up r 1 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut8_1_9_up r 8 h19)
    (cut1_0_8_us r 1 h11)
    (cut1_4_8_us r 0 h10)
    (cut1_9_8_us r 4 h7)
    (cut1_8_z_9s r 8 h6)

theorem seed23675 (r : Model) : Yes (asgn r) (seeds 23675) :=
  moveClause r 23675 (sparseMask 0x11701aa01c0030503d003e2052b05da05ec087308f60913094b096e09d10b230b713095309b3199319d31b731bd31f132ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 4 9 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h15)
    (cut0_9_z_us r 2 4 h14)
    (cut0_8_z_9s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut4_0_z_us r 0 2 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut4_8_z_9s r 0 h5)
    (cut4_2_z_8s r 0 h9)
    (cut9_0_z_up r 4 2 h18)
    (cut9_4_z_up r 4 0 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut9_2_z_up r 4 8 h20)
    (cut8_0_9_up r 2 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut8_2_9_up r 8 h19)
    (cut2_0_8_us r 2 h11)
    (cut2_4_8_us r 0 h10)
    (cut2_9_8_us r 4 h7)
    (cut2_8_z_9s r 8 h6)

theorem seed23676 (r : Model) : Yes (asgn r) (seeds 23676) :=
  moveClause r 23676 (sparseMask 0x11701aa01c0041304d804ea052b05da05ec087308f60913094b096e09e90b230b713097309d31b7326b326d327b329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h15)
    (cut0_9_z_us r 3 4 h14)
    (cut0_8_z_9s r 3 h10)
    (cut0_3_z_8s r 3 h12)
    (cut4_0_z_us r 0 3 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut4_8_z_9s r 0 h5)
    (cut4_3_z_8s r 0 h8)
    (cut9_0_z_up r 4 3 h18)
    (cut9_4_z_up r 4 0 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut9_3_z_up r 4 8 h20)
    (cut8_0_9_up r 3 h17)
    (cut8_4_9_up r 0 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_0_8_us r 3 h11)
    (cut3_4_8_us r 0 h9)
    (cut3_9_8_us r 4 h7)
    (cut3_8_z_9s r 8 h6)

theorem seed23677 (r : Model) : Yes (asgn r) (seeds 23677) :=
  moveClause r 23677 (sparseMask 0x3d01aa01c005da05ec06f30790079e087308f6094b096e0b230b7130bb30bd3133313b313f32d732d932ef33ef33f133ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_9_6_us r 4 h11)
    (cut0_8_6_9s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_9_z_us r 0 4 h16)
    (cut4_8_z_9s r 0 h8)
    (cut4_6_z_8s r 0 h10)
    (cut9_0_z_up r 4 6 h18)
    (cut9_4_z_up r 4 0 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut8_0_9_up r 6 h17)
    (cut8_4_9_up r 0 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut8_6_9_up r 8 h21)
    (cut6_0_8_us r 6 h12)
    (cut6_4_8_us r 0 h9)
    (cut6_9_8_us r 4 h6)
    (cut6_8_z_9s r 8 h5)

theorem seed23678 (r : Model) : Yes (asgn r) (seeds 23678) :=
  moveClause r 23678 (sparseMask 0x4701aa01c005da05ec07bb084a0856087308ee08f6094b0968096e0b230b7130bf30c131713179317d32db32dd32ef344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_9_7_us r 4 h9)
    (cut0_8_7_9s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_9_z_us r 0 4 h14)
    (cut4_8_z_9s r 0 h6)
    (cut4_7_z_8s r 0 h8)
    (cut9_0_z_up r 4 7 h16)
    (cut9_4_z_up r 4 0 h18)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h20)
    (cut8_0_9_up r 7 h15)
    (cut8_4_9_up r 0 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_4_8_us r 0 h7)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed23679 (r : Model) : Yes (asgn r) (seeds 23679) :=
  moveClause r 23679 (sparseMask 0x6505da05ec087308f6094b096e097d0b230b7130cb30cd31c131f332e132ef34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 4 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_10_us r 0 h11)
    (cut0_9_10_us r 4 h8)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut4_0_z_10s r 0 h10)
    (cut4_9_z_us r 0 4 h12)
    (cut4_8_z_9s r 0 h6)
    (cut4_10_z_8s r 0 h7)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_0_9_10p r )
    (cut8_4_9_up r 0 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

end ElevenFiveSAT
