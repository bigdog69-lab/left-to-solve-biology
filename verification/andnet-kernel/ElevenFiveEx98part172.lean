import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27520 (r : Model) : Yes (asgn r) (seeds 27520) :=
  moveClause r 27520 (sparseMask 0x41905c7081b090f0966097909cd0adf0b6332833285328f329132ad32d1330137b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 4 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_9_us r 3 h12)
    (cut3_7_9_us r 4 h10)
    (cut3_10_9_7s r h5)
    (cut3_9_z_10s r 9 h8)
    (cut4_3_z_9s r 3 h11)
    (cut4_7_z_us r 3 4 h14)
    (cut4_10_z_7s r 3 h7)
    (cut4_9_z_10s r 3 h6)
    (cut7_3_z_9s r 4 h9)
    (cut7_4_z_us r 4 3 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_9_z_10p r 4 h16)
    (cut10_3_z_up r 7 9)
    (cut10_4_z_up r 7 3)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed27521 (r : Model) : Yes (asgn r) (seeds 27521) :=
  moveClause r 27521 (sparseMask 0x40d04c504d905c705db061506c107b1084b08c508d508ef0adf0b6b323532553257326132b132d332d53369336b37973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 4 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_8_7_us r 4 h12)
    (cut3_5_7_8s r h6)
    (cut3_7_z_5s r 7 h15)
    (cut4_3_z_7s r 3 h13)
    (cut4_8_z_us r 3 4 h18)
    (cut4_5_z_8s r 3 h10)
    (cut4_7_z_5s r 3 h11)
    (cut8_3_z_us r 4 7 h23)
    (cut8_4_z_us r 4 3 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_7_z_us r 4 5 h19)
    (cut5_3_8_7s r h5)
    (cut5_4_8_us r 3 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_3_z_us r 5 7 h24)
    (cut7_4_z_us r 5 3 h22)
    (cut7_8_z_us r 5 4 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed27522 (r : Model) : Yes (asgn r) (seeds 27522) :=
  moveClause r 27522 (sparseMask 0x41904d804ea05db05ec061506c106d008c508d508f608fd096e0adf0b6b323932833285329332b532d332d5336f385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h13)
    (cut3_8_9_us r 4 h11)
    (cut3_5_9_8s r h6)
    (cut3_9_z_5s r 9 h14)
    (cut4_3_z_9s r 3 h12)
    (cut4_8_z_us r 3 4 h16)
    (cut4_5_z_8s r 3 h9)
    (cut4_9_z_5s r 3 h10)
    (cut8_3_z_9p r 4 h19)
    (cut8_4_z_us r 4 3 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut5_3_8_9s r h5)
    (cut5_4_8_us r 3 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_3_z_up r 5 9 h20)
    (cut9_4_z_up r 5 3 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed27523 (r : Model) : Yes (asgn r) (seeds 27523) :=
  moveClause r 27523 (sparseMask 0x41f04d605db061506c108c508d5097109d00adf0b6b323b329b329d32ab32b732d332d53373386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h13)
    (cut3_8_10_us r 4 h11)
    (cut3_5_10_8s r h6)
    (cut3_10_z_5s r 10 h14)
    (cut4_3_z_10s r 3 h12)
    (cut4_8_z_us r 3 4 h16)
    (cut4_5_z_8s r 3 h9)
    (cut4_10_z_5s r 3 h10)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut5_3_8_10s r h5)
    (cut5_4_8_us r 3 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_3_z_up r 5 10)
    (cut10_4_z_up r 5 3)
    (cut10_8_z_up r 5 4)
    (cut10_5_z_up r 5 8)

theorem seed27524 (r : Model) : Yes (asgn r) (seeds 27524) :=
  moveClause r 27524 (sparseMask 0x41904d804ea05db05ec06f30791079e08c508e308f60901096e0adf0b6b324d32833285329332c132d732d933f1385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h13)
    (cut3_8_9_us r 4 h11)
    (cut3_6_9_8s r h6)
    (cut3_9_z_6s r 9 h14)
    (cut4_3_z_9s r 3 h12)
    (cut4_8_z_us r 3 4 h16)
    (cut4_6_z_8s r 3 h9)
    (cut4_9_z_6s r 3 h10)
    (cut8_3_z_9p r 4 h19)
    (cut8_4_z_us r 4 3 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut6_3_8_9s r h5)
    (cut6_4_8_us r 3 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_3_z_up r 6 9 h20)
    (cut9_4_z_up r 6 3 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed27525 (r : Model) : Yes (asgn r) (seeds 27525) :=
  moveClause r 27525 (sparseMask 0x41f04d605db06f3079108c508e3097509d00adf0b6b324f329b329d32ab32c332d732d933f5386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h13)
    (cut3_8_10_us r 4 h11)
    (cut3_6_10_8s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut4_3_z_10s r 3 h12)
    (cut4_8_z_us r 3 4 h16)
    (cut4_6_z_8s r 3 h9)
    (cut4_10_z_6s r 3 h10)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut6_3_8_10s r h5)
    (cut6_4_8_us r 3 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut6_10_8_us r 6 h7)
    (cut10_3_z_up r 6 10)
    (cut10_4_z_up r 6 3)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)

theorem seed27526 (r : Model) : Yes (asgn r) (seeds 27526) :=
  moveClause r 27526 (sparseMask 0x41904c404d804ea05db05ec07bb084b085608c508ef08f609050968096e0adf0b6b326332833285329332cf32db32dd3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h11)
    (cut3_8_9_us r 4 h9)
    (cut3_7_9_8s r h5)
    (cut3_9_z_7s r 9 h12)
    (cut4_3_z_9s r 3 h10)
    (cut4_8_z_us r 3 4 h14)
    (cut4_7_z_8s r 3 h7)
    (cut4_9_z_7s r 3 h8)
    (cut8_3_z_9p r 4 h18)
    (cut8_4_z_us r 4 3 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut7_3_8_9p r h17)
    (cut7_4_8_us r 3 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_3_z_up r 7 9 h19)
    (cut9_4_z_up r 7 3 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed27527 (r : Model) : Yes (asgn r) (seeds 27527) :=
  moveClause r 27527 (sparseMask 0x41f04c204d605db07bb084b08c508ef097909cc09d00adf0b6b3265329b329d32ab32d132db32dd3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTest r.q 3 4 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h11)
    (cut3_8_10_us r 4 h9)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut4_3_z_10s r 3 h10)
    (cut4_8_z_us r 3 4 h14)
    (cut4_7_z_8s r 3 h7)
    (cut4_10_z_7s r 3 h8)
    (cut8_3_z_10p r 4 h18)
    (cut8_4_z_us r 4 3 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut7_3_8_10p r h17)
    (cut7_4_8_us r 3 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)

theorem seed27528 (r : Model) : Yes (asgn r) (seeds 27528) :=
  moveClause r 27528 (sparseMask 0x40d04d904ea05db05ec07c1084a085608c508ee08f609090968096e0adf0b6b325532573261328f329132df32eb32ed379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_7_us r 3 h13)
    (cut3_8_7_us r 4 h11)
    (cut3_9_7_8s r h5)
    (cut3_7_z_9s r 7 h10)
    (cut4_3_z_7s r 3 h12)
    (cut4_8_z_us r 3 4 h14)
    (cut4_9_z_8s r 3 h8)
    (cut4_7_z_9s r 3 h7)
    (cut8_3_z_us r 4 7 h16)
    (cut8_4_z_us r 4 3 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_7_z_9p r 4 h19)
    (cut9_3_z_up r 8 7 h17)
    (cut9_4_z_up r 8 3 h18)
    (cut9_8_z_up r 8 4 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_3_9_us r 7 h9)
    (cut7_4_9_us r 3 h6)
    (cut7_8_9_up r 4 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed27529 (r : Model) : Yes (asgn r) (seeds 27529) :=
  moveClause r 27529 (sparseMask 0x40d04d905db07c7084808c508ec097d09cc09d00adf0b6b32553257326132a732a932e132fb32fd37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_7_us r 3 h13)
    (cut3_8_7_us r 4 h11)
    (cut3_10_7_8s r h5)
    (cut3_7_z_10s r 7 h10)
    (cut4_3_z_7s r 3 h12)
    (cut4_8_z_us r 3 4 h14)
    (cut4_10_z_8s r 3 h8)
    (cut4_7_z_10s r 3 h7)
    (cut8_3_z_us r 4 7 h16)
    (cut8_4_z_us r 4 3 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h17)
    (cut10_3_z_up r 8 7)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h9)
    (cut7_4_10_us r 3 h6)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed27530 (r : Model) : Yes (asgn r) (seeds 27530) :=
  moveClause r 27530 (sparseMask 0x41904d805db08c5090f097d09d00adf0b6b32833285329332ad32e133013865) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_9_us r 3 h11)
    (cut3_8_9_us r 4 h9)
    (cut3_10_9_8s r h5)
    (cut3_9_z_10s r 9 h8)
    (cut4_3_z_9s r 3 h10)
    (cut4_8_z_us r 3 4 h12)
    (cut4_10_z_8s r 3 h7)
    (cut4_9_z_10s r 3 h6)
    (cut8_3_z_9p r 4 h14)
    (cut8_4_z_us r 4 3 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_3_z_up r 8 9)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed27531 (r : Model) : Yes (asgn r) (seeds 27531) :=
  moveClause r 27531 (sparseMask 0x40d04c504ea05c705ec061b06d007b10856094b095709690adf0b71323532553257326332b132e332e5337d337f37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 4 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_9_7_us r 4 h12)
    (cut3_5_7_9s r h6)
    (cut3_7_z_5s r 7 h15)
    (cut4_3_z_7s r 3 h13)
    (cut4_9_z_us r 3 4 h18)
    (cut4_5_z_9s r 3 h10)
    (cut4_7_z_5s r 3 h11)
    (cut9_3_z_up r 4 7 h21)
    (cut9_4_z_up r 4 3 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_7_z_up r 4 5 h24)
    (cut5_3_9_7s r h5)
    (cut5_4_9_us r 3 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_3_z_us r 5 7 h20)
    (cut7_4_z_us r 5 3 h19)
    (cut7_9_z_us r 5 4 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed27532 (r : Model) : Yes (asgn r) (seeds 27532) :=
  moveClause r 27532 (sparseMask 0x41304d904ea05db05ec061b06c006d0086508f6094b0957096e0adf0b713237326b326d327b32b332e332e53383385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h13)
    (cut3_9_8_us r 4 h11)
    (cut3_5_8_9s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut4_3_z_8s r 3 h12)
    (cut4_9_z_us r 3 4 h16)
    (cut4_5_z_9s r 3 h9)
    (cut4_8_z_5s r 3 h10)
    (cut9_3_z_up r 4 8 h19)
    (cut9_4_z_up r 4 3 h20)
    (cut9_5_z_up r 4 9 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut5_3_9_8s r h5)
    (cut5_4_9_us r 3 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_3_z_us r 5 8 h18)
    (cut8_4_z_us r 5 3 h17)
    (cut8_9_z_up r 5 4 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed27533 (r : Model) : Yes (asgn r) (seeds 27533) :=
  moveClause r 27533 (sparseMask 0x41f05ec061b06d0094b095709710adf0b71323b329b329d32ad32b732e332e5338738cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 4 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h13)
    (cut3_9_10_us r 4 h11)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h14)
    (cut4_3_z_10s r 3 h12)
    (cut4_9_z_us r 3 4 h16)
    (cut4_5_z_9s r 3 h9)
    (cut4_10_z_5s r 3 h10)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h17)
    (cut9_5_z_up r 4 9 h18)
    (cut9_10_z_up r 4 5)
    (cut5_3_9_10s r h5)
    (cut5_4_9_us r 3 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_3_z_up r 5 10)
    (cut10_4_z_up r 5 3)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)

theorem seed27534 (r : Model) : Yes (asgn r) (seeds 27534) :=
  moveClause r 27534 (sparseMask 0x41304d904ea05db05ec06f90790079e086908f6094b0961096e0adf0b71324b326b326d327b32bf32e732e933ff385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h13)
    (cut3_9_8_us r 4 h11)
    (cut3_6_8_9s r h6)
    (cut3_8_z_6s r 8 h14)
    (cut4_3_z_8s r 3 h12)
    (cut4_9_z_us r 3 4 h16)
    (cut4_6_z_9s r 3 h9)
    (cut4_8_z_6s r 3 h10)
    (cut9_3_z_up r 4 8 h19)
    (cut9_4_z_up r 4 3 h20)
    (cut9_6_z_up r 4 9 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut6_3_9_8s r h5)
    (cut6_4_9_us r 3 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_3_z_us r 6 8 h18)
    (cut8_4_z_us r 6 3 h17)
    (cut8_9_z_up r 6 4 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed27535 (r : Model) : Yes (asgn r) (seeds 27535) :=
  moveClause r 27535 (sparseMask 0x41f05ec06f9079e094b096109750adf0b71324f329b329d32ad32c332e732e9340338d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 4 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h13)
    (cut3_9_10_us r 4 h11)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut4_3_z_10s r 3 h12)
    (cut4_9_z_us r 3 4 h16)
    (cut4_6_z_9s r 3 h9)
    (cut4_10_z_6s r 3 h10)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut6_3_9_10s r h5)
    (cut6_4_9_us r 3 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_3_z_up r 6 10)
    (cut10_4_z_up r 6 3)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed27536 (r : Model) : Yes (asgn r) (seeds 27536) :=
  moveClause r 27536 (sparseMask 0x41f04c005ec07c10856094b0969097909ca0adf0b713265329b329d32ad32d132eb32ed38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTest r.q 3 4 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h11)
    (cut3_9_10_us r 4 h9)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut4_3_z_10s r 3 h10)
    (cut4_9_z_us r 3 4 h14)
    (cut4_7_z_9s r 3 h7)
    (cut4_10_z_7s r 3 h8)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h16)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut7_3_9_10p r h15)
    (cut7_4_9_us r 3 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed27537 (r : Model) : Yes (asgn r) (seeds 27537) :=
  moveClause r 27537 (sparseMask 0x41f05da05ec087308f6094b096e097d0adf0b71327d329b329d32ad32e132ef38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h10)
    (cut3_9_10_us r 4 h8)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h11)
    (cut4_3_z_10s r 3 h9)
    (cut4_9_z_us r 3 4 h12)
    (cut4_8_z_9s r 3 h6)
    (cut4_10_z_8s r 3 h7)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_3_9_10p r )
    (cut8_4_9_up r 3 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_3_z_up r 8 10)
    (cut10_4_z_up r 8 3)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed27538 (r : Model) : Yes (asgn r) (seeds 27538) :=
  moveClause r 27538 (sparseMask 0x40d04ea05ec07c7094b0966098109ca0adf0b7132553257326332a732a932f132fb32fd37b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 4 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_7_us r 3 h13)
    (cut3_9_7_us r 4 h11)
    (cut3_10_7_9s r h5)
    (cut3_7_z_10s r 7 h10)
    (cut4_3_z_7s r 3 h12)
    (cut4_9_z_us r 3 4 h14)
    (cut4_10_z_9s r 3 h8)
    (cut4_7_z_10s r 3 h7)
    (cut9_3_z_up r 4 7 h15)
    (cut9_4_z_up r 4 3 h16)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut10_3_z_up r 9 7)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut7_3_10_us r 7 h9)
    (cut7_4_10_us r 3 h6)
    (cut7_9_10_up r 4 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed27539 (r : Model) : Yes (asgn r) (seeds 27539) :=
  moveClause r 27539 (sparseMask 0x41304d604ea05d805ec0879094b09810adf0b71326b326d327b32ab32f132ff3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 3 4 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_8_us r 3 h11)
    (cut3_9_8_us r 4 h9)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h8)
    (cut4_3_z_8s r 3 h10)
    (cut4_9_z_us r 3 4 h12)
    (cut4_10_z_9s r 3 h7)
    (cut4_8_z_10s r 3 h6)
    (cut9_3_z_up r 4 8 h14)
    (cut9_4_z_up r 4 3 h16)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_3_z_up r 9 8)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_3_10_up r 8 h13)
    (cut8_4_10_up r 3 h15)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed27540 (r : Model) : Yes (asgn r) (seeds 27540) :=
  moveClause r 27540 (sparseMask 0x41304d905db062106be086509b509bf09d00adf0b753237326b326d327d32b332f332f53397386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h13)
    (cut3_10_8_us r 4 h11)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut4_3_z_8s r 3 h12)
    (cut4_10_z_us r 3 4 h16)
    (cut4_5_z_10s r 3 h9)
    (cut4_8_z_5s r 3 h10)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)
    (cut10_5_z_up r 4 10)
    (cut10_8_z_up r 4 5)
    (cut5_3_10_8s r h5)
    (cut5_4_10_us r 3 h8)
    (cut5_10_z_us r 10 4 h15)
    (cut5_8_10_us r 5 h7)
    (cut8_3_z_us r 5 8 h18)
    (cut8_4_z_us r 5 3 h17)
    (cut8_10_z_up r 5 4 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed27541 (r : Model) : Yes (asgn r) (seeds 27541) :=
  moveClause r 27541 (sparseMask 0x41904ea05ec062108fd09b509bf0adf0b75323932833285329532b532f332f5339b38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 4 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h13)
    (cut3_10_9_us r 4 h11)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h14)
    (cut4_3_z_9s r 3 h12)
    (cut4_10_z_us r 3 4 h16)
    (cut4_5_z_10s r 3 h9)
    (cut4_9_z_5s r 3 h10)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_3_10_9s r h5)
    (cut5_4_10_us r 3 h8)
    (cut5_10_z_us r 10 4 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_3_z_up r 5 9 h17)
    (cut9_4_z_up r 5 3 h18)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed27542 (r : Model) : Yes (asgn r) (seeds 27542) :=
  moveClause r 27542 (sparseMask 0x41304c204d905db07c70848086d08ec09b509cd09d00adf0b753261326b326d327d32cd32fb32fd3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h11)
    (cut3_10_8_us r 4 h9)
    (cut3_7_8_10s r h5)
    (cut3_8_z_7s r 8 h12)
    (cut4_3_z_8s r 3 h10)
    (cut4_10_z_us r 3 4 h14)
    (cut4_7_z_10s r 3 h7)
    (cut4_8_z_7s r 3 h8)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut7_3_10_8p r h17)
    (cut7_4_10_us r 3 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_3_z_us r 7 8 h16)
    (cut8_4_z_us r 7 3 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed27543 (r : Model) : Yes (asgn r) (seeds 27543) :=
  moveClause r 27543 (sparseMask 0x41904c004ea05ec07c70905096609b509cd0adf0b75326332833285329532cf32fb32fd38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 4 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h11)
    (cut3_10_9_us r 4 h9)
    (cut3_7_9_10s r h5)
    (cut3_9_z_7s r 9 h12)
    (cut4_3_z_9s r 3 h10)
    (cut4_10_z_us r 3 4 h14)
    (cut4_7_z_10s r 3 h7)
    (cut4_9_z_7s r 3 h8)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_3_10_9p r h15)
    (cut7_4_10_us r 3 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_3_z_up r 7 9 h16)
    (cut9_4_z_up r 7 3 h17)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed27544 (r : Model) : Yes (asgn r) (seeds 27544) :=
  moveClause r 27544 (sparseMask 0x41904ea05d805ec0879090909b509d00adf0b75327b32833285329532df32ff38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h10)
    (cut3_10_9_us r 4 h8)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h11)
    (cut4_3_z_9s r 3 h9)
    (cut4_10_z_us r 3 4 h12)
    (cut4_8_z_10s r 3 h6)
    (cut4_9_z_8s r 3 h7)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_3_10_9p r )
    (cut8_4_10_up r 3 h14)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut9_3_z_up r 8 9 h13)
    (cut9_4_z_up r 8 3 h15)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed27545 (r : Model) : Yes (asgn r) (seeds 27545) :=
  moveClause r 27545 (sparseMask 0x40d07c1090f096609b509ca0adf0b75325532573265328f329132eb32ed330137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 3 4 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_7_us r 3 h13)
    (cut3_10_7_us r 4 h11)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h10)
    (cut4_3_z_7s r 3 h12)
    (cut4_10_z_us r 3 4 h14)
    (cut4_9_z_10s r 3 h6)
    (cut4_7_z_9s r 3 h8)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_3_10_up r 7)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_3_9_us r 7 h9)
    (cut7_4_9_us r 3 h7)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed27546 (r : Model) : Yes (asgn r) (seeds 27546) :=
  moveClause r 27546 (sparseMask 0x8b00cd0145018f038f03bd04c50625065506af07cb0807082d09d10aed0c0b30713077308b309130ef3259325b35533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6513 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 5 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h8)
    (cut3_2_7_5s r h5)
    (cut3_0_7_us r 2 h10)
    (cut3_7_z_us r 7 0 h15)
    (cut5_3_z_7s r 3 h7)
    (cut5_2_z_us r 3 5 h22)
    (cut5_0_z_us r 3 2 h24)
    (cut5_7_z_us r 3 0 h14)
    (cut2_3_5_7s r h6)
    (cut2_5_z_us r 5 3 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_7_5_us r 0 h9)
    (cut0_3_z_7s r 2 h11)
    (cut0_5_z_us r 2 3 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_7_z_us r 2 0 h16)
    (cut7_3_z_us r 0 7 h20)
    (cut7_5_z_us r 0 3 h17)
    (cut7_2_z_us r 0 5 h21)
    (cut7_0_z_us r 0 2 h23)

theorem seed27547 (r : Model) : Yes (asgn r) (seeds 27547) :=
  moveClause r 27547 (sparseMask 0x8b00d90281038f063d0655099109a909bf0a4d0a5f0aed310d31fb31ff322b322d329f32a135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 5 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h8)
    (cut3_2_10_5s r h5)
    (cut3_1_10_us r 2 h11)
    (cut3_10_z_us r 10 1 h15)
    (cut5_3_z_10s r 3 h7)
    (cut5_2_z_us r 3 5 h19)
    (cut5_1_z_us r 3 2 h20)
    (cut5_10_z_us r 3 1 h14)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h17)
    (cut2_1_5_us r 2 h9)
    (cut2_10_5_us r 1 h13)
    (cut1_3_z_10s r 2 h12)
    (cut1_5_z_us r 2 3 h18)
    (cut1_2_z_5s r 2 h10)
    (cut1_10_z_us r 2 1 h16)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)

theorem seed27548 (r : Model) : Yes (asgn r) (seeds 27548) :=
  moveClause r 27548 (sparseMask 0xc900ff0145016d04af059905b106250685069b07030745076f09fd0aed0bc7307f308530b730b93245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7158 r) rfl
  let h6 := neg h (eq7157 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 5 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_6_us r 3 h9)
    (cut3_4_6_5s r h6)
    (cut3_0_6_us r 4 h12)
    (cut3_6_z_us r 6 0 h15)
    (cut5_3_z_6s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_0_z_us r 3 4 h24)
    (cut5_6_z_us r 3 0 h14)
    (cut4_3_5_6s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_6_5_us r 0 h7)
    (cut0_3_z_6s r 4 h13)
    (cut0_5_z_us r 4 3 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_6_z_us r 4 0 h16)
    (cut6_3_z_us r 0 6 h22)
    (cut6_5_z_us r 0 3 h17)
    (cut6_4_z_us r 0 5 h20)
    (cut6_0_z_us r 0 4 h23)

theorem seed27549 (r : Model) : Yes (asgn r) (seeds 27549) :=
  moveClause r 27549 (sparseMask 0xcd00ff0145018f04c5059905c70625068506af07cb0807082d09fd0aed0c0b308b309130b730b93259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 5 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h9)
    (cut3_4_7_5s r h6)
    (cut3_0_7_us r 4 h12)
    (cut3_7_z_us r 7 0 h15)
    (cut5_3_z_7s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_0_z_us r 3 4 h24)
    (cut5_7_z_us r 3 0 h14)
    (cut4_3_5_7s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_7_5_us r 0 h7)
    (cut0_3_z_7s r 4 h13)
    (cut0_5_z_us r 4 3 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_3_z_us r 0 7 h22)
    (cut7_5_z_us r 0 3 h17)
    (cut7_4_z_us r 0 5 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed27550 (r : Model) : Yes (asgn r) (seeds 27550) :=
  moveClause r 27550 (sparseMask 0xd100ff014501ab04d9059905db0625068506c1087d08b308d509fd0aed0c4d3097309d30b730b9326f327132b335ab35ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7170 r) rfl
  let h6 := neg h (eq7169 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 5 4 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h9)
    (cut3_4_8_5s r h6)
    (cut3_0_8_us r 4 h12)
    (cut3_8_z_us r 8 0 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_0_z_us r 3 4 h24)
    (cut5_8_z_us r 3 0 h14)
    (cut4_3_5_8s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_8_5_us r 0 h7)
    (cut0_3_z_8s r 4 h13)
    (cut0_5_z_us r 4 3 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_8_z_us r 4 0 h16)
    (cut8_3_z_us r 0 8 h22)
    (cut8_5_z_us r 0 3 h17)
    (cut8_4_z_us r 0 5 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed27551 (r : Model) : Yes (asgn r) (seeds 27551) :=
  moveClause r 27551 (sparseMask 0xc900ff0281029904af059905b1063d0685069b07190745076f0a2b0aed0b2530d730db311131153245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7158 r) rfl
  let h6 := neg h (eq7157 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 5 4 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_6_us r 3 h9)
    (cut3_4_6_5s r h6)
    (cut3_1_6_us r 4 h10)
    (cut3_6_z_us r 6 1 h15)
    (cut5_3_z_6s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_1_z_us r 3 4 h24)
    (cut5_6_z_us r 3 1 h14)
    (cut4_3_5_6s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_1_5_us r 4 h12)
    (cut4_6_5_us r 1 h7)
    (cut1_3_z_6s r 4 h11)
    (cut1_5_z_us r 4 3 h19)
    (cut1_4_z_5s r 4 h13)
    (cut1_6_z_us r 4 1 h16)
    (cut6_3_z_us r 1 6 h22)
    (cut6_5_z_us r 1 3 h17)
    (cut6_4_z_us r 1 5 h20)
    (cut6_1_z_us r 1 4 h23)

theorem seed27552 (r : Model) : Yes (asgn r) (seeds 27552) :=
  moveClause r 27552 (sparseMask 0xcd00ff028102af04c5059905c7063d068506af07df0807082d0a370aed0b2530d730db315131553259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 5 4 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h9)
    (cut3_4_7_5s r h6)
    (cut3_1_7_us r 4 h10)
    (cut3_7_z_us r 7 1 h15)
    (cut5_3_z_7s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_1_z_us r 3 4 h24)
    (cut5_7_z_us r 3 1 h14)
    (cut4_3_5_7s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_1_5_us r 4 h12)
    (cut4_7_5_us r 1 h7)
    (cut1_3_z_7s r 4 h11)
    (cut1_5_z_us r 4 3 h19)
    (cut1_4_z_5s r 4 h13)
    (cut1_7_z_us r 4 1 h16)
    (cut7_3_z_us r 1 7 h22)
    (cut7_5_z_us r 1 3 h17)
    (cut7_4_z_us r 1 5 h20)
    (cut7_1_z_us r 1 4 h23)

theorem seed27553 (r : Model) : Yes (asgn r) (seeds 27553) :=
  moveClause r 27553 (sparseMask 0xd900ff02810599063d0685099109a909bf0a4d0aed0b2530d730db31fb31ff329f32a132b735c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 5 4 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h9)
    (cut3_4_10_5s r h6)
    (cut3_1_10_us r 4 h10)
    (cut3_10_z_us r 10 1 h15)
    (cut5_3_z_10s r 3 h8)
    (cut5_4_z_us r 3 5 h19)
    (cut5_1_z_us r 3 4 h20)
    (cut5_10_z_us r 3 1 h14)
    (cut4_3_5_10s r h5)
    (cut4_5_z_us r 5 3 h17)
    (cut4_1_5_us r 4 h12)
    (cut4_10_5_us r 1 h7)
    (cut1_3_z_10s r 4 h11)
    (cut1_5_z_us r 4 3 h18)
    (cut1_4_z_5s r 4 h13)
    (cut1_10_z_us r 4 1 h16)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed27554 (r : Model) : Yes (asgn r) (seeds 27554) :=
  moveClause r 27554 (sparseMask 0xc900ff038f03a704af059905b106550685069b072f0745076f0a970aed0b3330d930dd311331173245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7158 r) rfl
  let h6 := neg h (eq7157 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAlt r.q 3 5 4 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_6_us r 3 h9)
    (cut3_4_6_5s r h6)
    (cut3_2_6_us r 4 h10)
    (cut3_6_z_us r 6 2 h15)
    (cut5_3_z_6s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_2_z_us r 3 4 h24)
    (cut5_6_z_us r 3 2 h14)
    (cut4_3_5_6s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_2_5_us r 4 h12)
    (cut4_6_5_us r 2 h7)
    (cut2_3_z_6s r 4 h11)
    (cut2_5_z_us r 4 3 h19)
    (cut2_4_z_5s r 4 h13)
    (cut2_6_z_us r 4 2 h16)
    (cut6_3_z_us r 2 6 h22)
    (cut6_5_z_us r 2 3 h17)
    (cut6_4_z_us r 2 5 h20)
    (cut6_2_z_us r 2 4 h23)

theorem seed27555 (r : Model) : Yes (asgn r) (seeds 27555) :=
  moveClause r 27555 (sparseMask 0xcd00ff038f03bd04c5059905c70655068506af07f30807082d0aa10aed0b3330d930dd315331573259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAlt r.q 3 5 4 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h9)
    (cut3_4_7_5s r h6)
    (cut3_2_7_us r 4 h10)
    (cut3_7_z_us r 7 2 h15)
    (cut5_3_z_7s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut5_2_z_us r 3 4 h24)
    (cut5_7_z_us r 3 2 h14)
    (cut4_3_5_7s r h5)
    (cut4_5_z_us r 5 3 h18)
    (cut4_2_5_us r 4 h12)
    (cut4_7_5_us r 2 h7)
    (cut2_3_z_7s r 4 h11)
    (cut2_5_z_us r 4 3 h19)
    (cut2_4_z_5s r 4 h13)
    (cut2_7_z_us r 4 2 h16)
    (cut7_3_z_us r 2 7 h22)
    (cut7_5_z_us r 2 3 h17)
    (cut7_4_z_us r 2 5 h20)
    (cut7_2_z_us r 2 4 h23)

theorem seed27556 (r : Model) : Yes (asgn r) (seeds 27556) :=
  moveClause r 27556 (sparseMask 0xd900ff038f059906550685099d09a909bf0ab30aed0b3330d930dd31fd3201329f32a132b735c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 3 5 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h9)
    (cut3_4_10_5s r h6)
    (cut3_2_10_us r 4 h10)
    (cut3_10_z_us r 10 2 h15)
    (cut5_3_z_10s r 3 h8)
    (cut5_4_z_us r 3 5 h19)
    (cut5_2_z_us r 3 4 h20)
    (cut5_10_z_us r 3 2 h14)
    (cut4_3_5_10s r h5)
    (cut4_5_z_us r 5 3 h17)
    (cut4_2_5_us r 4 h12)
    (cut4_10_5_us r 2 h7)
    (cut2_3_z_10s r 4 h11)
    (cut2_5_z_us r 4 3 h18)
    (cut2_4_z_5s r 4 h13)
    (cut2_10_z_us r 4 2 h16)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed27557 (r : Model) : Yes (asgn r) (seeds 27557) :=
  moveClause r 27557 (sparseMask 0x41304d90509059905b105db0685069b06c1076f0791086908e30aed0b59324b326f32713273327532af334535ab35ad35d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq7170 r) rfl
  let h7 := neg h (eq7169 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 5 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_4_8_5s r h7)
    (cut3_6_8_us r 4 h11)
    (cut3_8_z_6s r 8 h14)
    (cut5_3_z_8s r 3 h12)
    (cut5_4_z_us r 3 5 h23)
    (cut5_6_z_us r 3 4 h17)
    (cut5_8_z_6s r 3 h8)
    (cut4_3_5_8s r h6)
    (cut4_5_z_us r 5 3 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_8_5_6s r h5)
    (cut6_3_z_8s r 4 h10)
    (cut6_5_z_us r 4 3 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_8_z_us r 4 6 h15)
    (cut8_3_z_us r 6 8 h24)
    (cut8_5_z_us r 6 3 h18)
    (cut8_4_z_us r 6 5 h21)
    (cut8_6_z_us r 6 4 h16)

theorem seed27558 (r : Model) : Yes (asgn r) (seeds 27558) :=
  moveClause r 27558 (sparseMask 0x41f0509059905b10685069b076f097509c70aed0b59324f329f32a132a332a532af334d35c335c535d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq7182 r) rfl
  let h7 := neg h (eq7181 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTest r.q 3 5 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h13)
    (cut3_4_10_5s r h7)
    (cut3_6_10_us r 4 h11)
    (cut3_10_z_6s r 10 h14)
    (cut5_3_z_10s r 3 h12)
    (cut5_4_z_us r 3 5 h20)
    (cut5_6_z_us r 3 4 h16)
    (cut5_10_z_6s r 3 h8)
    (cut4_3_5_10s r h6)
    (cut4_5_z_us r 5 3 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_10_5_6s r h5)
    (cut6_3_z_10s r 4 h10)
    (cut6_5_z_us r 4 3 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_10_z_us r 4 6 h15)
    (cut10_3_z_up r 6 10)
    (cut10_5_z_up r 6 3)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed27559 (r : Model) : Yes (asgn r) (seeds 27559) :=
  moveClause r 27559 (sparseMask 0xc900ff04c5059905c7068506af06ed0781082d083d0aed0b63324532473249325d325f32b132cb335133533593359535d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq7158 r) rfl
  let h7 := neg h (eq7157 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 5 4 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_6_us r 3 h16)
    (cut3_4_6_5s r h7)
    (cut3_7_6_us r 4 h14)
    (cut3_6_z_7s r 6 h13)
    (cut5_3_z_6s r 3 h15)
    (cut5_4_z_us r 3 5 h23)
    (cut5_7_z_us r 3 4 h18)
    (cut5_6_z_7s r 3 h9)
    (cut4_3_5_6s r h6)
    (cut4_5_z_us r 5 3 h21)
    (cut4_7_5_us r 4 h11)
    (cut4_6_5_7s r h5)
    (cut7_3_z_us r 4 6 h24)
    (cut7_5_z_us r 4 3 h20)
    (cut7_4_z_us r 4 5 h22)
    (cut7_6_z_us r 4 7 h19)
    (cut6_3_7_us r 6 h12)
    (cut6_5_7_us r 3 h8)
    (cut6_4_7_us r 5 h10)
    (cut6_7_z_us r 7 4 h17)

theorem seed27560 (r : Model) : Yes (asgn r) (seeds 27560) :=
  moveClause r 27560 (sparseMask 0xd500ff04ea059905c705ec068506af06d0082d0856090509690aed0b63326332873289328f329132b1335b35b735b935db) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7193 r) rfl
  let h6 := neg h (eq7176 r) rfl
  let h7 := neg h (eq7175 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 5 4 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_9_us r 3 h13)
    (cut3_4_9_5s r h7)
    (cut3_7_9_us r 4 h11)
    (cut3_9_z_7s r 9 h14)
    (cut5_3_z_9s r 3 h12)
    (cut5_4_z_us r 3 5 h20)
    (cut5_7_z_us r 3 4 h16)
    (cut5_9_z_7s r 3 h8)
    (cut4_3_5_9s r h6)
    (cut4_5_z_us r 5 3 h18)
    (cut4_7_5_us r 4 h9)
    (cut4_9_5_7s r h5)
    (cut7_3_z_9s r 4 h10)
    (cut7_5_z_us r 4 3 h17)
    (cut7_4_z_us r 4 5 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_3_z_up r 7 9 h21)
    (cut9_5_z_up r 7 3 h23)
    (cut9_4_z_up r 7 5 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed27561 (r : Model) : Yes (asgn r) (seeds 27561) :=
  moveClause r 27561 (sparseMask 0xc900ff04d9059905db068506c106f3079108d508e30aed0b6b32453247324b3273327532b332d9336333653593359535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq7158 r) rfl
  let h7 := neg h (eq7157 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 3 5 4 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_6_us r 3 h16)
    (cut3_4_6_5s r h7)
    (cut3_8_6_us r 4 h14)
    (cut3_6_z_8s r 6 h13)
    (cut5_3_z_6s r 3 h15)
    (cut5_4_z_us r 3 5 h23)
    (cut5_8_z_us r 3 4 h18)
    (cut5_6_z_8s r 3 h9)
    (cut4_3_5_6s r h6)
    (cut4_5_z_us r 5 3 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_6_5_8s r h5)
    (cut8_3_z_us r 4 6 h24)
    (cut8_5_z_us r 4 3 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_6_z_us r 4 8 h19)
    (cut6_3_8_us r 6 h12)
    (cut6_5_8_us r 3 h8)
    (cut6_4_8_us r 5 h10)
    (cut6_8_z_us r 8 4 h17)

theorem seed27562 (r : Model) : Yes (asgn r) (seeds 27562) :=
  moveClause r 27562 (sparseMask 0xcd00ff04d9059905db068506c107bb084b08d508ef0aed0b6b3259325b32613277327932b332dd3369336b359f35a135e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq7164 r) rfl
  let h7 := neg h (eq7163 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6748 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 3 5 4 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h16)
    (cut3_4_7_5s r h7)
    (cut3_8_7_us r 4 h14)
    (cut3_7_z_8s r 7 h13)
    (cut5_3_z_7s r 3 h15)
    (cut5_4_z_us r 3 5 h23)
    (cut5_8_z_us r 3 4 h18)
    (cut5_7_z_8s r 3 h9)
    (cut4_3_5_7s r h6)
    (cut4_5_z_us r 5 3 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut8_3_z_us r 4 7 h24)
    (cut8_5_z_us r 4 3 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut7_3_8_us r 7 h12)
    (cut7_5_8_us r 3 h8)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)

theorem seed27563 (r : Model) : Yes (asgn r) (seeds 27563) :=
  moveClause r 27563 (sparseMask 0xc900ff04ea059905ec068506d006f9079e095709610aed0b7132453247324d328b328d32b532e9337733793593359535e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq7158 r) rfl
  let h7 := neg h (eq7157 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 5 4 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_6_us r 3 h16)
    (cut3_4_6_5s r h7)
    (cut3_9_6_us r 4 h14)
    (cut3_6_z_9s r 6 h13)
    (cut5_3_z_6s r 3 h15)
    (cut5_4_z_us r 3 5 h20)
    (cut5_9_z_us r 3 4 h18)
    (cut5_6_z_9s r 3 h9)
    (cut4_3_5_6s r h6)
    (cut4_5_z_us r 5 3 h19)
    (cut4_9_5_us r 4 h11)
    (cut4_6_5_9s r h5)
    (cut9_3_z_up r 4 6 h21)
    (cut9_5_z_up r 4 3 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_6_z_up r 4 9 h24)
    (cut6_3_9_us r 6 h12)
    (cut6_5_9_us r 3 h8)
    (cut6_4_9_us r 5 h10)
    (cut6_9_z_us r 9 4 h17)

theorem seed27564 (r : Model) : Yes (asgn r) (seeds 27564) :=
  moveClause r 27564 (sparseMask 0x40d04ea0509059905ec068506d007c10856095709690aed0b713259325b3263328f329132b532ed337d337f359f35a135e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq7164 r) rfl
  let h7 := neg h (eq7163 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 5 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h16)
    (cut3_4_7_5s r h7)
    (cut3_9_7_us r 4 h14)
    (cut3_7_z_9s r 7 h13)
    (cut5_3_z_7s r 3 h15)
    (cut5_4_z_us r 3 5 h20)
    (cut5_9_z_us r 3 4 h18)
    (cut5_7_z_9s r 3 h9)
    (cut4_3_5_7s r h6)
    (cut4_5_z_us r 5 3 h19)
    (cut4_9_5_us r 4 h11)
    (cut4_7_5_9s r h5)
    (cut9_3_z_up r 4 7 h21)
    (cut9_5_z_up r 4 3 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_3_9_us r 7 h12)
    (cut7_5_9_us r 3 h8)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed27565 (r : Model) : Yes (asgn r) (seeds 27565) :=
  moveClause r 27565 (sparseMask 0xcd00ff04ea059905ec068506d007c10856095709690aed0b713259325b3263328f329132b532ed337d337f359f35a135e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq7164 r) rfl
  let h7 := neg h (eq7163 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 5 4 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h16)
    (cut3_4_7_5s r h7)
    (cut3_9_7_us r 4 h14)
    (cut3_7_z_9s r 7 h13)
    (cut5_3_z_7s r 3 h15)
    (cut5_4_z_us r 3 5 h20)
    (cut5_9_z_us r 3 4 h18)
    (cut5_7_z_9s r 3 h9)
    (cut4_3_5_7s r h6)
    (cut4_5_z_us r 5 3 h19)
    (cut4_9_5_us r 4 h11)
    (cut4_7_5_9s r h5)
    (cut9_3_z_up r 4 7 h21)
    (cut9_5_z_up r 4 3 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_3_9_us r 7 h12)
    (cut7_5_9_us r 3 h8)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed27566 (r : Model) : Yes (asgn r) (seeds 27566) :=
  moveClause r 27566 (sparseMask 0xd100ff04d804ea059905da05ec068506c006d0087308f60957096e0aed0b71326f3271327b329332b5338335ab35ad35eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7170 r) rfl
  let h7 := neg h (eq7169 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 5 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_4_8_5s r h7)
    (cut3_9_8_us r 4 h11)
    (cut3_8_z_9s r 8 h10)
    (cut5_3_z_8s r 3 h12)
    (cut5_4_z_us r 3 5 h16)
    (cut5_9_z_us r 3 4 h14)
    (cut5_8_z_9s r 3 h8)
    (cut4_3_5_8s r h6)
    (cut4_5_z_us r 5 3 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut9_3_z_up r 4 8 h18)
    (cut9_5_z_up r 4 3 h22)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_3_9_up r 8 h17)
    (cut8_5_9_up r 3 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed27567 (r : Model) : Yes (asgn r) (seeds 27567) :=
  moveClause r 27567 (sparseMask 0xc900ff0599068506ff09bf09c70aed0b7532453247324f32a332a532b732f9338b338d3593359535ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq7158 r) rfl
  let h7 := neg h (eq7157 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 3 5 4 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_6_us r 3 h16)
    (cut3_4_6_5s r h7)
    (cut3_10_6_us r 4 h14)
    (cut3_6_z_10s r 6 h13)
    (cut5_3_z_6s r 3 h15)
    (cut5_4_z_us r 3 5 h20)
    (cut5_10_z_us r 3 4 h18)
    (cut5_6_z_10s r 3 h9)
    (cut4_3_5_6s r h6)
    (cut4_5_z_us r 5 3 h19)
    (cut4_10_5_us r 4 h11)
    (cut4_6_5_10s r h5)
    (cut10_3_z_up r 4 6)
    (cut10_5_z_up r 4 3)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h12)
    (cut6_5_10_us r 3 h8)
    (cut6_4_10_us r 5 h10)
    (cut6_10_z_us r 10 4 h17)

theorem seed27568 (r : Model) : Yes (asgn r) (seeds 27568) :=
  moveClause r 27568 (sparseMask 0xd100ff04d6059905d8068506be087909bf09d00aed0b75326f3271327d32ab32b7339735ab35ad35f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq7170 r) rfl
  let h7 := neg h (eq7169 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 5 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_4_8_5s r h7)
    (cut3_10_8_us r 4 h11)
    (cut3_8_z_10s r 8 h10)
    (cut5_3_z_8s r 3 h12)
    (cut5_4_z_us r 3 5 h16)
    (cut5_10_z_us r 3 4 h14)
    (cut5_8_z_10s r 3 h8)
    (cut4_3_5_8s r h6)
    (cut4_5_z_us r 5 3 h15)
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut10_3_z_up r 4 8)
    (cut10_5_z_up r 4 3)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h17)
    (cut8_5_10_up r 3 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed27569 (r : Model) : Yes (asgn r) (seeds 27569) :=
  moveClause r 27569 (sparseMask 0x41f050f05b1069b06e7076f09a909bf09c70aed0b75329f32a132a532af32b932bb32c335c736c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq7183 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6793 r) rfl
  let h10 := neg h (eq6792 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 3 5 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h14)
    (cut3_6_10_5s r h7)
    (cut3_4_10_6s r h6)
    (cut3_10_z_us r 10 4 h17)
    (cut5_3_z_10s r 3 h13)
    (cut5_6_z_us r 3 5 h18)
    (cut5_4_z_6s r 3 h9)
    (cut5_10_z_us r 3 4 h16)
    (cut6_3_z_10s r 5 h12)
    (cut6_5_z_us r 5 3 h19)
    (cut6_4_z_us r 5 6 h20)
    (cut6_10_z_us r 5 4 h15)
    (cut4_3_6_10s r h5)
    (cut4_5_6_us r 3 h10)
    (cut4_6_z_5s r 6 h11)
    (cut4_10_6_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_5_z_up r 4 3)
    (cut10_6_z_up r 4 5)
    (cut10_4_z_up r 4 6)

theorem seed27570 (r : Model) : Yes (asgn r) (seeds 27570) :=
  moveClause r 27570 (sparseMask 0x41f04d6069b06c106e7076f0791086908e3097d09d00aed327d329f32a132a53345337333f535c736cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7183 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6762 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h12)
    (cut3_6_10_5s r h6)
    (cut3_8_10_6s r h5)
    (cut3_10_z_8s r 10 h13)
    (cut5_3_z_10s r 3 h11)
    (cut5_6_z_us r 3 5 h16)
    (cut5_8_z_6s r 3 h9)
    (cut5_10_z_8s r 3 h8)
    (cut6_3_z_10s r 5 h10)
    (cut6_5_z_us r 5 3 h18)
    (cut6_8_z_us r 5 6 h14)
    (cut6_10_z_8s r 5 h7)
    (cut8_3_z_10p r 6 h19)
    (cut8_5_z_us r 6 3 h17)
    (cut8_6_z_us r 6 5 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)

theorem seed27571 (r : Model) : Yes (asgn r) (seeds 27571) :=
  moveClause r 27571 (sparseMask 0x41304d9051505c705db06af06c107b1082d084b08b308d508ef0aed0b6b326f3271327932b132c532c732cd35b137933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq7172 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6756 r) rfl
  let h14 := neg h (eq6755 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 5 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h14)
    (cut3_7_8_5s r h7)
    (cut3_4_8_7s r h6)
    (cut3_8_z_us r 8 4 h17)
    (cut5_3_z_8s r 3 h13)
    (cut5_7_z_us r 3 5 h19)
    (cut5_4_z_7s r 3 h9)
    (cut5_8_z_us r 3 4 h16)
    (cut7_3_z_8s r 5 h12)
    (cut7_5_z_us r 5 3 h21)
    (cut7_4_z_us r 5 7 h23)
    (cut7_8_z_us r 5 4 h15)
    (cut4_3_7_8s r h5)
    (cut4_5_7_us r 3 h10)
    (cut4_7_z_5s r 7 h11)
    (cut4_8_7_us r 4 h8)
    (cut8_3_z_us r 4 8 h24)
    (cut8_5_z_us r 4 3 h20)
    (cut8_7_z_us r 4 5 h18)
    (cut8_4_z_us r 4 7 h22)

theorem seed27572 (r : Model) : Yes (asgn r) (seeds 27572) :=
  moveClause r 27572 (sparseMask 0x41f051505c706af07b1082d09a909bf09cd0aed0b75329f32a132a932b132c532c732d135c937b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7184 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 5 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h14)
    (cut3_7_10_5s r h7)
    (cut3_4_10_7s r h6)
    (cut3_10_z_us r 10 4 h17)
    (cut5_3_z_10s r 3 h13)
    (cut5_7_z_us r 3 5 h18)
    (cut5_4_z_7s r 3 h9)
    (cut5_10_z_us r 3 4 h16)
    (cut7_3_z_10s r 5 h12)
    (cut7_5_z_us r 5 3 h19)
    (cut7_4_z_us r 5 7 h20)
    (cut7_10_z_us r 5 4 h15)
    (cut4_3_7_10s r h5)
    (cut4_5_7_us r 3 h10)
    (cut4_7_z_5s r 7 h11)
    (cut4_10_7_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_5_z_up r 4 3)
    (cut10_7_z_up r 4 5)
    (cut10_4_z_up r 4 7)

theorem seed27573 (r : Model) : Yes (asgn r) (seeds 27573) :=
  moveClause r 27573 (sparseMask 0x41f04d606af06c107b1082d084b086d08ef097d09cc09d00aed327d329f32a132a93357337335c937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h11)
    (cut3_7_10_5s r h6)
    (cut3_8_10_7s r h5)
    (cut3_10_z_8s r 10 h12)
    (cut5_3_z_10s r 3 h10)
    (cut5_7_z_us r 3 5 h15)
    (cut5_8_z_7s r 3 h8)
    (cut5_10_z_8s r 3 h7)
    (cut7_3_z_10s r 5 h9)
    (cut7_5_z_us r 5 3 h17)
    (cut7_8_z_us r 5 7 h13)
    (cut7_10_z_8p r 5 h19)
    (cut8_3_z_10p r 7 h18)
    (cut8_5_z_us r 7 3 h16)
    (cut8_7_z_us r 7 5 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)

theorem seed27574 (r : Model) : Yes (asgn r) (seeds 27574) :=
  moveClause r 27574 (sparseMask 0x41f06af06d007b1082d085609050969098109ca0aed3295329f32a132a9335b338735c937c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 5 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h11)
    (cut3_7_10_5s r h6)
    (cut3_9_10_7s r h5)
    (cut3_10_z_9s r 10 h12)
    (cut5_3_z_10s r 3 h10)
    (cut5_7_z_us r 3 5 h14)
    (cut5_9_z_7s r 3 h8)
    (cut5_10_z_9s r 3 h7)
    (cut7_3_z_10s r 5 h9)
    (cut7_5_z_us r 5 3 h15)
    (cut7_9_z_us r 5 7 h13)
    (cut7_10_z_9p r 5 h18)
    (cut9_3_z_10p r 7)
    (cut9_5_z_up r 7 3 h16)
    (cut9_7_z_up r 7 5 h17)
    (cut9_10_z_up r 7 9)
    (cut10_3_z_up r 9 10)
    (cut10_5_z_up r 9 3)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)

theorem seed27575 (r : Model) : Yes (asgn r) (seeds 27575) :=
  moveClause r 27575 (sparseMask 0x41906af07b1082d090f0966097909cd0aed32873289329132ad335f339b35bd37b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 5 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_9_us r 3 h12)
    (cut3_7_9_5s r h6)
    (cut3_10_9_7s r h5)
    (cut3_9_z_10s r 9 h9)
    (cut5_3_z_9s r 3 h11)
    (cut5_7_z_us r 3 5 h14)
    (cut5_10_z_7s r 3 h8)
    (cut5_9_z_10s r 3 h7)
    (cut7_3_z_9s r 5 h10)
    (cut7_5_z_us r 5 3 h15)
    (cut7_10_z_us r 5 7 h13)
    (cut7_9_z_10p r 5 h16)
    (cut10_3_z_up r 7 9)
    (cut10_5_z_up r 7 3)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)

theorem seed27576 (r : Model) : Yes (asgn r) (seeds 27576) :=
  moveClause r 27576 (sparseMask 0x40704af04d9051b05db069b06c10745076f0791086508d508e30aed0b593245324732b332d332d532d732d9359936a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq7160 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6735 r) rfl
  let h14 := neg h (eq6734 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTest r.q 3 5 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_6_us r 3 h14)
    (cut3_8_6_5s r h7)
    (cut3_4_6_8s r h6)
    (cut3_6_z_us r 6 4 h19)
    (cut5_3_z_6s r 3 h13)
    (cut5_8_z_us r 3 5 h16)
    (cut5_4_z_8s r 3 h10)
    (cut5_6_z_us r 3 4 h18)
    (cut8_3_z_us r 5 6 h23)
    (cut8_5_z_us r 5 3 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut4_3_8_6s r h5)
    (cut4_5_8_us r 3 h11)
    (cut4_8_z_5s r 8 h12)
    (cut4_6_8_us r 4 h9)
    (cut6_3_z_us r 4 6 h24)
    (cut6_5_z_us r 4 3 h21)
    (cut6_8_z_us r 4 5 h15)
    (cut6_4_z_8s r 4 h8)

theorem seed27577 (r : Model) : Yes (asgn r) (seeds 27577) :=
  moveClause r 27577 (sparseMask 0x41f04d6051b05db06c1086508d509a909bf09d00aed0b75329f32a132b332d332d532e135cb38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7185 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h13)
    (cut3_8_10_5s r h7)
    (cut3_4_10_8s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut5_3_z_10s r 3 h12)
    (cut5_8_z_us r 3 5 h16)
    (cut5_4_z_8s r 3 h9)
    (cut5_10_z_us r 3 4 h14)
    (cut8_3_z_10p r 5 h19)
    (cut8_5_z_us r 5 3 h17)
    (cut8_4_z_us r 5 8 h18)
    (cut8_10_z_up r 5 4 h20)
    (cut4_3_8_10s r h5)
    (cut4_5_8_us r 3 h10)
    (cut4_8_z_5s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_5_z_up r 4 3)
    (cut10_8_z_up r 4 5)
    (cut10_4_z_up r 4 8)

theorem seed27578 (r : Model) : Yes (asgn r) (seeds 27578) :=
  moveClause r 27578 (sparseMask 0x41904d804ea06c106d006f30791079e086508d508e308f60901096e0aed324d3287328933493363336533f135bf385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7179 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 5 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_9_us r 3 h13)
    (cut3_8_9_5s r h7)
    (cut3_6_9_8s r h6)
    (cut3_9_z_6s r 9 h14)
    (cut5_3_z_9s r 3 h12)
    (cut5_8_z_us r 3 5 h16)
    (cut5_6_z_8s r 3 h10)
    (cut5_9_z_6s r 3 h11)
    (cut8_3_z_9p r 5 h19)
    (cut8_5_z_us r 5 3 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_9_z_up r 5 6 h24)
    (cut6_3_8_9s r h5)
    (cut6_5_8_us r 3 h9)
    (cut6_8_z_us r 8 5 h15)
    (cut6_9_8_us r 6 h8)
    (cut9_3_z_up r 6 9 h20)
    (cut9_5_z_up r 6 3 h21)
    (cut9_8_z_up r 6 5 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed27579 (r : Model) : Yes (asgn r) (seeds 27579) :=
  moveClause r 27579 (sparseMask 0x41f04d606c106f30791086508d508e3097509d00aed324f329f32a1334d3363336533f535cb386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7185 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h13)
    (cut3_8_10_5s r h7)
    (cut3_6_10_8s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut5_3_z_10s r 3 h12)
    (cut5_8_z_us r 3 5 h16)
    (cut5_6_z_8s r 3 h10)
    (cut5_10_z_6s r 3 h11)
    (cut8_3_z_10p r 5 h19)
    (cut8_5_z_us r 5 3 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut6_3_8_10s r h5)
    (cut6_5_8_us r 3 h9)
    (cut6_8_z_us r 8 5 h15)
    (cut6_10_8_us r 6 h8)
    (cut10_3_z_up r 6 10)
    (cut10_5_z_up r 6 3)
    (cut10_8_z_up r 6 5)
    (cut10_6_z_up r 6 8)

theorem seed27580 (r : Model) : Yes (asgn r) (seeds 27580) :=
  moveClause r 27580 (sparseMask 0x41f04c204d606c107bb084b086508d508ef097909cc09d00aed3265329f32a1335f3369336b35cb3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h11)
    (cut3_8_10_5s r h6)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut5_3_z_10s r 3 h10)
    (cut5_8_z_us r 3 5 h14)
    (cut5_7_z_8s r 3 h8)
    (cut5_10_z_7s r 3 h9)
    (cut8_3_z_10p r 5 h18)
    (cut8_5_z_us r 5 3 h16)
    (cut8_7_z_us r 5 8 h15)
    (cut8_10_z_up r 5 7 h20)
    (cut7_3_8_10p r h17)
    (cut7_5_8_us r 3 h7)
    (cut7_8_z_us r 8 5 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_3_z_up r 7 10)
    (cut10_5_z_up r 7 3)
    (cut10_8_z_up r 7 5)
    (cut10_7_z_up r 7 8)

theorem seed27581 (r : Model) : Yes (asgn r) (seeds 27581) :=
  moveClause r 27581 (sparseMask 0x41f04d606c106d0086508d508f60909096e09810aed3295329f32a1336f338735cb3875) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 5 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h10)
    (cut3_8_10_5s r h6)
    (cut3_9_10_8s r h5)
    (cut3_10_z_9s r 10 h11)
    (cut5_3_z_10s r 3 h9)
    (cut5_8_z_us r 3 5 h12)
    (cut5_9_z_8s r 3 h8)
    (cut5_10_z_9s r 3 h7)
    (cut8_3_z_10p r 5 h14)
    (cut8_5_z_us r 5 3 h13)
    (cut8_9_z_up r 5 8 h17)
    (cut8_10_z_9p r 5)
    (cut9_3_z_10p r 8)
    (cut9_5_z_up r 8 3 h15)
    (cut9_8_z_up r 8 5 h16)
    (cut9_10_z_up r 8 9)
    (cut10_3_z_up r 9 10)
    (cut10_5_z_up r 9 3)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)

theorem seed27582 (r : Model) : Yes (asgn r) (seeds 27582) :=
  moveClause r 27582 (sparseMask 0x40d04d906c107c70848086508d508ec097d09cc09d00aed3259325b32a732a933733391339335a537a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq7166 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h13)
    (cut3_8_7_5s r h6)
    (cut3_10_7_8s r h5)
    (cut3_7_z_10s r 7 h11)
    (cut5_3_z_7s r 3 h12)
    (cut5_8_z_us r 3 5 h14)
    (cut5_10_z_8s r 3 h9)
    (cut5_7_z_10s r 3 h8)
    (cut8_3_z_us r 5 7 h16)
    (cut8_5_z_us r 5 3 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_7_z_10p r 5 h17)
    (cut10_3_z_up r 8 7)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h10)
    (cut7_5_10_us r 3 h7)
    (cut7_8_10_up r 5 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed27583 (r : Model) : Yes (asgn r) (seeds 27583) :=
  moveClause r 27583 (sparseMask 0x41904d806c1086508d5090f097d09d00aed3287328932ad3373339b35bf3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_9_us r 3 h11)
    (cut3_8_9_5s r h6)
    (cut3_10_9_8s r h5)
    (cut3_9_z_10s r 9 h9)
    (cut5_3_z_9s r 3 h10)
    (cut5_8_z_us r 3 5 h12)
    (cut5_10_z_8s r 3 h8)
    (cut5_9_z_10s r 3 h7)
    (cut8_3_z_9p r 5 h14)
    (cut8_5_z_us r 5 3 h13)
    (cut8_10_z_up r 5 8 h15)
    (cut8_9_z_10p r 5)
    (cut10_3_z_up r 8 9)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)

theorem seed27584 (r : Model) : Yes (asgn r) (seeds 27584) :=
  moveClause r 27584 (sparseMask 0x40d04c504ea052105ec06af06d00807082d085608fd095709690aed0b633259325b32b532e332e532eb32ed35a737a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 5 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h14)
    (cut3_9_7_5s r h7)
    (cut3_4_7_9s r h6)
    (cut3_7_z_us r 7 4 h18)
    (cut5_3_z_7s r 3 h13)
    (cut5_9_z_us r 3 5 h16)
    (cut5_4_z_9s r 3 h10)
    (cut5_7_z_us r 3 4 h17)
    (cut9_3_z_up r 5 7 h21)
    (cut9_5_z_up r 5 3 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut4_3_9_7s r h5)
    (cut4_5_9_us r 3 h11)
    (cut4_9_z_5s r 9 h12)
    (cut4_7_9_us r 4 h9)
    (cut7_3_z_us r 4 7 h20)
    (cut7_5_z_us r 4 3 h19)
    (cut7_9_z_us r 4 5 h15)
    (cut7_4_z_9s r 4 h8)

theorem seed27585 (r : Model) : Yes (asgn r) (seeds 27585) :=
  moveClause r 27585 (sparseMask 0x41304d904ea06c106d006f90790079e086908f608fd09570961096e0aed324b326f327133453377337933ff35b3385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 5 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_9_8_5s r h7)
    (cut3_6_8_9s r h6)
    (cut3_8_z_6s r 8 h14)
    (cut5_3_z_8s r 3 h12)
    (cut5_9_z_us r 3 5 h16)
    (cut5_6_z_9s r 3 h10)
    (cut5_8_z_6s r 3 h11)
    (cut9_3_z_up r 5 8 h19)
    (cut9_5_z_up r 5 3 h20)
    (cut9_6_z_up r 5 9 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut6_3_9_8s r h5)
    (cut6_5_9_us r 3 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_8_9_us r 6 h8)
    (cut8_3_z_us r 6 8 h18)
    (cut8_5_z_us r 6 3 h17)
    (cut8_9_z_up r 6 5 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed27586 (r : Model) : Yes (asgn r) (seeds 27586) :=
  moveClause r 27586 (sparseMask 0x41f06d006f9079e08fd0957096109750aed324f329f32a1334d33773379340335cd38d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7186 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 5 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h13)
    (cut3_9_10_5s r h7)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut5_3_z_10s r 3 h12)
    (cut5_9_z_us r 3 5 h16)
    (cut5_6_z_9s r 3 h10)
    (cut5_10_z_6s r 3 h11)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h17)
    (cut9_6_z_up r 5 9 h18)
    (cut9_10_z_up r 5 6)
    (cut6_3_9_10s r h5)
    (cut6_5_9_us r 3 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_10_9_us r 6 h8)
    (cut10_3_z_up r 6 10)
    (cut10_5_z_up r 6 3)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)

theorem seed27587 (r : Model) : Yes (asgn r) (seeds 27587) :=
  moveClause r 27587 (sparseMask 0x41304c404d904ea06c106d007c1084a0856086d08ee08f608fd09570969096e0aed3261326f32713357337d337f35b33863) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7173 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 5 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h11)
    (cut3_9_8_5s r h6)
    (cut3_7_8_9s r h5)
    (cut3_8_z_7s r 8 h12)
    (cut5_3_z_8s r 3 h10)
    (cut5_9_z_us r 3 5 h14)
    (cut5_7_z_9s r 3 h8)
    (cut5_8_z_7s r 3 h9)
    (cut9_3_z_up r 5 8 h18)
    (cut9_5_z_up r 5 3 h19)
    (cut9_7_z_up r 5 9 h21)
    (cut9_8_z_up r 5 7 h23)
    (cut7_3_9_8p r h17)
    (cut7_5_9_us r 3 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_3_z_us r 7 8 h16)
    (cut8_5_z_us r 7 3 h15)
    (cut8_9_z_up r 7 5 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed27588 (r : Model) : Yes (asgn r) (seeds 27588) :=
  moveClause r 27588 (sparseMask 0x41f04c006d007c1085608fd09570969097909ca0aed3265329f32a1335f337d337f35cd38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 5 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h11)
    (cut3_9_10_5s r h6)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut5_3_z_10s r 3 h10)
    (cut5_9_z_us r 3 5 h14)
    (cut5_7_z_9s r 3 h8)
    (cut5_10_z_7s r 3 h9)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h16)
    (cut9_7_z_up r 5 9 h17)
    (cut9_10_z_up r 5 7)
    (cut7_3_9_10p r h15)
    (cut7_5_9_us r 3 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_3_z_up r 7 10)
    (cut10_5_z_up r 7 3)
    (cut10_9_z_up r 7 5)
    (cut10_7_z_up r 7 9)

theorem seed27589 (r : Model) : Yes (asgn r) (seeds 27589) :=
  moveClause r 27589 (sparseMask 0x41f06c006d0087308f608fd0957096e097d0aed327d329f32a13373338335cd38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 5 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_10_us r 3 h10)
    (cut3_9_10_5s r h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h11)
    (cut5_3_z_10s r 3 h9)
    (cut5_9_z_us r 3 5 h12)
    (cut5_8_z_9s r 3 h7)
    (cut5_10_z_8s r 3 h8)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h14)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut8_3_9_10p r )
    (cut8_5_9_up r 3 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut8_10_9_up r 8)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)

theorem seed27590 (r : Model) : Yes (asgn r) (seeds 27590) :=
  moveClause r 27590 (sparseMask 0x40d04ea06d007c708fd09570966098109ca0aed3259325b32a732a933873391339335a737b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq7167 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 5 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h13)
    (cut3_9_7_5s r h6)
    (cut3_10_7_9s r h5)
    (cut3_7_z_10s r 7 h11)
    (cut5_3_z_7s r 3 h12)
    (cut5_9_z_us r 3 5 h14)
    (cut5_10_z_9s r 3 h9)
    (cut5_7_z_10s r 3 h8)
    (cut9_3_z_up r 5 7 h15)
    (cut9_5_z_up r 5 3 h16)
    (cut9_10_z_up r 5 9)
    (cut9_7_z_10p r 5)
    (cut10_3_z_up r 9 7)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)
    (cut10_7_z_up r 9 10)
    (cut7_3_10_us r 7 h10)
    (cut7_5_10_us r 3 h7)
    (cut7_9_10_up r 5 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed27591 (r : Model) : Yes (asgn r) (seeds 27591) :=
  moveClause r 27591 (sparseMask 0x41304d604ea06be06d0087908fd095709810aed326f327132ab3387339735b33865) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7173 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTest r.q 3 5 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_8_us r 3 h11)
    (cut3_9_8_5s r h6)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h9)
    (cut5_3_z_8s r 3 h10)
    (cut5_9_z_us r 3 5 h12)
    (cut5_10_z_9s r 3 h8)
    (cut5_8_z_10s r 3 h7)
    (cut9_3_z_up r 5 8 h14)
    (cut9_5_z_up r 5 3 h16)
    (cut9_10_z_up r 5 9)
    (cut9_8_z_10p r 5)
    (cut10_3_z_up r 9 8)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)
    (cut10_8_z_up r 9 10)
    (cut8_3_10_up r 8 h13)
    (cut8_5_10_up r 3 h15)
    (cut8_9_10_up r 5)
    (cut8_10_z_9p r 10)

theorem seed27592 (r : Model) : Yes (asgn r) (seeds 27592) :=
  moveClause r 27592 (sparseMask 0x40d04c5052706af0807082d097109bf09cd0aed0b633259325b32b732f332f532fb32fd35a937b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 5 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_7_us r 3 h14)
    (cut3_10_7_5s r h7)
    (cut3_4_7_10s r h6)
    (cut3_7_z_us r 7 4 h18)
    (cut5_3_z_7s r 3 h13)
    (cut5_10_z_us r 3 5 h16)
    (cut5_4_z_10s r 3 h10)
    (cut5_7_z_us r 3 4 h17)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut4_3_10_7s r h5)
    (cut4_5_10_us r 3 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_3_z_us r 4 7 h20)
    (cut7_5_z_us r 4 3 h19)
    (cut7_10_z_us r 4 5 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed27593 (r : Model) : Yes (asgn r) (seeds 27593) :=
  moveClause r 27593 (sparseMask 0x41304d9052705d806c108b308d5097109bf09d00aed0b6b326f327132b732f332f532ff35b538673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_10_8_5s r h7)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h16)
    (cut5_3_z_8s r 3 h12)
    (cut5_10_z_us r 3 5 h14)
    (cut5_4_z_10s r 3 h9)
    (cut5_8_z_us r 3 4 h15)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut4_3_10_8s r h5)
    (cut4_5_10_us r 3 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_3_z_us r 4 8 h18)
    (cut8_5_z_us r 4 3 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed27594 (r : Model) : Yes (asgn r) (seeds 27594) :=
  moveClause r 27594 (sparseMask 0x41904ea052706d0093d0957097109bf0aed0b713287328932b732f332f5330135c138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7180 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 5 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_9_us r 3 h13)
    (cut3_10_9_5s r h7)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h16)
    (cut5_3_z_9s r 3 h12)
    (cut5_10_z_us r 3 5 h14)
    (cut5_4_z_10s r 3 h9)
    (cut5_9_z_us r 3 4 h15)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut4_3_10_9s r h5)
    (cut4_5_10_us r 3 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_3_z_up r 4 9 h17)
    (cut9_5_z_up r 4 3 h18)
    (cut9_10_z_up r 4 5)
    (cut9_4_z_10p r 4)

theorem seed27595 (r : Model) : Yes (asgn r) (seeds 27595) :=
  moveClause r 27595 (sparseMask 0x41304d906c106ff078e0869097109bf09c709d00aed324b326f32713345338b338d340d35b5386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h13)
    (cut3_10_8_5s r h7)
    (cut3_6_8_10s r h6)
    (cut3_8_z_6s r 8 h14)
    (cut5_3_z_8s r 3 h12)
    (cut5_10_z_us r 3 5 h16)
    (cut5_6_z_10s r 3 h10)
    (cut5_8_z_6s r 3 h11)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut6_3_10_8s r h5)
    (cut6_5_10_us r 3 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_8_10_us r 6 h8)
    (cut8_3_z_us r 6 8 h18)
    (cut8_5_z_us r 6 3 h17)
    (cut8_10_z_up r 6 5 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed27596 (r : Model) : Yes (asgn r) (seeds 27596) :=
  moveClause r 27596 (sparseMask 0x41904ea06d006ff0901097109bf09c70aed324d328732893349338b338d341135c138d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7180 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 5 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_9_us r 3 h13)
    (cut3_10_9_5s r h7)
    (cut3_6_9_10s r h6)
    (cut3_9_z_6s r 9 h14)
    (cut5_3_z_9s r 3 h12)
    (cut5_10_z_us r 3 5 h16)
    (cut5_6_z_10s r 3 h10)
    (cut5_9_z_6s r 3 h11)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut6_3_10_9s r h5)
    (cut6_5_10_us r 3 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_9_10_us r 6 h8)
    (cut9_3_z_up r 6 9 h17)
    (cut9_5_z_up r 6 3 h18)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)

theorem seed27597 (r : Model) : Yes (asgn r) (seeds 27597) :=
  moveClause r 27597 (sparseMask 0x41304c204d906c107c70848086d08ec097109bf09cd09d00aed3261326f327133573391339335b53873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7174 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_8_us r 3 h11)
    (cut3_10_8_5s r h6)
    (cut3_7_8_10s r h5)
    (cut3_8_z_7s r 8 h12)
    (cut5_3_z_8s r 3 h10)
    (cut5_10_z_us r 3 5 h14)
    (cut5_7_z_10s r 3 h8)
    (cut5_8_z_7s r 3 h9)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut7_3_10_8p r h17)
    (cut7_5_10_us r 3 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_3_z_us r 7 8 h16)
    (cut8_5_z_us r 7 3 h15)
    (cut8_10_z_up r 7 5 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed27598 (r : Model) : Yes (asgn r) (seeds 27598) :=
  moveClause r 27598 (sparseMask 0x40d04d606be07bb0848087908ec097109bf09cc09d00aed3259325b327732793369336b339735a937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7168 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_7_us r 3 h13)
    (cut3_10_7_5s r h6)
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h11)
    (cut5_3_z_7s r 3 h12)
    (cut5_10_z_us r 3 5 h14)
    (cut5_8_z_10s r 3 h7)
    (cut5_7_z_8s r 3 h9)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_3_10_up r 7 h15)
    (cut8_5_10_up r 3 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_3_8_us r 7 h10)
    (cut7_5_8_us r 3 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed27599 (r : Model) : Yes (asgn r) (seeds 27599) :=
  moveClause r 27599 (sparseMask 0x41904ea06be06d008790909097109bf09d00aed327b32873289336f339735c138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7180 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 5 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_5_9_us r 3 h10)
    (cut3_10_9_5s r h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h11)
    (cut5_3_z_9s r 3 h9)
    (cut5_10_z_us r 3 5 h12)
    (cut5_8_z_10s r 3 h7)
    (cut5_9_z_8s r 3 h8)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut8_3_10_9p r )
    (cut8_5_10_up r 3 h14)
    (cut8_10_z_up r 10 5 h16)
    (cut8_9_10_up r 8)
    (cut9_3_z_up r 8 9 h13)
    (cut9_5_z_up r 8 3 h15)
    (cut9_10_z_up r 8 5)
    (cut9_8_z_10p r 8)

theorem seed27600 (r : Model) : Yes (asgn r) (seeds 27600) :=
  moveClause r 27600 (sparseMask 0x41304d806c00873090f097109bf0aed326f327132933383339b35b53875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7174 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTest r.q 3 5 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_5_8_us r 3 h11)
    (cut3_10_8_5s r h6)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h9)
    (cut5_3_z_8s r 3 h10)
    (cut5_10_z_us r 3 5 h12)
    (cut5_9_z_10s r 3 h7)
    (cut5_8_z_9s r 3 h8)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut9_3_10_up r 8)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut9_8_10_up r 9)
    (cut8_3_9_up r 8 h13)
    (cut8_5_9_up r 3 h14)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)

theorem seed27601 (r : Model) : Yes (asgn r) (seeds 27601) :=
  moveClause r 27601 (sparseMask 0x3700c50145016d0299049704af0625066d069b07030719076f0a4f0af90b8130733079307b308131213125323334e334e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7070 r) rfl
  let h6 := neg h (eq7069 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6508 r) rfl
  let h11 := neg h (eq6505 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 6 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_5_us r 3 h7)
    (cut3_1_5_6s r h5)
    (cut3_0_5_us r 1 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut6_3_z_us r 3 5 h20)
    (cut6_1_z_us r 3 6 h22)
    (cut6_0_z_us r 3 1 h23)
    (cut6_5_z_us r 3 0 h17)
    (cut1_3_6_5s r h6)
    (cut1_6_z_us r 6 3 h15)
    (cut1_0_6_us r 1 h10)
    (cut1_5_6_us r 0 h9)
    (cut0_3_z_5s r 1 h13)
    (cut0_6_z_us r 1 3 h16)
    (cut0_1_z_6s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_6_z_us r 0 3 h14)
    (cut5_1_z_6s r 0 h8)
    (cut5_0_z_us r 0 1 h24)

theorem seed27602 (r : Model) : Yes (asgn r) (seeds 27602) :=
  moveClause r 27602 (sparseMask 0x3700c5029904af0621071909bf09c70a4d0af9314b3233323b329f32a1338b338d34e334e536453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7070 r) rfl
  let h8 := neg h (eq7069 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 6 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_5_us r 3 h14)
    (cut3_1_5_6s r h7)
    (cut3_10_5_us r 1 h13)
    (cut3_5_z_10s r 5 h12)
    (cut6_3_z_us r 3 5 h19)
    (cut6_1_z_us r 3 6 h20)
    (cut6_10_z_us r 3 1 h16)
    (cut6_5_z_10s r 3 h9)
    (cut1_3_6_5s r h8)
    (cut1_6_z_us r 6 3 h18)
    (cut1_10_6_us r 1 h15)
    (cut1_5_6_10s r h6)
    (cut10_3_z_up r 1 5)
    (cut10_6_z_up r 1 3)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut5_3_10_us r 5 h11)
    (cut5_6_10_us r 3 h10)
    (cut5_1_10_6s r h5)
    (cut5_10_z_us r 10 1 h17)

theorem seed27603 (r : Model) : Yes (asgn r) (seeds 27603) :=
  moveClause r 27603 (sparseMask 0x8f00c50145016d03a7049704af0625066d069b0703072f076f09d10af90b8130733079307d308331233127323335433545) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7118 r) rfl
  let h6 := neg h (eq7117 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6509 r) rfl
  let h11 := neg h (eq6506 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 6 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_5_us r 3 h7)
    (cut3_2_5_6s r h5)
    (cut3_0_5_us r 2 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut6_3_z_us r 3 5 h20)
    (cut6_2_z_us r 3 6 h22)
    (cut6_0_z_us r 3 2 h23)
    (cut6_5_z_us r 3 0 h17)
    (cut2_3_6_5s r h6)
    (cut2_6_z_us r 6 3 h15)
    (cut2_0_6_us r 2 h10)
    (cut2_5_6_us r 0 h9)
    (cut0_3_z_5s r 2 h13)
    (cut0_6_z_us r 2 3 h16)
    (cut0_2_z_6s r 2 h11)
    (cut0_5_z_us r 2 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_6_z_us r 0 3 h14)
    (cut5_2_z_6s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed27604 (r : Model) : Yes (asgn r) (seeds 27604) :=
  moveClause r 27604 (sparseMask 0x8f00c50281029903a7049704af063d066d069b0719072f076f0a1d0a5f0af930cf30d3312331273233323d323f35433545) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7118 r) rfl
  let h6 := neg h (eq7117 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 6 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_5_us r 3 h9)
    (cut3_2_5_6s r h5)
    (cut3_1_5_us r 2 h12)
    (cut3_5_z_us r 5 1 h18)
    (cut6_3_z_us r 3 5 h20)
    (cut6_2_z_us r 3 6 h22)
    (cut6_1_z_us r 3 2 h23)
    (cut6_5_z_us r 3 1 h17)
    (cut2_3_6_5s r h6)
    (cut2_6_z_us r 6 3 h15)
    (cut2_1_6_us r 2 h7)
    (cut2_5_6_us r 1 h11)
    (cut1_3_z_5s r 2 h13)
    (cut1_6_z_us r 2 3 h16)
    (cut1_2_z_6s r 2 h8)
    (cut1_5_z_us r 2 1 h19)
    (cut5_3_z_us r 1 5 h21)
    (cut5_6_z_us r 1 3 h14)
    (cut5_2_z_6s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed27605 (r : Model) : Yes (asgn r) (seeds 27605) :=
  moveClause r 27605 (sparseMask 0x8f00d9029903a70719072f099109a909c70a4d0a5f0af9314d31fb31ff323d323f32a332a536853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 6 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h8)
    (cut3_2_10_6s r h5)
    (cut3_1_10_us r 2 h11)
    (cut3_10_z_us r 10 1 h15)
    (cut6_3_z_10s r 3 h7)
    (cut6_2_z_us r 3 6 h19)
    (cut6_1_z_us r 3 2 h20)
    (cut6_10_z_us r 3 1 h14)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h17)
    (cut2_1_6_us r 2 h9)
    (cut2_10_6_us r 1 h13)
    (cut1_3_z_10s r 2 h12)
    (cut1_6_z_us r 2 3 h18)
    (cut1_2_z_6s r 2 h10)
    (cut1_10_z_us r 2 1 h16)
    (cut10_3_z_up r 1 10)
    (cut10_6_z_up r 1 3)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)

theorem seed27606 (r : Model) : Yes (asgn r) (seeds 27606) :=
  moveClause r 27606 (sparseMask 0x8f00d903a703d104d6072f079108e3097d09d00aa90af93139327d32a332a532ab33f5367136853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 6 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h11)
    (cut3_2_10_6s r h5)
    (cut3_8_10_us r 2 h9)
    (cut3_10_z_8s r 10 h12)
    (cut6_3_z_10s r 3 h10)
    (cut6_2_z_us r 3 6 h18)
    (cut6_8_z_us r 3 2 h14)
    (cut6_10_z_8s r 3 h8)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h16)
    (cut2_8_6_us r 2 h13)
    (cut2_10_6_8s r h7)
    (cut8_3_z_10p r 2 h19)
    (cut8_6_z_us r 2 3 h15)
    (cut8_2_z_us r 2 6 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_6_z_up r 8 3)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)

theorem seed27607 (r : Model) : Yes (asgn r) (seeds 27607) :=
  moveClause r 27607 (sparseMask 0x8f00c503a703e204af04ea061b06d0072f079e095709610aaf0af9314332333239328732893377337935433545367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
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
  fiveTestAlt r.q 3 6 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_5_us r 3 h14)
    (cut3_2_5_6s r h7)
    (cut3_9_5_us r 2 h13)
    (cut3_5_z_9s r 5 h12)
    (cut6_3_z_us r 3 5 h19)
    (cut6_2_z_us r 3 6 h20)
    (cut6_9_z_us r 3 2 h16)
    (cut6_5_z_9s r 3 h9)
    (cut2_3_6_5s r h8)
    (cut2_6_z_us r 6 3 h18)
    (cut2_9_6_us r 2 h15)
    (cut2_5_6_9s r h6)
    (cut9_3_z_up r 2 5 h22)
    (cut9_6_z_up r 2 3 h24)
    (cut9_2_z_up r 2 6 h21)
    (cut9_5_z_up r 2 9 h23)
    (cut5_3_9_us r 5 h11)
    (cut5_6_9_us r 3 h10)
    (cut5_2_9_6s r h5)
    (cut5_9_z_us r 9 2 h17)

theorem seed27608 (r : Model) : Yes (asgn r) (seeds 27608) :=
  moveClause r 27608 (sparseMask 0x8f00d903a703e2072f079e096109810aaf0af93143329532a332a532ad3403368336853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 6 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h11)
    (cut3_2_10_6s r h5)
    (cut3_9_10_us r 2 h9)
    (cut3_10_z_9s r 10 h12)
    (cut6_3_z_10s r 3 h10)
    (cut6_2_z_us r 3 6 h16)
    (cut6_9_z_us r 3 2 h14)
    (cut6_10_z_9s r 3 h8)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h15)
    (cut2_9_6_us r 2 h13)
    (cut2_10_6_9s r h7)
    (cut9_3_z_10p r 2)
    (cut9_6_z_up r 2 3 h18)
    (cut9_2_z_up r 2 6 h17)
    (cut9_10_z_up r 2 9)
    (cut10_3_z_up r 9 10)
    (cut10_6_z_up r 9 3)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)

theorem seed27609 (r : Model) : Yes (asgn r) (seeds 27609) :=
  moveClause r 27609 (sparseMask 0x8f00c503a704af0621072f09bf09c70ab30af9314d3233323b329f32a1338b338d35433545368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 6 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_5_us r 3 h14)
    (cut3_2_5_6s r h7)
    (cut3_10_5_us r 2 h13)
    (cut3_5_z_10s r 5 h12)
    (cut6_3_z_us r 3 5 h19)
    (cut6_2_z_us r 3 6 h20)
    (cut6_10_z_us r 3 2 h16)
    (cut6_5_z_10s r 3 h9)
    (cut2_3_6_5s r h8)
    (cut2_6_z_us r 6 3 h18)
    (cut2_10_6_us r 2 h15)
    (cut2_5_6_10s r h6)
    (cut10_3_z_up r 2 5)
    (cut10_6_z_up r 2 3)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut5_3_10_us r 5 h11)
    (cut5_6_10_us r 3 h10)
    (cut5_2_10_6s r h5)
    (cut5_10_z_us r 10 2 h17)

theorem seed27610 (r : Model) : Yes (asgn r) (seeds 27610) :=
  moveClause r 27610 (sparseMask 0x8f00d503a7072f090f09c70ab30af9314d328b328d329532ad3411367336753695) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7270 r) rfl
  let h7 := neg h (eq7269 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 6 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_9_us r 3 h12)
    (cut3_2_9_6s r h6)
    (cut3_10_9_us r 2 h10)
    (cut3_9_z_10s r 9 h9)
    (cut6_3_z_9s r 3 h11)
    (cut6_2_z_us r 3 6 h16)
    (cut6_10_z_us r 3 2 h14)
    (cut6_9_z_10s r 3 h8)
    (cut2_3_6_9s r h7)
    (cut2_6_z_us r 6 3 h15)
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut10_3_z_up r 2 9)
    (cut10_6_z_up r 2 3)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)

theorem seed27611 (r : Model) : Yes (asgn r) (seeds 27611) :=
  moveClause r 27611 (sparseMask 0xcd0103016d018f04c505b105c70703075b078107cb0807083d09fd0af90c0b308b309130bb30bd325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7288 r) rfl
  let h6 := neg h (eq7287 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 6 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h9)
    (cut3_4_7_6s r h6)
    (cut3_0_7_us r 4 h12)
    (cut3_7_z_us r 7 0 h15)
    (cut6_3_z_7s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut6_0_z_us r 3 4 h24)
    (cut6_7_z_us r 3 0 h14)
    (cut4_3_6_7s r h5)
    (cut4_6_z_us r 6 3 h18)
    (cut4_0_6_us r 4 h10)
    (cut4_7_6_us r 0 h7)
    (cut0_3_z_7s r 4 h13)
    (cut0_6_z_us r 4 3 h19)
    (cut0_4_z_6s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_3_z_us r 0 7 h22)
    (cut7_6_z_us r 0 3 h17)
    (cut7_4_z_us r 0 6 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed27612 (r : Model) : Yes (asgn r) (seeds 27612) :=
  moveClause r 27612 (sparseMask 0xcd0103029902af04c505b105c70719075b078107df0807083d0a370af90b253119311d31513155325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7288 r) rfl
  let h6 := neg h (eq7287 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 6 4 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h9)
    (cut3_4_7_6s r h6)
    (cut3_1_7_us r 4 h10)
    (cut3_7_z_us r 7 1 h15)
    (cut6_3_z_7s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut6_1_z_us r 3 4 h24)
    (cut6_7_z_us r 3 1 h14)
    (cut4_3_6_7s r h5)
    (cut4_6_z_us r 6 3 h18)
    (cut4_1_6_us r 4 h12)
    (cut4_7_6_us r 1 h7)
    (cut1_3_z_7s r 4 h11)
    (cut1_6_z_us r 4 3 h19)
    (cut1_4_z_6s r 4 h13)
    (cut1_7_z_us r 4 1 h16)
    (cut7_3_z_us r 1 7 h22)
    (cut7_6_z_us r 1 3 h17)
    (cut7_4_z_us r 1 6 h20)
    (cut7_1_z_us r 1 4 h23)

theorem seed27613 (r : Model) : Yes (asgn r) (seeds 27613) :=
  moveClause r 27613 (sparseMask 0xcd010303a703bd04c505b105c7072f075b078107f30807083d0aa10af90b33311b311f31533157325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7288 r) rfl
  let h6 := neg h (eq7287 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 6 4 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h9)
    (cut3_4_7_6s r h6)
    (cut3_2_7_us r 4 h10)
    (cut3_7_z_us r 7 2 h15)
    (cut6_3_z_7s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut6_2_z_us r 3 4 h24)
    (cut6_7_z_us r 3 2 h14)
    (cut4_3_6_7s r h5)
    (cut4_6_z_us r 6 3 h18)
    (cut4_2_6_us r 4 h12)
    (cut4_7_6_us r 2 h7)
    (cut2_3_z_7s r 4 h11)
    (cut2_6_z_us r 4 3 h19)
    (cut2_4_z_6s r 4 h13)
    (cut2_7_z_us r 4 2 h16)
    (cut7_3_z_us r 2 7 h22)
    (cut7_6_z_us r 2 3 h17)
    (cut7_4_z_us r 2 6 h20)
    (cut7_2_z_us r 2 4 h23)

theorem seed27614 (r : Model) : Yes (asgn r) (seeds 27614) :=
  moveClause r 27614 (sparseMask 0xd9010303a705b1072f075b099d09a909c70ab30af90b33311b311f31fd320132a332a532c336c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 6 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h9)
    (cut3_4_10_6s r h6)
    (cut3_2_10_us r 4 h10)
    (cut3_10_z_us r 10 2 h15)
    (cut6_3_z_10s r 3 h8)
    (cut6_4_z_us r 3 6 h19)
    (cut6_2_z_us r 3 4 h20)
    (cut6_10_z_us r 3 2 h14)
    (cut4_3_6_10s r h5)
    (cut4_6_z_us r 6 3 h17)
    (cut4_2_6_us r 4 h12)
    (cut4_10_6_us r 2 h7)
    (cut2_3_z_10s r 4 h11)
    (cut2_6_z_us r 4 3 h18)
    (cut2_4_z_6s r 4 h13)
    (cut2_10_z_us r 4 2 h16)
    (cut10_3_z_up r 2 10)
    (cut10_6_z_up r 2 3)
    (cut10_4_z_up r 2 6)
    (cut10_2_z_up r 2 4)

theorem seed27615 (r : Model) : Yes (asgn r) (seeds 27615) :=
  moveClause r 27615 (sparseMask 0x41304d9050f05b105c705db075b07810791083d084b086d08ef0af90b633261327332753277327932bd33df36a536a736d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq7295 r) rfl
  let h7 := neg h (eq7294 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6748 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 6 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_4_8_6s r h7)
    (cut3_7_8_us r 4 h11)
    (cut3_8_z_7s r 8 h14)
    (cut6_3_z_8s r 3 h12)
    (cut6_4_z_us r 3 6 h23)
    (cut6_7_z_us r 3 4 h17)
    (cut6_8_z_7s r 3 h8)
    (cut4_3_6_8s r h6)
    (cut4_6_z_us r 6 3 h20)
    (cut4_7_6_us r 4 h9)
    (cut4_8_6_7s r h5)
    (cut7_3_z_8s r 4 h10)
    (cut7_6_z_us r 4 3 h19)
    (cut7_4_z_us r 4 6 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_3_z_us r 7 8 h24)
    (cut8_6_z_us r 7 3 h18)
    (cut8_4_z_us r 7 6 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed27616 (r : Model) : Yes (asgn r) (seeds 27616) :=
  moveClause r 27616 (sparseMask 0x41904ea050f05b105c705ec075b0781079e083d0856090509690af90b633263328b328d328f329132bd33e336b336b536d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq7302 r) rfl
  let h7 := neg h (eq7301 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 6 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_4_9_6s r h7)
    (cut3_7_9_us r 4 h11)
    (cut3_9_z_7s r 9 h14)
    (cut6_3_z_9s r 3 h12)
    (cut6_4_z_us r 3 6 h20)
    (cut6_7_z_us r 3 4 h16)
    (cut6_9_z_7s r 3 h8)
    (cut4_3_6_9s r h6)
    (cut4_6_z_us r 6 3 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_9_6_7s r h5)
    (cut7_3_z_9s r 4 h10)
    (cut7_6_z_us r 4 3 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_3_z_up r 7 9 h21)
    (cut9_6_z_up r 7 3 h23)
    (cut9_4_z_up r 7 6 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed27617 (r : Model) : Yes (asgn r) (seeds 27617) :=
  moveClause r 27617 (sparseMask 0x41f050f05b105c7075b0781083d097909cd0af90b63326532a332a532a732a932bd33e736c136c336d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7319 r) rfl
  let h6 := neg h (eq7309 r) rfl
  let h7 := neg h (eq7308 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6750 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 3 6 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h13)
    (cut3_4_10_6s r h7)
    (cut3_7_10_us r 4 h11)
    (cut3_10_z_7s r 10 h14)
    (cut6_3_z_10s r 3 h12)
    (cut6_4_z_us r 3 6 h20)
    (cut6_7_z_us r 3 4 h16)
    (cut6_10_z_7s r 3 h8)
    (cut4_3_6_10s r h6)
    (cut4_6_z_us r 6 3 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_10_6_7s r h5)
    (cut7_3_z_10s r 4 h10)
    (cut7_6_z_us r 4 3 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_3_z_up r 7 10)
    (cut10_6_z_up r 7 3)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)

theorem seed27618 (r : Model) : Yes (asgn r) (seeds 27618) :=
  moveClause r 27618 (sparseMask 0x40d04d9050f05b105db075b079107bb084b08e308ef0af90b6b325d325f32613277327932bf32dd33eb33ed3697369936dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6748 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 6 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_4_7_6s r h7)
    (cut3_8_7_us r 4 h14)
    (cut3_7_z_8s r 7 h13)
    (cut6_3_z_7s r 3 h15)
    (cut6_4_z_us r 3 6 h23)
    (cut6_8_z_us r 3 4 h18)
    (cut6_7_z_8s r 3 h9)
    (cut4_3_6_7s r h6)
    (cut4_6_z_us r 6 3 h21)
    (cut4_8_6_us r 4 h11)
    (cut4_7_6_8s r h5)
    (cut8_3_z_us r 4 7 h24)
    (cut8_6_z_us r 4 3 h20)
    (cut8_4_z_us r 4 6 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut7_3_8_us r 7 h12)
    (cut7_6_8_us r 3 h8)
    (cut7_4_8_us r 6 h10)
    (cut7_8_z_us r 8 4 h17)

theorem seed27619 (r : Model) : Yes (asgn r) (seeds 27619) :=
  moveClause r 27619 (sparseMask 0x41904d804ea050f05b105db05ec075b0791079e08e308f60909096e0af90b6b327b328b328d329332bf33f136b336b536df) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7323 r) rfl
  let h6 := neg h (eq7302 r) rfl
  let h7 := neg h (eq7301 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6761 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h12)
    (cut3_4_9_6s r h7)
    (cut3_8_9_us r 4 h10)
    (cut3_9_z_8s r 9 h13)
    (cut6_3_z_9s r 3 h11)
    (cut6_4_z_us r 3 6 h18)
    (cut6_8_z_us r 3 4 h14)
    (cut6_9_z_8s r 3 h8)
    (cut4_3_6_9s r h6)
    (cut4_6_z_us r 6 3 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_9_6_8s r h5)
    (cut8_3_z_9p r 4 h19)
    (cut8_6_z_us r 4 3 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_3_z_up r 8 9 h20)
    (cut9_6_z_up r 8 3 h22)
    (cut9_4_z_up r 8 6 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed27620 (r : Model) : Yes (asgn r) (seeds 27620) :=
  moveClause r 27620 (sparseMask 0x40d04ea050f05b105ec075b079e07c10856096109690af90b71325d325f3263328f329132c132ed33f933fb3697369936e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 6 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_4_7_6s r h7)
    (cut3_9_7_us r 4 h14)
    (cut3_7_z_9s r 7 h13)
    (cut6_3_z_7s r 3 h15)
    (cut6_4_z_us r 3 6 h20)
    (cut6_9_z_us r 3 4 h18)
    (cut6_7_z_9s r 3 h9)
    (cut4_3_6_7s r h6)
    (cut4_6_z_us r 6 3 h19)
    (cut4_9_6_us r 4 h11)
    (cut4_7_6_9s r h5)
    (cut9_3_z_up r 4 7 h21)
    (cut9_6_z_up r 4 3 h23)
    (cut9_4_z_up r 4 6 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_3_9_us r 7 h12)
    (cut7_6_9_us r 3 h8)
    (cut7_4_9_us r 6 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed27621 (r : Model) : Yes (asgn r) (seeds 27621) :=
  moveClause r 27621 (sparseMask 0xcd010304ea05b105ec075b079e07c10856096109690af90b71325d325f3263328f329132c132ed33f933fb3697369936e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6749 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 6 4 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_4_7_6s r h7)
    (cut3_9_7_us r 4 h14)
    (cut3_7_z_9s r 7 h13)
    (cut6_3_z_7s r 3 h15)
    (cut6_4_z_us r 3 6 h20)
    (cut6_9_z_us r 3 4 h18)
    (cut6_7_z_9s r 3 h9)
    (cut4_3_6_7s r h6)
    (cut4_6_z_us r 6 3 h19)
    (cut4_9_6_us r 4 h11)
    (cut4_7_6_9s r h5)
    (cut9_3_z_up r 4 7 h21)
    (cut9_6_z_up r 4 3 h23)
    (cut9_4_z_up r 4 6 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_3_9_us r 7 h12)
    (cut7_6_9_us r 3 h8)
    (cut7_4_9_us r 6 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed27622 (r : Model) : Yes (asgn r) (seeds 27622) :=
  moveClause r 27622 (sparseMask 0xd1010304d804ea05b105da05ec075b0790079e087308f60961096e0af90b7132733275327b329332c133ff36a536a736e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7295 r) rfl
  let h7 := neg h (eq7294 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 6 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_4_8_6s r h7)
    (cut3_9_8_us r 4 h11)
    (cut3_8_z_9s r 8 h10)
    (cut6_3_z_8s r 3 h12)
    (cut6_4_z_us r 3 6 h16)
    (cut6_9_z_us r 3 4 h14)
    (cut6_8_z_9s r 3 h8)
    (cut4_3_6_8s r h6)
    (cut4_6_z_us r 6 3 h15)
    (cut4_9_6_us r 4 h9)
    (cut4_8_6_9s r h5)
    (cut9_3_z_up r 4 8 h18)
    (cut9_6_z_up r 4 3 h22)
    (cut9_4_z_up r 4 6 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_3_9_up r 8 h17)
    (cut8_6_9_up r 3 h21)
    (cut8_4_9_up r 6 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed27623 (r : Model) : Yes (asgn r) (seeds 27623) :=
  moveClause r 27623 (sparseMask 0x40104af050f05b10621075b09bf09c70af90b753233323b329f32a132c3338b338d3593359536ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq7158 r) rfl
  let h8 := neg h (eq7157 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6725 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 3 6 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_5_us r 3 h15)
    (cut3_4_5_6s r h8)
    (cut3_10_5_us r 4 h14)
    (cut3_5_z_10s r 5 h13)
    (cut6_3_z_us r 3 5 h20)
    (cut6_4_z_us r 3 6 h19)
    (cut6_10_z_us r 3 4 h16)
    (cut6_5_z_10s r 3 h9)
    (cut4_3_6_5s r h7)
    (cut4_6_z_us r 6 3 h18)
    (cut4_10_6_us r 4 h11)
    (cut4_5_6_10s r h6)
    (cut10_3_z_up r 4 5)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h12)
    (cut5_6_10_us r 3 h10)
    (cut5_4_10_6s r h5)
    (cut5_10_z_us r 10 4 h17)

theorem seed27624 (r : Model) : Yes (asgn r) (seeds 27624) :=
  moveClause r 27624 (sparseMask 0x40d050f05b1075b07c709c709cd0af90b75325d325f326532a732a932c332fd340734093697369936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6750 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 3 6 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_4_7_6s r h7)
    (cut3_10_7_us r 4 h14)
    (cut3_7_z_10s r 7 h13)
    (cut6_3_z_7s r 3 h15)
    (cut6_4_z_us r 3 6 h20)
    (cut6_10_z_us r 3 4 h18)
    (cut6_7_z_10s r 3 h9)
    (cut4_3_6_7s r h6)
    (cut4_6_z_us r 6 3 h19)
    (cut4_10_6_us r 4 h11)
    (cut4_7_6_10s r h5)
    (cut10_3_z_up r 4 7)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h12)
    (cut7_6_10_us r 3 h8)
    (cut7_4_10_us r 6 h10)
    (cut7_10_z_us r 10 4 h17)

theorem seed27625 (r : Model) : Yes (asgn r) (seeds 27625) :=
  moveClause r 27625 (sparseMask 0xcd010305b1075b07c709c709cd0af90b75325d325f326532a732a932c332fd340734093697369936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6750 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 3 6 4 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_4_7_6s r h7)
    (cut3_10_7_us r 4 h14)
    (cut3_7_z_10s r 7 h13)
    (cut6_3_z_7s r 3 h15)
    (cut6_4_z_us r 3 6 h20)
    (cut6_10_z_us r 3 4 h18)
    (cut6_7_z_10s r 3 h9)
    (cut4_3_6_7s r h6)
    (cut4_6_z_us r 6 3 h19)
    (cut4_10_6_us r 4 h11)
    (cut4_7_6_10s r h5)
    (cut10_3_z_up r 4 7)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h12)
    (cut7_6_10_us r 3 h8)
    (cut7_4_10_us r 6 h10)
    (cut7_10_z_us r 10 4 h17)

theorem seed27626 (r : Model) : Yes (asgn r) (seeds 27626) :=
  moveClause r 27626 (sparseMask 0x41304d6050f05b105d8075b078e087909c709d00af90b7532733275327d32ab32c3340d36a536a736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7295 r) rfl
  let h7 := neg h (eq7294 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_4_8_6s r h7)
    (cut3_10_8_us r 4 h11)
    (cut3_8_z_10s r 8 h10)
    (cut6_3_z_8s r 3 h12)
    (cut6_4_z_us r 3 6 h16)
    (cut6_10_z_us r 3 4 h14)
    (cut6_8_z_10s r 3 h8)
    (cut4_3_6_8s r h6)
    (cut4_6_z_us r 6 3 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_8_6_10s r h5)
    (cut10_3_z_up r 4 8)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h17)
    (cut8_6_10_up r 3 h19)
    (cut8_4_10_up r 6 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed27627 (r : Model) : Yes (asgn r) (seeds 27627) :=
  moveClause r 27627 (sparseMask 0xd1010304d605b105d8075b078e087909c709d00af90b7532733275327d32ab32c3340d36a536a736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7295 r) rfl
  let h7 := neg h (eq7294 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 6 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_4_8_6s r h7)
    (cut3_10_8_us r 4 h11)
    (cut3_8_z_10s r 8 h10)
    (cut6_3_z_8s r 3 h12)
    (cut6_4_z_us r 3 6 h16)
    (cut6_10_z_us r 3 4 h14)
    (cut6_8_z_10s r 3 h8)
    (cut4_3_6_8s r h6)
    (cut4_6_z_us r 6 3 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_8_6_10s r h5)
    (cut10_3_z_up r 4 8)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h17)
    (cut8_6_10_up r 3 h19)
    (cut8_4_10_up r 6 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed27628 (r : Model) : Yes (asgn r) (seeds 27628) :=
  moveClause r 27628 (sparseMask 0x419050f05b1075b090f09c70af90b75328b328d329532ad32c3341136b336b536f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7302 r) rfl
  let h7 := neg h (eq7301 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTest r.q 3 6 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_4_9_6s r h7)
    (cut3_10_9_us r 4 h11)
    (cut3_9_z_10s r 9 h10)
    (cut6_3_z_9s r 3 h12)
    (cut6_4_z_us r 3 6 h16)
    (cut6_10_z_us r 3 4 h14)
    (cut6_9_z_10s r 3 h8)
    (cut4_3_6_9s r h6)
    (cut4_6_z_us r 6 3 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_9_6_10s r h5)
    (cut10_3_z_up r 4 9)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)

theorem seed27629 (r : Model) : Yes (asgn r) (seeds 27629) :=
  moveClause r 27629 (sparseMask 0xd5010305b1075b090f09c70af90b75328b328d329532ad32c3341136b336b536f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7302 r) rfl
  let h7 := neg h (eq7301 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAlt r.q 3 6 4 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_4_9_6s r h7)
    (cut3_10_9_us r 4 h11)
    (cut3_9_z_10s r 9 h10)
    (cut6_3_z_9s r 3 h12)
    (cut6_4_z_us r 3 6 h16)
    (cut6_10_z_us r 3 4 h14)
    (cut6_9_z_10s r 3 h8)
    (cut4_3_6_9s r h6)
    (cut4_6_z_us r 6 3 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_9_6_10s r h5)
    (cut10_3_z_up r 4 9)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)

theorem seed27630 (r : Model) : Yes (asgn r) (seeds 27630) :=
  moveClause r 27630 (sparseMask 0x3300cd0131016d018f04c5069b06af076f07810807083d0af90c0b30df30e130e730eb325d325f331b331d3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6842 r) rfl
  let h9 := neg h (eq6841 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 6 5 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h11)
    (cut3_5_7_6s r h6)
    (cut3_0_7_5s r h8)
    (cut3_7_z_us r 7 0 h17)
    (cut6_3_z_7s r 3 h10)
    (cut6_5_z_us r 3 6 h21)
    (cut6_0_z_us r 3 5 h24)
    (cut6_7_z_us r 3 0 h16)
    (cut5_3_6_7s r h5)
    (cut5_6_z_us r 6 3 h19)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h7)
    (cut0_3_5_7s r h9)
    (cut0_6_5_us r 3 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_7_5_us r 0 h12)
    (cut7_3_z_us r 0 7 h22)
    (cut7_6_z_us r 0 3 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut7_0_z_us r 0 5 h23)

theorem seed27631 (r : Model) : Yes (asgn r) (seeds 27631) :=
  moveClause r 27631 (sparseMask 0x3300d10131016d01ab04d9069b06c1076f079108b308e30af90c4d30df30e130e730f532733275331f3321334536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6844 r) rfl
  let h9 := neg h (eq6843 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 6 5 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h11)
    (cut3_5_8_6s r h6)
    (cut3_0_8_5s r h8)
    (cut3_8_z_us r 8 0 h17)
    (cut6_3_z_8s r 3 h10)
    (cut6_5_z_us r 3 6 h21)
    (cut6_0_z_us r 3 5 h24)
    (cut6_8_z_us r 3 0 h16)
    (cut5_3_6_8s r h5)
    (cut5_6_z_us r 6 3 h19)
    (cut5_0_6_us r 5 h13)
    (cut5_8_6_us r 0 h7)
    (cut0_3_5_8s r h9)
    (cut0_6_5_us r 3 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_8_5_us r 0 h12)
    (cut8_3_z_us r 0 8 h22)
    (cut8_6_z_us r 0 3 h18)
    (cut8_5_z_us r 0 6 h20)
    (cut8_0_z_us r 0 5 h23)

theorem seed27632 (r : Model) : Yes (asgn r) (seeds 27632) :=
  moveClause r 27632 (sparseMask 0xcd013101df029902af04c5069b06af076f07810807083d0a370af930e330ed31213125325d325f334134f734f9369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq7080 r) rfl
  let h8 := neg h (eq7079 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 6 5 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h11)
    (cut3_5_7_6s r h6)
    (cut3_1_7_5s r h7)
    (cut3_7_z_us r 7 1 h17)
    (cut6_3_z_7s r 3 h10)
    (cut6_5_z_us r 3 6 h21)
    (cut6_1_z_us r 3 5 h24)
    (cut6_7_z_us r 3 1 h16)
    (cut5_3_6_7s r h5)
    (cut5_6_z_us r 6 3 h19)
    (cut5_1_6_us r 5 h12)
    (cut5_7_6_us r 1 h9)
    (cut1_3_5_7s r h8)
    (cut1_6_5_us r 3 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_7_5_us r 1 h14)
    (cut7_3_z_us r 1 7 h22)
    (cut7_6_z_us r 1 3 h18)
    (cut7_5_z_us r 1 6 h20)
    (cut7_1_z_us r 1 5 h23)

theorem seed27633 (r : Model) : Yes (asgn r) (seeds 27633) :=
  moveClause r 27633 (sparseMask 0xcd013102f303a703bd04c5069b06af076f07810807083d0aa10af930e530ef31233127325d325f334135533555369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq7126 r) rfl
  let h8 := neg h (eq7125 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 6 5 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h11)
    (cut3_5_7_6s r h6)
    (cut3_2_7_5s r h7)
    (cut3_7_z_us r 7 2 h17)
    (cut6_3_z_7s r 3 h10)
    (cut6_5_z_us r 3 6 h21)
    (cut6_2_z_us r 3 5 h24)
    (cut6_7_z_us r 3 2 h16)
    (cut5_3_6_7s r h5)
    (cut5_6_z_us r 6 3 h19)
    (cut5_2_6_us r 5 h12)
    (cut5_7_6_us r 2 h9)
    (cut2_3_5_7s r h8)
    (cut2_6_5_us r 3 h15)
    (cut2_5_z_6s r 5 h13)
    (cut2_7_5_us r 2 h14)
    (cut7_3_z_us r 2 7 h22)
    (cut7_6_z_us r 2 3 h18)
    (cut7_5_z_us r 2 6 h20)
    (cut7_2_z_us r 2 5 h23)

theorem seed27634 (r : Model) : Yes (asgn r) (seeds 27634) :=
  moveClause r 27634 (sparseMask 0x41f050905b10609069b076f09a909c70af90b7532a332a532af32b732b932bb334d35c335c536c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6782 r) rfl
  let h15 := neg h (eq6781 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 3 6 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h15)
    (cut3_5_10_6s r h6)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h17)
    (cut6_3_z_10s r 3 h14)
    (cut6_5_z_us r 3 6 h19)
    (cut6_4_z_us r 3 5 h20)
    (cut6_10_z_us r 3 4 h16)
    (cut5_3_6_10s r h5)
    (cut5_6_z_us r 6 3 h18)
    (cut5_4_6_us r 5 h10)
    (cut5_10_6_us r 4 h9)
    (cut4_3_5_10s r h7)
    (cut4_6_5_us r 3 h13)
    (cut4_5_z_6s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)

theorem seed27635 (r : Model) : Yes (asgn r) (seeds 27635) :=
  moveClause r 27635 (sparseMask 0xcd013104ea069b06d0076f079e07c1085608fd096109690af9325d325f328f32913349337f33f933fb35a7369b369d3703) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq7167 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6771 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 6 5 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_7_us r 3 h16)
    (cut3_5_7_6s r h7)
    (cut3_9_7_5s r h8)
    (cut3_7_z_9s r 7 h14)
    (cut6_3_z_7s r 3 h15)
    (cut6_5_z_us r 3 6 h20)
    (cut6_9_z_us r 3 5 h18)
    (cut6_7_z_9s r 3 h10)
    (cut5_3_6_7s r h6)
    (cut5_6_z_us r 6 3 h19)
    (cut5_9_6_us r 5 h12)
    (cut5_7_6_9s r h5)
    (cut9_3_z_up r 5 7 h21)
    (cut9_6_z_up r 5 3 h23)
    (cut9_5_z_up r 5 6 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut7_3_9_us r 7 h13)
    (cut7_6_9_us r 3 h9)
    (cut7_5_9_us r 6 h11)
    (cut7_9_z_us r 9 5 h17)

theorem seed27636 (r : Model) : Yes (asgn r) (seeds 27636) :=
  moveClause r 27636 (sparseMask 0x41f0609069b06d0076f079e08fd096109810af9329532a332a53349340335cd36c536c73707) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7311 r) rfl
  let h7 := neg h (eq7310 r) rfl
  let h8 := neg h (eq7186 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6774 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h12)
    (cut3_5_10_6s r h7)
    (cut3_9_10_5s r h8)
    (cut3_10_z_9s r 10 h13)
    (cut6_3_z_10s r 3 h11)
    (cut6_5_z_us r 3 6 h16)
    (cut6_9_z_us r 3 5 h14)
    (cut6_10_z_9s r 3 h9)
    (cut5_3_6_10s r h6)
    (cut5_6_z_us r 6 3 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_10_6_9s r h5)
    (cut9_3_z_10p r 5)
    (cut9_6_z_up r 5 3 h18)
    (cut9_5_z_up r 5 6 h17)
    (cut9_10_z_up r 5 9)
    (cut10_3_z_up r 9 10)
    (cut10_6_z_up r 9 3)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)

theorem seed27637 (r : Model) : Yes (asgn r) (seeds 27637) :=
  moveClause r 27637 (sparseMask 0x4190609069b076f090f097109c70af9328b328d32ad334d341135c136b736b9370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7304 r) rfl
  let h7 := neg h (eq7303 r) rfl
  let h8 := neg h (eq7180 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTest r.q 3 6 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_5_9_6s r h7)
    (cut3_10_9_5s r h8)
    (cut3_9_z_10s r 9 h11)
    (cut6_3_z_9s r 3 h12)
    (cut6_5_z_us r 3 6 h16)
    (cut6_10_z_us r 3 5 h14)
    (cut6_9_z_10s r 3 h9)
    (cut5_3_6_9s r h6)
    (cut5_6_z_us r 6 3 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_9_6_10s r h5)
    (cut10_3_z_up r 5 9)
    (cut10_6_z_up r 5 3)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)

theorem seed27638 (r : Model) : Yes (asgn r) (seeds 27638) :=
  moveClause r 27638 (sparseMask 0x41f051505c7078107b5083d09a909c709cd0af90b7532a332a532a932bd32c932cb32d136c937b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7312 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 6 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h14)
    (cut3_7_10_6s r h7)
    (cut3_4_10_7s r h6)
    (cut3_10_z_us r 10 4 h17)
    (cut6_3_z_10s r 3 h13)
    (cut6_7_z_us r 3 6 h18)
    (cut6_4_z_7s r 3 h9)
    (cut6_10_z_us r 3 4 h16)
    (cut7_3_z_10s r 6 h12)
    (cut7_6_z_us r 6 3 h19)
    (cut7_4_z_us r 6 7 h20)
    (cut7_10_z_us r 6 4 h15)
    (cut4_3_7_10s r h5)
    (cut4_6_7_us r 3 h10)
    (cut4_7_z_6s r 7 h11)
    (cut4_10_7_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut10_7_z_up r 4 6)
    (cut10_4_z_up r 4 7)

theorem seed27639 (r : Model) : Yes (asgn r) (seeds 27639) :=
  moveClause r 27639 (sparseMask 0x40d04c504d9051b05db078107910807083d084b086908e308ef0af90b63325d325f32bf32d732d932db32dd369f37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 6 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h14)
    (cut3_8_7_6s r h7)
    (cut3_4_7_8s r h6)
    (cut3_7_z_us r 7 4 h19)
    (cut6_3_z_7s r 3 h13)
    (cut6_8_z_us r 3 6 h16)
    (cut6_4_z_8s r 3 h10)
    (cut6_7_z_us r 3 4 h18)
    (cut8_3_z_us r 6 7 h23)
    (cut8_6_z_us r 6 3 h20)
    (cut8_4_z_us r 6 8 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut4_3_8_7s r h5)
    (cut4_6_8_us r 3 h11)
    (cut4_8_z_6s r 8 h12)
    (cut4_7_8_us r 4 h9)
    (cut7_3_z_us r 4 7 h24)
    (cut7_6_z_us r 4 3 h21)
    (cut7_8_z_us r 4 6 h15)
    (cut7_4_z_8s r 4 h8)

theorem seed27640 (r : Model) : Yes (asgn r) (seeds 27640) :=
  moveClause r 27640 (sparseMask 0x41904d804ea051b05db05ec0791079e086908e308f6093d0961096e0af90b71328b328d32bf32d732d932df36bd38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7306 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_8_9_6s r h7)
    (cut3_4_9_8s r h6)
    (cut3_9_z_us r 9 4 h15)
    (cut6_3_z_9s r 3 h12)
    (cut6_8_z_us r 3 6 h16)
    (cut6_4_z_8s r 3 h9)
    (cut6_9_z_us r 3 4 h14)
    (cut8_3_z_9p r 6 h19)
    (cut8_6_z_us r 6 3 h17)
    (cut8_4_z_us r 6 8 h18)
    (cut8_9_z_up r 6 4 h24)
    (cut4_3_8_9s r h5)
    (cut4_6_8_us r 3 h10)
    (cut4_8_z_6s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_3_z_up r 4 9 h20)
    (cut9_6_z_up r 4 3 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed27641 (r : Model) : Yes (asgn r) (seeds 27641) :=
  moveClause r 27641 (sparseMask 0x41f04d6051b05db0791086908e309a909c709d00af90b7532a332a532bf32d732d932e136cb38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7313 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h13)
    (cut3_8_10_6s r h7)
    (cut3_4_10_8s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut6_3_z_10s r 3 h12)
    (cut6_8_z_us r 3 6 h16)
    (cut6_4_z_8s r 3 h9)
    (cut6_10_z_us r 3 4 h14)
    (cut8_3_z_10p r 6 h19)
    (cut8_6_z_us r 6 3 h17)
    (cut8_4_z_us r 6 8 h18)
    (cut8_10_z_up r 6 4 h20)
    (cut4_3_8_10s r h5)
    (cut4_6_8_us r 3 h10)
    (cut4_8_z_6s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut10_8_z_up r 4 6)
    (cut10_4_z_up r 4 8)

theorem seed27642 (r : Model) : Yes (asgn r) (seeds 27642) :=
  moveClause r 27642 (sparseMask 0x41904d804ea061506c106d00791079e086908e308f608fd0961096e0af93239328b328d334533633365336f36bd385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7306 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_8_9_6s r h7)
    (cut3_5_9_8s r h6)
    (cut3_9_z_5s r 9 h14)
    (cut6_3_z_9s r 3 h12)
    (cut6_8_z_us r 3 6 h16)
    (cut6_5_z_8s r 3 h9)
    (cut6_9_z_us r 3 5 h15)
    (cut8_3_z_9p r 6 h19)
    (cut8_6_z_us r 6 3 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_9_z_up r 6 5 h24)
    (cut5_3_8_9s r h5)
    (cut5_6_8_us r 3 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_9_8_us r 5 h8)
    (cut9_3_z_up r 5 9 h20)
    (cut9_6_z_up r 5 3 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut9_5_z_up r 5 8 h21)

theorem seed27643 (r : Model) : Yes (asgn r) (seeds 27643) :=
  moveClause r 27643 (sparseMask 0x41f04d6061506c10791086908e3097109c709d00af9323b32a332a5334533633365337336cb386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7313 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h13)
    (cut3_8_10_6s r h7)
    (cut3_5_10_8s r h6)
    (cut3_10_z_5s r 10 h14)
    (cut6_3_z_10s r 3 h12)
    (cut6_8_z_us r 3 6 h16)
    (cut6_5_z_8s r 3 h9)
    (cut6_10_z_us r 3 5 h15)
    (cut8_3_z_10p r 6 h19)
    (cut8_6_z_us r 6 3 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_10_z_up r 6 5 h20)
    (cut5_3_8_10s r h5)
    (cut5_6_8_us r 3 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed27644 (r : Model) : Yes (asgn r) (seeds 27644) :=
  moveClause r 27644 (sparseMask 0x41904c404d804ea0791079e07bb084b0856086908e308ef08f609050968096e0af93263328b328d33e333eb33ed36bd3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7306 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h11)
    (cut3_8_9_6s r h6)
    (cut3_7_9_8s r h5)
    (cut3_9_z_7s r 9 h12)
    (cut6_3_z_9s r 3 h10)
    (cut6_8_z_us r 3 6 h14)
    (cut6_7_z_8s r 3 h8)
    (cut6_9_z_7s r 3 h9)
    (cut8_3_z_9p r 6 h18)
    (cut8_6_z_us r 6 3 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut7_3_8_9p r h17)
    (cut7_6_8_us r 3 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_3_z_up r 7 9 h19)
    (cut9_6_z_up r 7 3 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed27645 (r : Model) : Yes (asgn r) (seeds 27645) :=
  moveClause r 27645 (sparseMask 0x41f04c204d6079107bb084b086908e308ef097909cc09d00af9326532a332a533e733eb33ed36cb3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7313 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h11)
    (cut3_8_10_6s r h6)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut6_3_z_10s r 3 h10)
    (cut6_8_z_us r 3 6 h14)
    (cut6_7_z_8s r 3 h8)
    (cut6_10_z_7s r 3 h9)
    (cut8_3_z_10p r 6 h18)
    (cut8_6_z_us r 6 3 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut7_3_8_10p r h17)
    (cut7_6_8_us r 3 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_3_z_up r 7 10)
    (cut10_6_z_up r 7 3)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)

theorem seed27646 (r : Model) : Yes (asgn r) (seeds 27646) :=
  moveClause r 27646 (sparseMask 0x41f04d60791079e086908e308f60909096e09810af9329532a332a533f1340336cb3875) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7313 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h10)
    (cut3_8_10_6s r h6)
    (cut3_9_10_8s r h5)
    (cut3_10_z_9s r 10 h11)
    (cut6_3_z_10s r 3 h9)
    (cut6_8_z_us r 3 6 h12)
    (cut6_9_z_8s r 3 h8)
    (cut6_10_z_9s r 3 h7)
    (cut8_3_z_10p r 6 h14)
    (cut8_6_z_us r 6 3 h13)
    (cut8_9_z_up r 6 8 h17)
    (cut8_10_z_9p r 6)
    (cut9_3_z_10p r 8)
    (cut9_6_z_up r 8 3 h15)
    (cut9_8_z_up r 8 6 h16)
    (cut9_10_z_up r 8 9)
    (cut10_3_z_up r 9 10)
    (cut10_6_z_up r 9 3)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)

theorem seed27647 (r : Model) : Yes (asgn r) (seeds 27647) :=
  moveClause r 27647 (sparseMask 0x41904d80791086908e3090f097d09d00af9328b328d32ad33f5341136bd3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7306 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_9_us r 3 h11)
    (cut3_8_9_6s r h6)
    (cut3_10_9_8s r h5)
    (cut3_9_z_10s r 9 h9)
    (cut6_3_z_9s r 3 h10)
    (cut6_8_z_us r 3 6 h12)
    (cut6_10_z_8s r 3 h8)
    (cut6_9_z_10s r 3 h7)
    (cut8_3_z_9p r 6 h14)
    (cut8_6_z_us r 6 3 h13)
    (cut8_10_z_up r 6 8 h15)
    (cut8_9_z_10p r 6)
    (cut10_3_z_up r 8 9)
    (cut10_6_z_up r 8 3)
    (cut10_8_z_up r 8 6)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)

theorem seed27648 (r : Model) : Yes (asgn r) (seeds 27648) :=
  moveClause r 27648 (sparseMask 0x40d04c504ea052105ec0781079e0807083d08560901096109690af90b63325d325f32c132e732e932eb32ed36a137a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 6 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h14)
    (cut3_9_7_6s r h7)
    (cut3_4_7_9s r h6)
    (cut3_7_z_us r 7 4 h18)
    (cut6_3_z_7s r 3 h13)
    (cut6_9_z_us r 3 6 h16)
    (cut6_4_z_9s r 3 h10)
    (cut6_7_z_us r 3 4 h17)
    (cut9_3_z_up r 6 7 h21)
    (cut9_6_z_up r 6 3 h23)
    (cut9_4_z_up r 6 9 h22)
    (cut9_7_z_up r 6 4 h24)
    (cut4_3_9_7s r h5)
    (cut4_6_9_us r 3 h11)
    (cut4_9_z_6s r 9 h12)
    (cut4_7_9_us r 4 h9)
    (cut7_3_z_us r 4 7 h20)
    (cut7_6_z_us r 4 3 h19)
    (cut7_9_z_us r 4 6 h15)
    (cut7_4_z_9s r 4 h8)

theorem seed27649 (r : Model) : Yes (asgn r) (seeds 27649) :=
  moveClause r 27649 (sparseMask 0x41304d904ea052105da05ec0791079e08b308e308f609010961096e0af90b6b3273327532c132e732e932ef36af38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_9_8_6s r h7)
    (cut3_4_8_9s r h6)
    (cut3_8_z_us r 8 4 h16)
    (cut6_3_z_8s r 3 h12)
    (cut6_9_z_us r 3 6 h14)
    (cut6_4_z_9s r 3 h9)
    (cut6_8_z_us r 3 4 h15)
    (cut9_3_z_up r 6 8 h19)
    (cut9_6_z_up r 6 3 h22)
    (cut9_4_z_up r 6 9 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut4_3_9_8s r h5)
    (cut4_6_9_us r 3 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_3_z_us r 4 8 h18)
    (cut8_6_z_us r 4 3 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed27650 (r : Model) : Yes (asgn r) (seeds 27650) :=
  moveClause r 27650 (sparseMask 0x41f052105ec079e0901096109a909c70af90b7532a332a532c132e732e932f136cd38cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7314 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h13)
    (cut3_9_10_6s r h7)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut6_3_z_10s r 3 h12)
    (cut6_9_z_us r 3 6 h16)
    (cut6_4_z_9s r 3 h9)
    (cut6_10_z_us r 3 4 h14)
    (cut9_3_z_10p r 6)
    (cut9_6_z_up r 6 3 h18)
    (cut9_4_z_up r 6 9 h17)
    (cut9_10_z_up r 6 4)
    (cut4_3_9_10s r h5)
    (cut4_6_9_us r 3 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut10_9_z_up r 4 6)
    (cut10_4_z_up r 4 9)

theorem seed27651 (r : Model) : Yes (asgn r) (seeds 27651) :=
  moveClause r 27651 (sparseMask 0x41304d904ea061b06c006d00791079e086508e308f609010961096e0af9323732733275334933773379338336af385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_9_8_6s r h7)
    (cut3_5_8_9s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut6_3_z_8s r 3 h12)
    (cut6_9_z_us r 3 6 h15)
    (cut6_5_z_9s r 3 h9)
    (cut6_8_z_us r 3 5 h16)
    (cut9_3_z_up r 6 8 h19)
    (cut9_6_z_up r 6 3 h22)
    (cut9_5_z_up r 6 9 h21)
    (cut9_8_z_up r 6 5 h23)
    (cut5_3_9_8s r h5)
    (cut5_6_9_us r 3 h10)
    (cut5_9_z_6s r 9 h11)
    (cut5_8_9_us r 5 h8)
    (cut8_3_z_us r 5 8 h18)
    (cut8_6_z_us r 5 3 h17)
    (cut8_9_z_up r 5 6 h24)
    (cut8_5_z_9p r 5 h20)

theorem seed27652 (r : Model) : Yes (asgn r) (seeds 27652) :=
  moveClause r 27652 (sparseMask 0x41f061b06d0079e09010961097109c70af9323b32a332a5334933773379338736cd38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7314 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h13)
    (cut3_9_10_6s r h7)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h14)
    (cut6_3_z_10s r 3 h12)
    (cut6_9_z_us r 3 6 h16)
    (cut6_5_z_9s r 3 h9)
    (cut6_10_z_us r 3 5 h15)
    (cut9_3_z_10p r 6)
    (cut9_6_z_up r 6 3 h18)
    (cut9_5_z_up r 6 9 h17)
    (cut9_10_z_up r 6 5)
    (cut5_3_9_10s r h5)
    (cut5_6_9_us r 3 h10)
    (cut5_9_z_6s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut10_9_z_up r 5 6)
    (cut10_5_z_up r 5 9)

theorem seed27653 (r : Model) : Yes (asgn r) (seeds 27653) :=
  moveClause r 27653 (sparseMask 0x41f04c0079e07c10856090109610969097909ca0af9326532a332a533e733f933fb36cd38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7314 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 6 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h11)
    (cut3_9_10_6s r h6)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h12)
    (cut6_3_z_10s r 3 h10)
    (cut6_9_z_us r 3 6 h14)
    (cut6_7_z_9s r 3 h8)
    (cut6_10_z_7s r 3 h9)
    (cut9_3_z_10p r 6)
    (cut9_6_z_up r 6 3 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut7_3_9_10p r h15)
    (cut7_6_9_us r 3 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_3_z_up r 7 10)
    (cut10_6_z_up r 7 3)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed27654 (r : Model) : Yes (asgn r) (seeds 27654) :=
  moveClause r 27654 (sparseMask 0x41f0790079e087308f609010961096e097d0af9327d32a332a533f533ff36cd38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7314 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 6 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_10_us r 3 h10)
    (cut3_9_10_6s r h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h11)
    (cut6_3_z_10s r 3 h9)
    (cut6_9_z_us r 3 6 h12)
    (cut6_8_z_9s r 3 h7)
    (cut6_10_z_8s r 3 h8)
    (cut9_3_z_10p r 6)
    (cut9_6_z_up r 6 3 h14)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut8_3_9_10p r )
    (cut8_6_9_up r 3 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut8_10_9_up r 8)
    (cut10_3_z_up r 8 10)
    (cut10_6_z_up r 8 3)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)

theorem seed27655 (r : Model) : Yes (asgn r) (seeds 27655) :=
  moveClause r 27655 (sparseMask 0x41304d604ea078e079e08790901096109810af93273327532ab3403340d36af3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7299 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_8_us r 3 h11)
    (cut3_9_8_6s r h6)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h9)
    (cut6_3_z_8s r 3 h10)
    (cut6_9_z_us r 3 6 h12)
    (cut6_10_z_9s r 3 h8)
    (cut6_8_z_10s r 3 h7)
    (cut9_3_z_up r 6 8 h14)
    (cut9_6_z_up r 6 3 h16)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut10_3_z_up r 9 8)
    (cut10_6_z_up r 9 3)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut8_3_10_up r 8 h13)
    (cut8_6_10_up r 3 h15)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)

theorem seed27656 (r : Model) : Yes (asgn r) (seeds 27656) :=
  moveClause r 27656 (sparseMask 0x40d04c5052707810807083d097509c709cd0af90b63325d325f32c332f732f932fb32fd36a337b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 6 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_7_us r 3 h14)
    (cut3_10_7_6s r h7)
    (cut3_4_7_10s r h6)
    (cut3_7_z_us r 7 4 h18)
    (cut6_3_z_7s r 3 h13)
    (cut6_10_z_us r 3 6 h16)
    (cut6_4_z_10s r 3 h10)
    (cut6_7_z_us r 3 4 h17)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut4_3_10_7s r h5)
    (cut4_6_10_us r 3 h11)
    (cut4_10_z_6s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_3_z_us r 4 7 h20)
    (cut7_6_z_us r 4 3 h19)
    (cut7_10_z_us r 4 6 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed27657 (r : Model) : Yes (asgn r) (seeds 27657) :=
  moveClause r 27657 (sparseMask 0x41304d9052705d8079108b308e3097509c709d00af90b6b3273327532c332f732f932ff36b138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_10_8_6s r h7)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h16)
    (cut6_3_z_8s r 3 h12)
    (cut6_10_z_us r 3 6 h14)
    (cut6_4_z_10s r 3 h9)
    (cut6_8_z_us r 3 4 h15)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut4_3_10_8s r h5)
    (cut4_6_10_us r 3 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_3_z_us r 4 8 h18)
    (cut8_6_z_us r 4 3 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed27658 (r : Model) : Yes (asgn r) (seeds 27658) :=
  moveClause r 27658 (sparseMask 0x41904ea0527079e093d0961097509c70af90b71328b328d32c332f732f9330136bf38cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_10_9_6s r h7)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h16)
    (cut6_3_z_9s r 3 h12)
    (cut6_10_z_us r 3 6 h14)
    (cut6_4_z_10s r 3 h9)
    (cut6_9_z_us r 3 4 h15)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut4_3_10_9s r h5)
    (cut4_6_10_us r 3 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_3_z_up r 4 9 h17)
    (cut9_6_z_up r 4 3 h18)
    (cut9_10_z_up r 4 6)
    (cut9_4_z_10p r 4)

theorem seed27659 (r : Model) : Yes (asgn r) (seeds 27659) :=
  moveClause r 27659 (sparseMask 0x41304d9062106be0791086508e3097509c709d00af9323732733275334d338b338d339736b1386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h13)
    (cut3_10_8_6s r h7)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut6_3_z_8s r 3 h12)
    (cut6_10_z_us r 3 6 h15)
    (cut6_5_z_10s r 3 h9)
    (cut6_8_z_us r 3 5 h16)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut5_3_10_8s r h5)
    (cut5_6_10_us r 3 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_3_z_us r 5 8 h18)
    (cut8_6_z_us r 5 3 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed27660 (r : Model) : Yes (asgn r) (seeds 27660) :=
  moveClause r 27660 (sparseMask 0x41904ea0621079e08fd0961097509c70af93239328b328d334d338b338d339b36bf38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 6 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h13)
    (cut3_10_9_6s r h7)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h14)
    (cut6_3_z_9s r 3 h12)
    (cut6_10_z_us r 3 6 h15)
    (cut6_5_z_10s r 3 h9)
    (cut6_9_z_us r 3 5 h16)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut5_3_10_9s r h5)
    (cut5_6_10_us r 3 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_3_z_up r 5 9 h17)
    (cut9_6_z_up r 5 3 h18)
    (cut9_10_z_up r 5 6)
    (cut9_5_z_10p r 5)

theorem seed27661 (r : Model) : Yes (asgn r) (seeds 27661) :=
  moveClause r 27661 (sparseMask 0x41304c204d9079107c70848086d08ec097509c709cd09d00af932613273327533df3407340936b13873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_8_us r 3 h11)
    (cut3_10_8_6s r h6)
    (cut3_7_8_10s r h5)
    (cut3_8_z_7s r 8 h12)
    (cut6_3_z_8s r 3 h10)
    (cut6_10_z_us r 3 6 h14)
    (cut6_7_z_10s r 3 h8)
    (cut6_8_z_7s r 3 h9)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut7_3_10_8p r h17)
    (cut7_6_10_us r 3 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_3_z_us r 7 8 h16)
    (cut8_6_z_us r 7 3 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed27662 (r : Model) : Yes (asgn r) (seeds 27662) :=
  moveClause r 27662 (sparseMask 0x41904c004ea079e07c709050966097509c709cd0af93263328b328d33e33407340936bf38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 6 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h11)
    (cut3_10_9_6s r h6)
    (cut3_7_9_10s r h5)
    (cut3_9_z_7s r 9 h12)
    (cut6_3_z_9s r 3 h10)
    (cut6_10_z_us r 3 6 h14)
    (cut6_7_z_10s r 3 h8)
    (cut6_9_z_7s r 3 h9)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut7_3_10_9p r h15)
    (cut7_6_10_us r 3 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_3_z_up r 7 9 h16)
    (cut9_6_z_up r 7 3 h17)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)

theorem seed27663 (r : Model) : Yes (asgn r) (seeds 27663) :=
  moveClause r 27663 (sparseMask 0x41904ea078e079e08790909097509c709d00af9327b328b328d33f1340d36bf38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 6 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_6_9_us r 3 h10)
    (cut3_10_9_6s r h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h11)
    (cut6_3_z_9s r 3 h9)
    (cut6_10_z_us r 3 6 h12)
    (cut6_8_z_10s r 3 h7)
    (cut6_9_z_8s r 3 h8)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut8_3_10_9p r )
    (cut8_6_10_up r 3 h14)
    (cut8_10_z_up r 10 6 h16)
    (cut8_9_10_up r 8)
    (cut9_3_z_up r 8 9 h13)
    (cut9_6_z_up r 8 3 h15)
    (cut9_10_z_up r 8 6)
    (cut9_8_z_10p r 8)

theorem seed27664 (r : Model) : Yes (asgn r) (seeds 27664) :=
  moveClause r 27664 (sparseMask 0x41304d807900873090f097509c70af932733275329333ff341136b13875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTest r.q 3 6 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_6_8_us r 3 h11)
    (cut3_10_8_6s r h6)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h9)
    (cut6_3_z_8s r 3 h10)
    (cut6_10_z_us r 3 6 h12)
    (cut6_9_z_10s r 3 h7)
    (cut6_8_z_9s r 3 h8)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut9_3_10_up r 8)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)
    (cut9_8_10_up r 9)
    (cut8_3_9_up r 8 h13)
    (cut8_6_9_up r 3 h14)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)

theorem seed27665 (r : Model) : Yes (asgn r) (seeds 27665) :=
  moveClause r 27665 (sparseMask 0x4100c50145018f02af049704c50625066d06af07cb07df082d0a4f0b030b81307330793087308d31613165323534f734f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7080 r) rfl
  let h6 := neg h (eq7079 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 7 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h7)
    (cut3_1_5_7s r h5)
    (cut3_0_5_us r 1 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut7_3_z_us r 3 5 h20)
    (cut7_1_z_us r 3 7 h22)
    (cut7_0_z_us r 3 1 h23)
    (cut7_5_z_us r 3 0 h17)
    (cut1_3_7_5s r h6)
    (cut1_7_z_us r 7 3 h15)
    (cut1_0_7_us r 1 h10)
    (cut1_5_7_us r 0 h9)
    (cut0_3_z_5s r 1 h13)
    (cut0_7_z_us r 1 3 h16)
    (cut0_1_z_7s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_7_z_us r 0 3 h14)
    (cut5_1_z_7s r 0 h8)
    (cut5_0_z_us r 0 1 h24)

theorem seed27666 (r : Model) : Yes (asgn r) (seeds 27666) :=
  moveClause r 27666 (sparseMask 0x4100c9016d018f02af04af04c507030745078107cb07df083d0a4f0b030bc7307f30853087308d3169316d324935fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 7 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h7)
    (cut3_1_6_7s r h5)
    (cut3_0_6_us r 1 h12)
    (cut3_6_z_us r 6 0 h18)
    (cut7_3_z_us r 3 6 h20)
    (cut7_1_z_us r 3 7 h22)
    (cut7_0_z_us r 3 1 h23)
    (cut7_6_z_us r 3 0 h17)
    (cut1_3_7_6s r h6)
    (cut1_7_z_us r 7 3 h15)
    (cut1_0_7_us r 1 h10)
    (cut1_6_7_us r 0 h9)
    (cut0_3_z_6s r 1 h13)
    (cut0_7_z_us r 1 3 h16)
    (cut0_1_z_7s r 1 h11)
    (cut0_6_z_us r 1 0 h19)
    (cut6_3_z_us r 0 6 h21)
    (cut6_7_z_us r 0 3 h14)
    (cut6_1_z_7s r 0 h8)
    (cut6_0_z_us r 0 1 h24)

theorem seed27667 (r : Model) : Yes (asgn r) (seeds 27667) :=
  moveClause r 27667 (sparseMask 0x4100c902af03a703bd04af04c5072f0745078107df07f3083d09e30a970b03311331173169316d32493251325335fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h9)
    (cut3_1_6_7s r h5)
    (cut3_2_6_us r 1 h12)
    (cut3_6_z_us r 6 2 h18)
    (cut7_3_z_us r 3 6 h20)
    (cut7_1_z_us r 3 7 h24)
    (cut7_2_z_us r 3 1 h22)
    (cut7_6_z_us r 3 2 h17)
    (cut1_3_7_6s r h6)
    (cut1_7_z_us r 7 3 h16)
    (cut1_2_7_us r 1 h8)
    (cut1_6_7_us r 2 h11)
    (cut2_3_z_6s r 1 h13)
    (cut2_7_z_us r 1 3 h15)
    (cut2_1_z_7s r 1 h7)
    (cut2_6_z_us r 1 2 h19)
    (cut6_3_z_us r 2 6 h21)
    (cut6_7_z_us r 2 3 h14)
    (cut6_1_z_7s r 2 h10)
    (cut6_2_z_us r 2 1 h23)

theorem seed27668 (r : Model) : Yes (asgn r) (seeds 27668) :=
  moveClause r 27668 (sparseMask 0x4100c902af02c304c504d906f3079107df084b08e308ef0a410b0331753249324b3273327533eb33ed35fb35fd371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7210 r) rfl
  let h8 := neg h (eq7209 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 1 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_1_6_7s r h7)
    (cut3_8_6_us r 1 h13)
    (cut3_6_z_8s r 6 h12)
    (cut7_3_z_us r 3 6 h22)
    (cut7_1_z_us r 3 7 h24)
    (cut7_8_z_us r 3 1 h16)
    (cut7_6_z_8s r 3 h9)
    (cut1_3_7_6s r h8)
    (cut1_7_z_us r 7 3 h19)
    (cut1_8_7_us r 1 h15)
    (cut1_6_7_8s r h6)
    (cut8_3_z_us r 1 6 h21)
    (cut8_7_z_us r 1 3 h18)
    (cut8_1_z_us r 1 7 h23)
    (cut8_6_z_us r 1 8 h20)
    (cut6_3_8_us r 6 h11)
    (cut6_7_8_us r 3 h10)
    (cut6_1_8_7s r h5)
    (cut6_8_z_us r 8 1 h17)

theorem seed27669 (r : Model) : Yes (asgn r) (seeds 27669) :=
  moveClause r 27669 (sparseMask 0x4100c502af02d404c504ea061b06d007df0856095709690a490b03317f3235323932873289337d337f34f734f937333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq7080 r) rfl
  let h8 := neg h (eq7079 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 7 1 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h14)
    (cut3_1_5_7s r h7)
    (cut3_9_5_us r 1 h13)
    (cut3_5_z_9s r 5 h12)
    (cut7_3_z_us r 3 5 h19)
    (cut7_1_z_us r 3 7 h20)
    (cut7_9_z_us r 3 1 h16)
    (cut7_5_z_9s r 3 h9)
    (cut1_3_7_5s r h8)
    (cut1_7_z_us r 7 3 h18)
    (cut1_9_7_us r 1 h15)
    (cut1_5_7_9s r h6)
    (cut9_3_z_up r 1 5 h22)
    (cut9_7_z_up r 1 3 h24)
    (cut9_1_z_up r 1 7 h21)
    (cut9_5_z_up r 1 9 h23)
    (cut5_3_9_us r 5 h11)
    (cut5_7_9_us r 3 h10)
    (cut5_1_9_7s r h5)
    (cut5_9_z_us r 9 1 h17)

theorem seed27670 (r : Model) : Yes (asgn r) (seeds 27670) :=
  moveClause r 27670 (sparseMask 0x4100c502af04c5062107df09bf09cd0a4d0b0331893235323b329f32a13391339334f734f9374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7080 r) rfl
  let h8 := neg h (eq7079 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h14)
    (cut3_1_5_7s r h7)
    (cut3_10_5_us r 1 h13)
    (cut3_5_z_10s r 5 h12)
    (cut7_3_z_us r 3 5 h19)
    (cut7_1_z_us r 3 7 h20)
    (cut7_10_z_us r 3 1 h16)
    (cut7_5_z_10s r 3 h9)
    (cut1_3_7_5s r h8)
    (cut1_7_z_us r 7 3 h18)
    (cut1_10_7_us r 1 h15)
    (cut1_5_7_10s r h6)
    (cut10_3_z_up r 1 5)
    (cut10_7_z_up r 1 3)
    (cut10_1_z_up r 1 7)
    (cut10_5_z_up r 1 10)
    (cut5_3_10_us r 5 h11)
    (cut5_7_10_us r 3 h10)
    (cut5_1_10_7s r h5)
    (cut5_10_z_us r 10 1 h17)

theorem seed27671 (r : Model) : Yes (asgn r) (seeds 27671) :=
  moveClause r 27671 (sparseMask 0x4100c902af04c506ff07df09c709cd0a4d0b0331893249324f32a332a53407340935fb35fd374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7210 r) rfl
  let h8 := neg h (eq7209 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_1_6_7s r h7)
    (cut3_10_6_us r 1 h13)
    (cut3_6_z_10s r 6 h12)
    (cut7_3_z_us r 3 6 h19)
    (cut7_1_z_us r 3 7 h20)
    (cut7_10_z_us r 3 1 h16)
    (cut7_6_z_10s r 3 h9)
    (cut1_3_7_6s r h8)
    (cut1_7_z_us r 7 3 h18)
    (cut1_10_7_us r 1 h15)
    (cut1_6_7_10s r h6)
    (cut10_3_z_up r 1 6)
    (cut10_7_z_up r 1 3)
    (cut10_1_z_up r 1 7)
    (cut10_6_z_up r 1 10)
    (cut6_3_10_us r 6 h11)
    (cut6_7_10_us r 3 h10)
    (cut6_1_10_7s r h5)
    (cut6_10_z_us r 10 1 h17)

theorem seed27672 (r : Model) : Yes (asgn r) (seeds 27672) :=
  moveClause r 27672 (sparseMask 0x9300c50145018f03bd049704c50625066d06af07cb07f3082d09d10b030b81307330793089308f31633167323535533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6512 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 7 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h7)
    (cut3_2_5_7s r h5)
    (cut3_0_5_us r 2 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut7_3_z_us r 3 5 h20)
    (cut7_2_z_us r 3 7 h22)
    (cut7_0_z_us r 3 2 h23)
    (cut7_5_z_us r 3 0 h17)
    (cut2_3_7_5s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut2_0_7_us r 2 h10)
    (cut2_5_7_us r 0 h9)
    (cut0_3_z_5s r 2 h13)
    (cut0_7_z_us r 2 3 h16)
    (cut0_2_z_7s r 2 h11)
    (cut0_5_z_us r 2 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_7_z_us r 0 3 h14)
    (cut5_2_z_7s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed27673 (r : Model) : Yes (asgn r) (seeds 27673) :=
  moveClause r 27673 (sparseMask 0x9300c9016d018f03bd04af04c507030745078107cb07f3083d09d10b030bc7307f30853089308f316b316f3249364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6512 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 7 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h7)
    (cut3_2_6_7s r h5)
    (cut3_0_6_us r 2 h12)
    (cut3_6_z_us r 6 0 h18)
    (cut7_3_z_us r 3 6 h20)
    (cut7_2_z_us r 3 7 h22)
    (cut7_0_z_us r 3 2 h23)
    (cut7_6_z_us r 3 0 h17)
    (cut2_3_7_6s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut2_0_7_us r 2 h10)
    (cut2_6_7_us r 0 h9)
    (cut0_3_z_6s r 2 h13)
    (cut0_7_z_us r 2 3 h16)
    (cut0_2_z_7s r 2 h11)
    (cut0_6_z_us r 2 0 h19)
    (cut6_3_z_us r 0 6 h21)
    (cut6_7_z_us r 0 3 h14)
    (cut6_2_z_7s r 0 h8)
    (cut6_0_z_us r 0 2 h24)

theorem seed27674 (r : Model) : Yes (asgn r) (seeds 27674) :=
  moveClause r 27674 (sparseMask 0x9300c5028102af03bd049704c5063d066d06af07df07f3082d0a1d0a5f0b0330cf30d33163316732353251325335533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 7 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h9)
    (cut3_2_5_7s r h5)
    (cut3_1_5_us r 2 h12)
    (cut3_5_z_us r 5 1 h18)
    (cut7_3_z_us r 3 5 h20)
    (cut7_2_z_us r 3 7 h22)
    (cut7_1_z_us r 3 2 h23)
    (cut7_5_z_us r 3 1 h17)
    (cut2_3_7_5s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut2_1_7_us r 2 h7)
    (cut2_5_7_us r 1 h11)
    (cut1_3_z_5s r 2 h13)
    (cut1_7_z_us r 2 3 h16)
    (cut1_2_z_7s r 2 h8)
    (cut1_5_z_us r 2 1 h19)
    (cut5_3_z_us r 1 5 h21)
    (cut5_7_z_us r 1 3 h14)
    (cut5_2_z_7s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed27675 (r : Model) : Yes (asgn r) (seeds 27675) :=
  moveClause r 27675 (sparseMask 0x9300c9029902af03bd04af04c507190745078107df07f3083d0a2b0a5f0b0331113115316b316f324932513253364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 7 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h9)
    (cut3_2_6_7s r h5)
    (cut3_1_6_us r 2 h12)
    (cut3_6_z_us r 6 1 h18)
    (cut7_3_z_us r 3 6 h20)
    (cut7_2_z_us r 3 7 h22)
    (cut7_1_z_us r 3 2 h23)
    (cut7_6_z_us r 3 1 h17)
    (cut2_3_7_6s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut2_1_7_us r 2 h7)
    (cut2_6_7_us r 1 h11)
    (cut1_3_z_6s r 2 h13)
    (cut1_7_z_us r 2 3 h16)
    (cut1_2_z_7s r 2 h8)
    (cut1_6_z_us r 2 1 h19)
    (cut6_3_z_us r 1 6 h21)
    (cut6_7_z_us r 1 3 h14)
    (cut6_2_z_7s r 1 h10)
    (cut6_1_z_us r 1 2 h24)

theorem seed27676 (r : Model) : Yes (asgn r) (seeds 27676) :=
  moveClause r 27676 (sparseMask 0x9300d902af03bd07df07f3099109a909cd0a4d0a5f0b03318b31fb31ff3251325332a732a9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h8)
    (cut3_2_10_7s r h5)
    (cut3_1_10_us r 2 h11)
    (cut3_10_z_us r 10 1 h15)
    (cut7_3_z_10s r 3 h7)
    (cut7_2_z_us r 3 7 h19)
    (cut7_1_z_us r 3 2 h20)
    (cut7_10_z_us r 3 1 h14)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h17)
    (cut2_1_7_us r 2 h9)
    (cut2_10_7_us r 1 h13)
    (cut1_3_z_10s r 2 h12)
    (cut1_7_z_us r 2 3 h18)
    (cut1_2_z_7s r 2 h10)
    (cut1_10_z_us r 2 1 h16)
    (cut10_3_z_up r 1 10)
    (cut10_7_z_up r 1 3)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed27677 (r : Model) : Yes (asgn r) (seeds 27677) :=
  moveClause r 27677 (sparseMask 0x9300c903bd04af04c505b105c70745075b078107f3081b083d0a7d0b030b59315b315f316b316f324132433249364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 7 2 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h7)
    (cut3_2_6_7s r h5)
    (cut3_4_6_us r 2 h9)
    (cut3_6_z_us r 6 4 h19)
    (cut7_3_z_us r 3 6 h22)
    (cut7_2_z_us r 3 7 h24)
    (cut7_4_z_us r 3 2 h20)
    (cut7_6_z_us r 3 4 h17)
    (cut2_3_7_6s r h6)
    (cut2_7_z_us r 7 3 h16)
    (cut2_4_7_us r 2 h13)
    (cut2_6_7_us r 4 h11)
    (cut4_3_z_6s r 2 h8)
    (cut4_7_z_us r 2 3 h15)
    (cut4_2_z_7s r 2 h12)
    (cut4_6_z_us r 2 4 h18)
    (cut6_3_z_us r 4 6 h23)
    (cut6_7_z_us r 4 3 h14)
    (cut6_2_z_7s r 4 h10)
    (cut6_4_z_us r 4 2 h21)

theorem seed27678 (r : Model) : Yes (asgn r) (seeds 27678) :=
  moveClause r 27678 (sparseMask 0x9300c903bd04af04c5069b06af06e7076f078107f3082d083d0a8b0b0331633167316f3233324532473249355b364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq7129 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 7 2 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h8)
    (cut3_2_6_7s r h5)
    (cut3_5_6_us r 2 h10)
    (cut3_6_z_5s r 6 h11)
    (cut7_3_z_us r 3 6 h22)
    (cut7_2_z_us r 3 7 h24)
    (cut7_5_z_us r 3 2 h20)
    (cut7_6_z_us r 3 5 h18)
    (cut2_3_7_6s r h6)
    (cut2_7_z_us r 7 3 h17)
    (cut2_5_7_us r 2 h14)
    (cut2_6_7_5s r h7)
    (cut5_3_z_6s r 2 h9)
    (cut5_7_z_us r 2 3 h16)
    (cut5_2_z_7s r 2 h13)
    (cut5_6_z_us r 2 5 h19)
    (cut6_3_z_us r 5 6 h23)
    (cut6_7_z_us r 5 3 h15)
    (cut6_2_z_7s r 5 h12)
    (cut6_5_z_us r 5 2 h21)

theorem seed27679 (r : Model) : Yes (asgn r) (seeds 27679) :=
  moveClause r 27679 (sparseMask 0x9300c903bd03d104c504d906f3079107f3084b08e308ef0aa90b0331773249324b3273327533eb33ed364f365137633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7252 r) rfl
  let h8 := neg h (eq7251 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 7 2 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_2_6_7s r h7)
    (cut3_8_6_us r 2 h13)
    (cut3_6_z_8s r 6 h12)
    (cut7_3_z_us r 3 6 h22)
    (cut7_2_z_us r 3 7 h24)
    (cut7_8_z_us r 3 2 h16)
    (cut7_6_z_8s r 3 h9)
    (cut2_3_7_6s r h8)
    (cut2_7_z_us r 7 3 h19)
    (cut2_8_7_us r 2 h15)
    (cut2_6_7_8s r h6)
    (cut8_3_z_us r 2 6 h21)
    (cut8_7_z_us r 2 3 h18)
    (cut8_2_z_us r 2 7 h23)
    (cut8_6_z_us r 2 8 h20)
    (cut6_3_8_us r 6 h11)
    (cut6_7_8_us r 3 h10)
    (cut6_2_8_7s r h5)
    (cut6_8_z_us r 8 2 h17)

end ElevenFiveSAT
