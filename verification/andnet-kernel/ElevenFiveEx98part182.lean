import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29120 (r : Model) : Yes (asgn r) (seeds 29120) :=
  moveClause r 29120 (sparseMask 0x41016d018301ab02c307030791084b086908e308ef0a4f0bc73087308d31353169316d3171317931af31b333eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAdj r.q 7 1 0 6 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h8)
    (cut7_0_8_us r 1 h10)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut1_7_z_8s r 7 h9)
    (cut1_0_7_us r 1 h15)
    (cut1_6_7_us r 0 h13)
    (cut1_8_7_6s r h5)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut0_6_z_us r 1 0 h21)
    (cut0_8_z_6s r 1 h14)
    (cut6_7_z_8s r 0 h7)
    (cut6_1_z_7s r 0 h12)
    (cut6_0_z_us r 0 1 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h22)
    (cut8_0_z_us r 6 1 h23)
    (cut8_6_z_us r 6 0 h20)

theorem seed29121 (r : Model) : Yes (asgn r) (seeds 29121) :=
  moveClause r 29121 (sparseMask 0x41018302c3035303d1045b04d9084b08a108b308ef09e30a6d0b0b31513155317531af31b131b331b53251325332773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 2 3 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h10)
    (cut7_2_8_us r 1 h9)
    (cut7_3_8_us r 2 h5)
    (cut7_8_z_us r 8 3 h16)
    (cut1_7_z_8s r 7 h12)
    (cut1_2_7_us r 1 h8)
    (cut1_3_7_us r 2 h15)
    (cut1_8_7_us r 3 h13)
    (cut2_7_z_8s r 1 h11)
    (cut2_1_z_7s r 1 h7)
    (cut2_3_z_us r 1 2 h21)
    (cut2_8_z_us r 1 3 h18)
    (cut3_7_z_8s r 2 h6)
    (cut3_1_z_7s r 2 h14)
    (cut3_2_z_us r 2 1 h23)
    (cut3_8_z_us r 2 3 h17)
    (cut8_7_z_us r 3 8 h19)
    (cut8_1_z_us r 3 7 h24)
    (cut8_2_z_us r 3 1 h22)
    (cut8_3_z_us r 3 2 h20)

theorem seed29122 (r : Model) : Yes (asgn r) (seeds 29122) :=
  moveClause r 29122 (sparseMask 0x41018302c3037503d1056305db084b08a108c508ef09e30a7d0b6b3159315d317531af31b131b331b53251325332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 2 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h10)
    (cut7_2_8_us r 1 h9)
    (cut7_4_8_us r 2 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut1_7_z_8s r 7 h12)
    (cut1_2_7_us r 1 h8)
    (cut1_4_7_us r 2 h15)
    (cut1_8_7_us r 4 h13)
    (cut2_7_z_8s r 1 h11)
    (cut2_1_z_7s r 1 h7)
    (cut2_4_z_us r 1 2 h21)
    (cut2_8_z_us r 1 4 h18)
    (cut4_7_z_8s r 2 h6)
    (cut4_1_z_7s r 2 h14)
    (cut4_2_z_us r 2 1 h23)
    (cut4_8_z_us r 2 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_1_z_us r 4 7 h24)
    (cut8_2_z_us r 4 1 h22)
    (cut8_4_z_us r 4 2 h20)

theorem seed29123 (r : Model) : Yes (asgn r) (seeds 29123) :=
  moveClause r 29123 (sparseMask 0x41018b03750563099d09b509cd09e30a7d0b753159315d3189321b321d321f32213251325332fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAdj r.q 7 1 2 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_10_us r 7 h10)
    (cut7_2_10_us r 1 h9)
    (cut7_4_10_us r 2 h5)
    (cut7_10_z_us r 10 4 h16)
    (cut1_7_z_10s r 7 h12)
    (cut1_2_7_us r 1 h8)
    (cut1_4_7_us r 2 h15)
    (cut1_10_7_us r 4 h13)
    (cut2_7_z_10s r 1 h11)
    (cut2_1_z_7s r 1 h7)
    (cut2_4_z_us r 1 2 h19)
    (cut2_10_z_us r 1 4 h18)
    (cut4_7_z_10s r 2 h6)
    (cut4_1_z_7s r 2 h14)
    (cut4_2_z_us r 2 1 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut10_7_z_up r 4 10)
    (cut10_1_z_up r 4 7)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)

theorem seed29124 (r : Model) : Yes (asgn r) (seeds 29124) :=
  moveClause r 29124 (sparseMask 0x41018302c3038f03d1065506c1084b086508d508ef09e30a8b30f93161316531af31b131b331b5325132533369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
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
  fiveTestAdj r.q 7 1 2 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h11)
    (cut7_2_8_us r 1 h10)
    (cut7_5_8_us r 2 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut1_7_z_8s r 7 h13)
    (cut1_2_7_us r 1 h9)
    (cut1_5_7_us r 2 h15)
    (cut1_8_7_5s r h5)
    (cut2_7_z_8s r 1 h12)
    (cut2_1_z_7s r 1 h8)
    (cut2_5_z_us r 1 2 h21)
    (cut2_8_z_5s r 1 h16)
    (cut5_7_z_8s r 2 h7)
    (cut5_1_z_7s r 2 h14)
    (cut5_2_z_us r 2 1 h23)
    (cut5_8_z_us r 2 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_1_z_us r 5 7 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_5_z_us r 5 2 h20)

theorem seed29125 (r : Model) : Yes (asgn r) (seeds 29125) :=
  moveClause r 29125 (sparseMask 0x41018302c303a703d1072f0791084b086908e308ef09e30a9731393169316d31af31b131b331b53251325333eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq921 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 2 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h11)
    (cut7_2_8_us r 1 h10)
    (cut7_6_8_us r 2 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut1_7_z_8s r 7 h13)
    (cut1_2_7_us r 1 h9)
    (cut1_6_7_us r 2 h15)
    (cut1_8_7_6s r h5)
    (cut2_7_z_8s r 1 h12)
    (cut2_1_z_7s r 1 h8)
    (cut2_6_z_us r 1 2 h21)
    (cut2_8_z_6s r 1 h16)
    (cut6_7_z_8s r 2 h7)
    (cut6_1_z_7s r 2 h14)
    (cut6_2_z_us r 2 1 h23)
    (cut6_8_z_us r 2 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h24)
    (cut8_2_z_us r 6 1 h22)
    (cut8_6_z_us r 6 2 h20)

theorem seed29126 (r : Model) : Yes (asgn r) (seeds 29126) :=
  moveClause r 29126 (sparseMask 0x41018302c3049704d9066d06c1084b086508d508ef09f90aed315131553161316531af31b33237327732793369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7084 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6614 r) rfl
  let h16 := neg h (eq6612 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 3 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h11)
    (cut7_3_8_us r 1 h8)
    (cut7_5_8_us r 3 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut1_7_z_8s r 7 h12)
    (cut1_3_7_us r 1 h16)
    (cut1_5_7_us r 3 h14)
    (cut1_8_7_5s r h5)
    (cut3_7_z_8s r 1 h9)
    (cut3_1_z_7s r 1 h15)
    (cut3_5_z_us r 1 3 h21)
    (cut3_8_z_5s r 1 h10)
    (cut5_7_z_8s r 3 h7)
    (cut5_1_z_7s r 3 h13)
    (cut5_3_z_us r 3 1 h23)
    (cut5_8_z_us r 3 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_1_z_us r 5 7 h24)
    (cut8_3_z_us r 5 1 h22)
    (cut8_5_z_us r 5 3 h20)

theorem seed29127 (r : Model) : Yes (asgn r) (seeds 29127) :=
  moveClause r 29127 (sparseMask 0x41018302c304af04d907450791084b086908e308ef09f90af9315131553169316d31af31b3324b3277327933eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6614 r) rfl
  let h16 := neg h (eq6612 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 3 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h11)
    (cut7_3_8_us r 1 h8)
    (cut7_6_8_us r 3 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut1_7_z_8s r 7 h12)
    (cut1_3_7_us r 1 h16)
    (cut1_6_7_us r 3 h14)
    (cut1_8_7_6s r h5)
    (cut3_7_z_8s r 1 h9)
    (cut3_1_z_7s r 1 h15)
    (cut3_6_z_us r 1 3 h21)
    (cut3_8_z_6s r 1 h10)
    (cut6_7_z_8s r 3 h7)
    (cut6_1_z_7s r 3 h13)
    (cut6_3_z_us r 3 1 h23)
    (cut6_8_z_us r 3 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h24)
    (cut8_3_z_us r 6 1 h22)
    (cut8_6_z_us r 6 3 h20)

theorem seed29128 (r : Model) : Yes (asgn r) (seeds 29128) :=
  moveClause r 29128 (sparseMask 0x41018302c305b105db075b0791084b086908e308ef0a0d0b593159315d3169316d31af31b332bf32db32dd33eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6618 r) rfl
  let h16 := neg h (eq6616 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 4 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h11)
    (cut7_4_8_us r 1 h8)
    (cut7_6_8_us r 4 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut1_7_z_8s r 7 h12)
    (cut1_4_7_us r 1 h16)
    (cut1_6_7_us r 4 h14)
    (cut1_8_7_6s r h5)
    (cut4_7_z_8s r 1 h9)
    (cut4_1_z_7s r 1 h15)
    (cut4_6_z_us r 1 4 h21)
    (cut4_8_z_6s r 1 h10)
    (cut6_7_z_8s r 4 h7)
    (cut6_1_z_7s r 4 h13)
    (cut6_4_z_us r 4 1 h23)
    (cut6_8_z_us r 4 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h24)
    (cut8_4_z_us r 6 1 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed29129 (r : Model) : Yes (asgn r) (seeds 29129) :=
  moveClause r 29129 (sparseMask 0x41018b04010497066d09bf09cd0a1d0b15316131653189321b321f323b32a93391339334f734f935c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq7080 r) rfl
  let h7 := neg h (eq7079 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAdj r.q 7 1 5 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_10_us r 7 h12)
    (cut7_5_10_us r 1 h8)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h17)
    (cut1_7_z_10s r 7 h13)
    (cut1_5_7_us r 1 h16)
    (cut1_3_7_5s r h7)
    (cut1_10_7_us r 3 h14)
    (cut5_7_z_10s r 1 h9)
    (cut5_1_z_7s r 1 h15)
    (cut5_3_z_us r 1 5 h20)
    (cut5_10_z_us r 1 3 h18)
    (cut3_7_5_10s r h5)
    (cut3_1_5_7s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut3_10_5_us r 3 h11)
    (cut10_7_z_up r 3 10)
    (cut10_1_z_up r 3 7)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)

theorem seed29130 (r : Model) : Yes (asgn r) (seeds 29130) :=
  moveClause r 29130 (sparseMask 0x41018302c3069b06c106e7076f0791084b086908e308ef0a1d31613165316d31af31b333453369336b33eb33ed34ff3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq7083 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 5 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h12)
    (cut7_5_8_us r 1 h9)
    (cut7_6_8_us r 5 h7)
    (cut7_8_z_us r 8 6 h17)
    (cut1_7_z_8s r 7 h13)
    (cut1_5_7_us r 1 h16)
    (cut1_6_7_5s r h6)
    (cut1_8_7_6s r h5)
    (cut5_7_z_8s r 1 h10)
    (cut5_1_z_7s r 1 h15)
    (cut5_6_z_us r 1 5 h21)
    (cut5_8_z_6s r 1 h11)
    (cut6_7_z_8s r 5 h8)
    (cut6_1_z_7s r 5 h14)
    (cut6_5_z_us r 5 1 h23)
    (cut6_8_z_us r 5 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h24)
    (cut8_5_z_us r 6 1 h22)
    (cut8_6_z_us r 6 5 h20)

theorem seed29131 (r : Model) : Yes (asgn r) (seeds 29131) :=
  moveClause r 29131 (sparseMask 0x41018302c30609069b06c1076f0791084b086508e308ef0a2b3169316d31af31b33345336b33eb33ed35013603360536fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq7084 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 7 1 6 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h13)
    (cut7_6_8_us r 1 h9)
    (cut7_5_8_us r 6 h11)
    (cut7_8_z_us r 8 5 h17)
    (cut1_7_z_8s r 7 h14)
    (cut1_6_7_us r 1 h16)
    (cut1_5_7_6s r h7)
    (cut1_8_7_5s r h8)
    (cut6_7_z_8s r 1 h10)
    (cut6_1_z_7s r 1 h15)
    (cut6_5_z_us r 1 6 h23)
    (cut6_8_z_us r 1 5 h18)
    (cut5_7_6_8s r h5)
    (cut5_1_6_7s r h6)
    (cut5_6_z_us r 6 1 h21)
    (cut5_8_6_us r 5 h12)
    (cut8_7_z_us r 5 8 h19)
    (cut8_1_z_us r 5 7 h24)
    (cut8_6_z_us r 5 1 h20)
    (cut8_5_z_us r 5 6 h22)

theorem seed29132 (r : Model) : Yes (asgn r) (seeds 29132) :=
  moveClause r 29132 (sparseMask 0x41018302c302d4041904c404d804ea084b085608ef08f6093d0968096e0a490b0b3175317f31af31b33293372b372d3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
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
  fiveTestAdj r.q 7 1 9 3 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_3_8_9p r h18)
    (cut7_8_z_us r 8 3 h14)
    (cut1_7_z_8s r 7 h10)
    (cut1_9_7_us r 1 h11)
    (cut1_3_7_9s r h7)
    (cut1_8_7_us r 3 h12)
    (cut9_7_z_up r 1 8 h21)
    (cut9_1_z_up r 1 7 h17)
    (cut9_3_z_up r 1 9 h20)
    (cut9_8_z_up r 1 3 h22)
    (cut3_7_9_8s r h5)
    (cut3_1_9_7s r h6)
    (cut3_9_z_us r 9 1 h13)
    (cut3_8_9_us r 3 h8)
    (cut8_7_z_us r 3 8 h15)
    (cut8_1_z_us r 3 7 h16)
    (cut8_9_z_up r 3 1 h24)
    (cut8_3_z_9p r 3 h19)

theorem seed29133 (r : Model) : Yes (asgn r) (seeds 29133) :=
  moveClause r 29133 (sparseMask 0x41018302c302d4052105c605da05ec084b085608ef08f6094b0968096e0a490b6b3175317f31af31b332ef372f3731387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAdj r.q 7 1 9 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_4_8_9p r h18)
    (cut7_8_z_us r 8 4 h14)
    (cut1_7_z_8s r 7 h10)
    (cut1_9_7_us r 1 h11)
    (cut1_4_7_9s r h7)
    (cut1_8_7_us r 4 h12)
    (cut9_7_z_up r 1 8 h21)
    (cut9_1_z_up r 1 7 h17)
    (cut9_4_z_up r 1 9 h20)
    (cut9_8_z_up r 1 4 h22)
    (cut4_7_9_8s r h5)
    (cut4_1_9_7s r h6)
    (cut4_9_z_us r 9 1 h13)
    (cut4_8_9_us r 4 h8)
    (cut8_7_z_us r 4 8 h15)
    (cut8_1_z_us r 4 7 h16)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h19)

theorem seed29134 (r : Model) : Yes (asgn r) (seeds 29134) :=
  moveClause r 29134 (sparseMask 0x41018302c3041f04c204d6084b08ef09a909cc09d00a4d0b0b3175318931af31b332ab374337453873) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 1 10 3 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h9)
    (cut7_10_8_up r 1 h19)
    (cut7_3_8_10p r h17)
    (cut7_8_z_us r 8 3 h14)
    (cut1_7_z_8s r 7 h10)
    (cut1_10_7_us r 1 h11)
    (cut1_3_7_10s r h7)
    (cut1_8_7_us r 3 h12)
    (cut10_7_z_up r 1 8)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut10_8_z_up r 1 3)
    (cut3_7_10_8s r h5)
    (cut3_1_10_7s r h6)
    (cut3_10_z_us r 10 1 h13)
    (cut3_8_10_us r 3 h8)
    (cut8_7_z_us r 3 8 h15)
    (cut8_1_z_us r 3 7 h16)
    (cut8_10_z_up r 3 1 h20)
    (cut8_3_z_10p r 3 h18)

theorem seed29135 (r : Model) : Yes (asgn r) (seeds 29135) :=
  moveClause r 29135 (sparseMask 0x9300dd018301ab03d1042304d9084b087d08b308ef09d10ac10b0b3089308f3153315731713177317931b131b532773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 7 2 0 3 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h7)
    (cut7_0_8_us r 2 h9)
    (cut7_3_8_us r 0 h5)
    (cut7_8_z_us r 8 3 h16)
    (cut2_7_z_8s r 7 h8)
    (cut2_0_7_us r 2 h14)
    (cut2_3_7_us r 0 h13)
    (cut2_8_7_us r 3 h10)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut0_3_z_us r 2 0 h21)
    (cut0_8_z_us r 2 3 h18)
    (cut3_7_z_8s r 0 h6)
    (cut3_2_z_7s r 0 h12)
    (cut3_0_z_us r 0 2 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut8_7_z_us r 3 8 h19)
    (cut8_2_z_us r 3 7 h22)
    (cut8_0_z_us r 3 2 h23)
    (cut8_3_z_us r 3 0 h20)

theorem seed29136 (r : Model) : Yes (asgn r) (seeds 29136) :=
  moveClause r 29136 (sparseMask 0x930117018301ab03d1052b05db084b087d08c508ef09d10b230b6b3089308f315b315f31713177317931b131b532db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 7 2 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h7)
    (cut7_0_8_us r 2 h9)
    (cut7_4_8_us r 0 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut2_7_z_8s r 7 h8)
    (cut2_0_7_us r 2 h14)
    (cut2_4_7_us r 0 h13)
    (cut2_8_7_us r 4 h10)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut0_4_z_us r 2 0 h21)
    (cut0_8_z_us r 2 4 h18)
    (cut4_7_z_8s r 0 h6)
    (cut4_2_z_7s r 0 h12)
    (cut4_0_z_us r 0 2 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_2_z_us r 4 7 h22)
    (cut8_0_z_us r 4 2 h23)
    (cut8_4_z_us r 4 0 h20)

theorem seed29137 (r : Model) : Yes (asgn r) (seeds 29137) :=
  moveClause r 29137 (sparseMask 0x930145018301ab03d1062506c1084b086508d508ef09d10b813089308f30f5316331673171317931b131b53369336b355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 7 2 0 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h8)
    (cut7_0_8_us r 2 h10)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut2_7_z_8s r 7 h9)
    (cut2_0_7_us r 2 h15)
    (cut2_5_7_us r 0 h13)
    (cut2_8_7_5s r h5)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut0_5_z_us r 2 0 h21)
    (cut0_8_z_5s r 2 h14)
    (cut5_7_z_8s r 0 h7)
    (cut5_2_z_7s r 0 h12)
    (cut5_0_z_us r 0 2 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_2_z_us r 5 7 h22)
    (cut8_0_z_us r 5 2 h23)
    (cut8_5_z_us r 5 0 h20)

theorem seed29138 (r : Model) : Yes (asgn r) (seeds 29138) :=
  moveClause r 29138 (sparseMask 0x93016d018301ab03d107030791084b086908e308ef09d10bc73089308f3135316b316f3171317931b131b533eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAdj r.q 7 2 0 6 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h8)
    (cut7_0_8_us r 2 h10)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut2_7_z_8s r 7 h9)
    (cut2_0_7_us r 2 h15)
    (cut2_6_7_us r 0 h13)
    (cut2_8_7_6s r h5)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut0_6_z_us r 2 0 h21)
    (cut0_8_z_6s r 2 h14)
    (cut6_7_z_8s r 0 h7)
    (cut6_2_z_7s r 0 h12)
    (cut6_0_z_us r 0 2 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h22)
    (cut8_0_z_us r 6 2 h23)
    (cut8_6_z_us r 6 0 h20)

theorem seed29139 (r : Model) : Yes (asgn r) (seeds 29139) :=
  moveClause r 29139 (sparseMask 0x93018b01ab03d10848087d08ec097d09cc09d009d10c4d3089308f31773185318d31c1321d32213769) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 0 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h6)
    (cut7_0_10_us r 2 h9)
    (cut7_8_10_up r 0 h18)
    (cut7_10_z_8p r 10 h19)
    (cut2_7_z_10s r 7 h7)
    (cut2_0_7_us r 2 h12)
    (cut2_8_7_us r 0 h11)
    (cut2_10_7_8s r h5)
    (cut0_7_z_10s r 2 h10)
    (cut0_2_z_7s r 2 h13)
    (cut0_8_z_us r 2 0 h14)
    (cut0_10_z_8s r 2 h8)
    (cut8_7_z_10p r 0 h17)
    (cut8_2_z_us r 0 7 h15)
    (cut8_0_z_us r 0 2 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_2_z_up r 8 7)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)

theorem seed29140 (r : Model) : Yes (asgn r) (seeds 29140) :=
  moveClause r 29140 (sparseMask 0x93018301aa01c003d003e2084a0856087308ee08f609130968096e09d10c8d3089308f31713179318131b131b531b7377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTestAdj r.q 7 2 0 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h7)
    (cut7_0_8_us r 2 h10)
    (cut7_9_8_up r 0 h23)
    (cut7_8_z_9p r 8 h21)
    (cut2_7_z_8s r 7 h8)
    (cut2_0_7_us r 2 h12)
    (cut2_9_7_us r 0 h9)
    (cut2_8_7_9s r h5)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut0_9_z_us r 2 0 h14)
    (cut0_8_z_9s r 2 h6)
    (cut9_7_z_up r 0 8 h20)
    (cut9_2_z_up r 0 7 h18)
    (cut9_0_z_up r 0 2 h16)
    (cut9_8_z_up r 0 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h17)
    (cut8_0_9_up r 2 h15)
    (cut8_9_z_up r 9 0 h24)

theorem seed29141 (r : Model) : Yes (asgn r) (seeds 29141) :=
  moveClause r 29141 (sparseMask 0x93018301a603ce0848087908ec098509cc09d009d10ccb3089308f31713179318b31b131b531bf378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6667 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 0 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h7)
    (cut7_0_8_us r 2 h10)
    (cut7_10_8_up r 0 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h8)
    (cut2_0_7_us r 2 h12)
    (cut2_10_7_us r 0 h9)
    (cut2_8_7_10s r h5)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut0_10_z_us r 2 0 h14)
    (cut0_8_z_10s r 2 h6)
    (cut10_7_z_up r 0 8)
    (cut10_2_z_up r 0 7)
    (cut10_0_z_up r 0 2)
    (cut10_8_z_up r 0 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h16)
    (cut8_0_10_up r 2 h15)
    (cut8_10_z_up r 10 0 h20)

theorem seed29142 (r : Model) : Yes (asgn r) (seeds 29142) :=
  moveClause r 29142 (sparseMask 0x930183026702c303d1054705db084b088f08c508ef0a0d0a5f0b6b315b315f317731af31b131b331b53251325332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTestAdj r.q 7 2 1 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_1_8_us r 2 h10)
    (cut7_4_8_us r 1 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut2_7_z_8s r 7 h11)
    (cut2_1_7_us r 2 h7)
    (cut2_4_7_us r 1 h15)
    (cut2_8_7_us r 4 h13)
    (cut1_7_z_8s r 2 h12)
    (cut1_2_z_7s r 2 h8)
    (cut1_4_z_us r 2 1 h21)
    (cut1_8_z_us r 2 4 h18)
    (cut4_7_z_8s r 1 h6)
    (cut4_2_z_7s r 1 h14)
    (cut4_1_z_us r 1 2 h24)
    (cut4_8_z_us r 1 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_2_z_us r 4 7 h22)
    (cut8_1_z_us r 4 2 h23)
    (cut8_4_z_us r 4 1 h20)

theorem seed29143 (r : Model) : Yes (asgn r) (seeds 29143) :=
  moveClause r 29143 (sparseMask 0x930183028102c303d1063d06c1084b086508d508ef0a1d0a5f30f73163316731af31b131b331b5325132533369336b355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAdj r.q 7 2 1 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h10)
    (cut7_1_8_us r 2 h11)
    (cut7_5_8_us r 1 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut2_7_z_8s r 7 h12)
    (cut2_1_7_us r 2 h8)
    (cut2_5_7_us r 1 h15)
    (cut2_8_7_5s r h5)
    (cut1_7_z_8s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut1_5_z_us r 2 1 h21)
    (cut1_8_z_5s r 2 h16)
    (cut5_7_z_8s r 1 h7)
    (cut5_2_z_7s r 1 h14)
    (cut5_1_z_us r 1 2 h24)
    (cut5_8_z_us r 1 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_2_z_us r 5 7 h22)
    (cut8_1_z_us r 5 2 h23)
    (cut8_5_z_us r 5 1 h20)

theorem seed29144 (r : Model) : Yes (asgn r) (seeds 29144) :=
  moveClause r 29144 (sparseMask 0x930183029902c303d107190791084b086908e308ef0a2b0a5f3137316b316f31af31b131b331b53251325333eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq910 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAdj r.q 7 2 1 6 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h10)
    (cut7_1_8_us r 2 h11)
    (cut7_6_8_us r 1 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut2_7_z_8s r 7 h12)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h15)
    (cut2_8_7_6s r h5)
    (cut1_7_z_8s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut1_6_z_us r 2 1 h21)
    (cut1_8_z_6s r 2 h16)
    (cut6_7_z_8s r 1 h7)
    (cut6_2_z_7s r 1 h14)
    (cut6_1_z_us r 1 2 h24)
    (cut6_8_z_us r 1 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h22)
    (cut8_1_z_us r 6 2 h23)
    (cut8_6_z_us r 6 1 h20)

theorem seed29145 (r : Model) : Yes (asgn r) (seeds 29145) :=
  moveClause r 29145 (sparseMask 0x93018302c003ce0848087908ec099109cc09d00a4d0a5f318b31af31b131b331b5322332513253378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 1 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_1_8_us r 2 h10)
    (cut7_10_8_up r 1 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h11)
    (cut2_1_7_us r 2 h6)
    (cut2_10_7_us r 1 h13)
    (cut2_8_7_10s r h5)
    (cut1_7_z_8s r 2 h12)
    (cut1_2_z_7s r 2 h7)
    (cut1_10_z_us r 2 1 h14)
    (cut1_8_z_10s r 2 h8)
    (cut10_7_z_up r 1 8)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h16)
    (cut8_1_10_up r 2 h15)
    (cut8_10_z_up r 10 1 h20)

theorem seed29146 (r : Model) : Yes (asgn r) (seeds 29146) :=
  moveClause r 29146 (sparseMask 0x930187090f0966099109ca0a4d0a5f318b31e731e931eb31ed3227325132533791) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 1 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_9_us r 7 h9)
    (cut7_1_9_us r 2 h10)
    (cut7_10_9_up r 1 h16)
    (cut7_9_z_10p r 9 h15)
    (cut2_7_z_9s r 7 h11)
    (cut2_1_7_us r 2 h6)
    (cut2_10_7_us r 1 h13)
    (cut2_9_7_10s r h5)
    (cut1_7_z_9s r 2 h12)
    (cut1_2_z_7s r 2 h7)
    (cut1_10_z_us r 2 1 h14)
    (cut1_9_z_10s r 2 h8)
    (cut10_7_z_up r 1 9)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)

theorem seed29147 (r : Model) : Yes (asgn r) (seeds 29147) :=
  moveClause r 29147 (sparseMask 0x9300dd018701c003e2042304ea08560913093d096909e90a6d0c8d3089308f31533157317b3181318331e931ed328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 7 2 3 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_9_us r 7 h7)
    (cut7_3_9_us r 2 h5)
    (cut7_0_9_us r 3 h9)
    (cut7_9_z_us r 9 0 h16)
    (cut2_7_z_9s r 7 h8)
    (cut2_3_7_us r 2 h13)
    (cut2_0_7_us r 3 h14)
    (cut2_9_7_us r 0 h10)
    (cut3_7_z_9s r 2 h6)
    (cut3_2_z_7s r 2 h12)
    (cut3_0_z_us r 2 3 h20)
    (cut3_9_z_us r 2 0 h17)
    (cut0_7_z_9s r 3 h11)
    (cut0_2_z_7s r 3 h15)
    (cut0_3_z_us r 3 2 h19)
    (cut0_9_z_us r 3 0 h18)
    (cut9_7_z_up r 0 9 h24)
    (cut9_2_z_up r 0 7 h22)
    (cut9_3_z_up r 0 2 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed29148 (r : Model) : Yes (asgn r) (seeds 29148) :=
  moveClause r 29148 (sparseMask 0x930183024502c303d1043f04d9084b088f08b308ef0a410a6d0ac331533157317731af31b131b331b53251325332773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTestAdj r.q 7 2 3 1 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_3_8_us r 2 h5)
    (cut7_1_8_us r 3 h10)
    (cut7_8_z_us r 8 1 h16)
    (cut2_7_z_8s r 7 h11)
    (cut2_3_7_us r 2 h15)
    (cut2_1_7_us r 3 h7)
    (cut2_8_7_us r 1 h13)
    (cut3_7_z_8s r 2 h6)
    (cut3_2_z_7s r 2 h14)
    (cut3_1_z_us r 2 3 h24)
    (cut3_8_z_us r 2 1 h17)
    (cut1_7_z_8s r 3 h12)
    (cut1_2_z_7s r 3 h8)
    (cut1_3_z_us r 3 2 h21)
    (cut1_8_z_us r 3 1 h18)
    (cut8_7_z_us r 1 8 h19)
    (cut8_2_z_us r 1 7 h22)
    (cut8_3_z_us r 1 2 h20)
    (cut8_1_z_us r 1 3 h23)

theorem seed29149 (r : Model) : Yes (asgn r) (seeds 29149) :=
  moveClause r 29149 (sparseMask 0x93018303d1047d04d9057f05db084b08b308c508ef0a6d0adf0b6b31533157315b315f317731b131b53277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 3 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_3_8_us r 2 h7)
    (cut7_4_8_us r 3 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut2_7_z_8s r 7 h10)
    (cut2_3_7_us r 2 h15)
    (cut2_4_7_us r 3 h13)
    (cut2_8_7_us r 4 h11)
    (cut3_7_z_8s r 2 h8)
    (cut3_2_z_7s r 2 h14)
    (cut3_4_z_us r 2 3 h21)
    (cut3_8_z_us r 2 4 h18)
    (cut4_7_z_8s r 3 h6)
    (cut4_2_z_7s r 3 h12)
    (cut4_3_z_us r 3 2 h23)
    (cut4_8_z_us r 3 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_2_z_us r 4 7 h24)
    (cut8_3_z_us r 4 2 h22)
    (cut8_4_z_us r 4 3 h20)

theorem seed29150 (r : Model) : Yes (asgn r) (seeds 29150) :=
  moveClause r 29150 (sparseMask 0x93018303d1049704d9066d06c1084b086508d508ef0a6d0aed315331573163316731b131b53237327732793369336b355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6615 r) rfl
  let h16 := neg h (eq6613 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 3 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h11)
    (cut7_3_8_us r 2 h8)
    (cut7_5_8_us r 3 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut2_7_z_8s r 7 h12)
    (cut2_3_7_us r 2 h16)
    (cut2_5_7_us r 3 h14)
    (cut2_8_7_5s r h5)
    (cut3_7_z_8s r 2 h9)
    (cut3_2_z_7s r 2 h15)
    (cut3_5_z_us r 2 3 h21)
    (cut3_8_z_5s r 2 h10)
    (cut5_7_z_8s r 3 h7)
    (cut5_2_z_7s r 3 h13)
    (cut5_3_z_us r 3 2 h23)
    (cut5_8_z_us r 3 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_2_z_us r 5 7 h24)
    (cut8_3_z_us r 5 2 h22)
    (cut8_5_z_us r 5 3 h20)

theorem seed29151 (r : Model) : Yes (asgn r) (seeds 29151) :=
  moveClause r 29151 (sparseMask 0x93018b0497066d097109bf09cd0a6d0aed3153315731633167321d3221323b32a732a9339133933561) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6615 r) rfl
  let h16 := neg h (eq6613 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAdj r.q 7 2 3 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h11)
    (cut7_3_10_us r 2 h8)
    (cut7_5_10_us r 3 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut2_7_z_10s r 7 h12)
    (cut2_3_7_us r 2 h16)
    (cut2_5_7_us r 3 h14)
    (cut2_10_7_5s r h5)
    (cut3_7_z_10s r 2 h9)
    (cut3_2_z_7s r 2 h15)
    (cut3_5_z_us r 2 3 h19)
    (cut3_10_z_5s r 2 h10)
    (cut5_7_z_10s r 3 h7)
    (cut5_2_z_7s r 3 h13)
    (cut5_3_z_us r 3 2 h20)
    (cut5_10_z_us r 3 5 h18)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)

theorem seed29152 (r : Model) : Yes (asgn r) (seeds 29152) :=
  moveClause r 29152 (sparseMask 0x93018303ce04d60848087908ec09a909cc09d00a6d0b1531533157318b31b131b53277327932ab378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 3 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_3_8_us r 2 h7)
    (cut7_10_8_up r 3 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h10)
    (cut2_3_7_us r 2 h13)
    (cut2_10_7_us r 3 h11)
    (cut2_8_7_10s r h5)
    (cut3_7_z_8s r 2 h8)
    (cut3_2_z_7s r 2 h12)
    (cut3_10_z_us r 2 3 h14)
    (cut3_8_z_10s r 2 h6)
    (cut10_7_z_up r 3 8)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)
    (cut10_8_z_up r 3 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_3_10_up r 2 h16)
    (cut8_10_z_up r 10 3 h20)

theorem seed29153 (r : Model) : Yes (asgn r) (seeds 29153) :=
  moveClause r 29153 (sparseMask 0x93018303d105b105db075b0791084b086908e308ef0a7d0b59315b315f316b316f31b131b532bf32db32dd33eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6619 r) rfl
  let h16 := neg h (eq6617 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 4 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h11)
    (cut7_4_8_us r 2 h8)
    (cut7_6_8_us r 4 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut2_7_z_8s r 7 h12)
    (cut2_4_7_us r 2 h16)
    (cut2_6_7_us r 4 h14)
    (cut2_8_7_6s r h5)
    (cut4_7_z_8s r 2 h9)
    (cut4_2_z_7s r 2 h15)
    (cut4_6_z_us r 2 4 h21)
    (cut4_8_z_6s r 2 h10)
    (cut6_7_z_8s r 4 h7)
    (cut6_2_z_7s r 4 h13)
    (cut6_4_z_us r 4 2 h23)
    (cut6_8_z_us r 4 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h24)
    (cut8_4_z_us r 6 2 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed29154 (r : Model) : Yes (asgn r) (seeds 29154) :=
  moveClause r 29154 (sparseMask 0x93018b05b1075b097509c709cd0a7d0b59315b315f316b316f321d322132c332fb32fd34073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6619 r) rfl
  let h16 := neg h (eq6617 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAdj r.q 7 2 4 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h11)
    (cut7_4_10_us r 2 h8)
    (cut7_6_10_us r 4 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut2_7_z_10s r 7 h12)
    (cut2_4_7_us r 2 h16)
    (cut2_6_7_us r 4 h14)
    (cut2_10_7_6s r h5)
    (cut4_7_z_10s r 2 h9)
    (cut4_2_z_7s r 2 h15)
    (cut4_6_z_us r 2 4 h19)
    (cut4_10_z_6s r 2 h10)
    (cut6_7_z_10s r 4 h7)
    (cut6_2_z_7s r 4 h13)
    (cut6_4_z_us r 4 2 h20)
    (cut6_10_z_us r 4 6 h18)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)

theorem seed29155 (r : Model) : Yes (asgn r) (seeds 29155) :=
  moveClause r 29155 (sparseMask 0x93018303d003e205da05ec084a0856087308ee08f6094b0968096e0a7d0b71315b315f318131b131b532db32dd32ef377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1191 r) rfl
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
  fiveTestAdj r.q 7 2 4 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_4_8_us r 2 h7)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)
    (cut2_7_z_8s r 7 h10)
    (cut2_4_7_us r 2 h13)
    (cut2_9_7_us r 4 h11)
    (cut2_8_7_9s r h5)
    (cut4_7_z_8s r 2 h8)
    (cut4_2_z_7s r 2 h12)
    (cut4_9_z_us r 2 4 h14)
    (cut4_8_z_9s r 2 h6)
    (cut9_7_z_up r 4 8 h20)
    (cut9_2_z_up r 4 7 h16)
    (cut9_4_z_up r 4 2 h18)
    (cut9_8_z_up r 4 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h15)
    (cut8_4_9_up r 2 h17)
    (cut8_9_z_up r 9 4 h24)

theorem seed29156 (r : Model) : Yes (asgn r) (seeds 29156) :=
  moveClause r 29156 (sparseMask 0x93018303ce05d80848087908ec09b509cc09d00a7d0b75315b315f318b31b131b532db32dd32ff378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 4 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_4_8_us r 2 h7)
    (cut7_10_8_up r 4 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h10)
    (cut2_4_7_us r 2 h13)
    (cut2_10_7_us r 4 h11)
    (cut2_8_7_10s r h5)
    (cut4_7_z_8s r 2 h8)
    (cut4_2_z_7s r 2 h12)
    (cut4_10_z_us r 2 4 h14)
    (cut4_8_z_10s r 2 h6)
    (cut10_7_z_up r 4 8)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_4_10_up r 2 h16)
    (cut8_10_z_up r 10 4 h20)

theorem seed29157 (r : Model) : Yes (asgn r) (seeds 29157) :=
  moveClause r 29157 (sparseMask 0x930187090f096609b509ca0a7d0b75315b315f318b31e931ed32eb32ed33013791) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 4 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_9_us r 7 h9)
    (cut7_4_9_us r 2 h7)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)
    (cut2_7_z_9s r 7 h10)
    (cut2_4_7_us r 2 h13)
    (cut2_10_7_us r 4 h11)
    (cut2_9_7_10s r h5)
    (cut4_7_z_9s r 2 h8)
    (cut4_2_z_7s r 2 h12)
    (cut4_10_z_us r 2 4 h14)
    (cut4_9_z_10s r 2 h6)
    (cut10_7_z_up r 4 9)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)

theorem seed29158 (r : Model) : Yes (asgn r) (seeds 29158) :=
  moveClause r 29158 (sparseMask 0x93018303d1069b06c106e7076f0791084b086908e308ef0a8b31633167316f31b131b533453369336b33eb33ed355b365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq7129 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 5 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h12)
    (cut7_5_8_us r 2 h9)
    (cut7_6_8_us r 5 h7)
    (cut7_8_z_us r 8 6 h17)
    (cut2_7_z_8s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut2_6_7_5s r h6)
    (cut2_8_7_6s r h5)
    (cut5_7_z_8s r 2 h10)
    (cut5_2_z_7s r 2 h15)
    (cut5_6_z_us r 2 5 h21)
    (cut5_8_z_6s r 2 h11)
    (cut6_7_z_8s r 5 h8)
    (cut6_2_z_7s r 5 h14)
    (cut6_5_z_us r 5 2 h23)
    (cut6_8_z_us r 5 6 h18)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h24)
    (cut8_5_z_us r 6 2 h22)
    (cut8_6_z_us r 6 5 h20)

theorem seed29159 (r : Model) : Yes (asgn r) (seeds 29159) :=
  moveClause r 29159 (sparseMask 0x93018703e2069b06d006e7076f079e08560901096109690a8b31633167316f31e931ed3349337d337f33f933fb355b365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq7129 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 7 2 5 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_9_us r 7 h12)
    (cut7_5_9_us r 2 h9)
    (cut7_6_9_us r 5 h7)
    (cut7_9_z_us r 9 6 h17)
    (cut2_7_z_9s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut2_6_7_5s r h6)
    (cut2_9_7_6s r h5)
    (cut5_7_z_9s r 2 h10)
    (cut5_2_z_7s r 2 h15)
    (cut5_6_z_us r 2 5 h19)
    (cut5_9_z_6s r 2 h11)
    (cut6_7_z_9s r 5 h8)
    (cut6_2_z_7s r 5 h14)
    (cut6_5_z_us r 5 2 h20)
    (cut6_9_z_us r 5 6 h18)
    (cut9_7_z_up r 6 9 h24)
    (cut9_2_z_up r 6 7 h21)
    (cut9_5_z_up r 6 2 h22)
    (cut9_6_z_up r 6 5 h23)

theorem seed29160 (r : Model) : Yes (asgn r) (seeds 29160) :=
  moveClause r 29160 (sparseMask 0x93018b069b06e7076f097509c709cd0a8b31633167316f321d3221334d3391339334073409355b365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq7129 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTestAdj r.q 7 2 5 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h12)
    (cut7_5_10_us r 2 h9)
    (cut7_6_10_us r 5 h7)
    (cut7_10_z_us r 10 6 h17)
    (cut2_7_z_10s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut2_6_7_5s r h6)
    (cut2_10_7_6s r h5)
    (cut5_7_z_10s r 2 h10)
    (cut5_2_z_7s r 2 h15)
    (cut5_6_z_us r 2 5 h19)
    (cut5_10_z_6s r 2 h11)
    (cut6_7_z_10s r 5 h8)
    (cut6_2_z_7s r 5 h14)
    (cut6_5_z_us r 5 2 h20)
    (cut6_10_z_us r 5 6 h18)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)

theorem seed29161 (r : Model) : Yes (asgn r) (seeds 29161) :=
  moveClause r 29161 (sparseMask 0x93018b03d106c10848086508d508ec097d09cc09d00a8b31633167321d3221337333913393355d3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq7130 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 5 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h10)
    (cut7_5_10_us r 2 h7)
    (cut7_8_10_up r 5 h18)
    (cut7_10_z_8p r 10 h19)
    (cut2_7_z_10s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_8_7_5s r h6)
    (cut2_10_7_8s r h5)
    (cut5_7_z_10s r 2 h8)
    (cut5_2_z_7s r 2 h12)
    (cut5_8_z_us r 2 5 h14)
    (cut5_10_z_8s r 2 h9)
    (cut8_7_z_10p r 5 h17)
    (cut8_2_z_us r 5 7 h16)
    (cut8_5_z_us r 5 2 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_2_z_up r 8 7)
    (cut10_5_z_up r 8 2)
    (cut10_8_z_up r 8 5)

theorem seed29162 (r : Model) : Yes (asgn r) (seeds 29162) :=
  moveClause r 29162 (sparseMask 0x93018303ce06be0848087908ec097109bf09cc09d00a8b3163316731b131b53369336b33973561378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 5 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h10)
    (cut7_5_8_us r 2 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut2_8_7_10s r h5)
    (cut5_7_z_8s r 2 h9)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_8_z_10s r 2 h7)
    (cut10_7_z_up r 5 8)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_8_z_up r 5 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_5_10_up r 2 h16)
    (cut8_10_z_up r 10 5 h20)

theorem seed29163 (r : Model) : Yes (asgn r) (seeds 29163) :=
  moveClause r 29163 (sparseMask 0x930187090f0966097109bf09ca0a8b3163316731e931ed337d337f339b35613791) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 5 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_9_us r 7 h10)
    (cut7_5_9_us r 2 h8)
    (cut7_10_9_up r 5 h16)
    (cut7_9_z_10p r 9 h15)
    (cut2_7_z_9s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut2_9_7_10s r h5)
    (cut5_7_z_9s r 2 h9)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_9_z_10s r 2 h7)
    (cut10_7_z_up r 5 9)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)

theorem seed29164 (r : Model) : Yes (asgn r) (seeds 29164) :=
  moveClause r 29164 (sparseMask 0x93018303d1050f05b105db075b0791084b08e308ef0a970b6b316b316f317731b131b532bf32dd33eb33ed3653365536dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7254 r) rfl
  let h7 := neg h (eq7253 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 6 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h12)
    (cut7_6_8_us r 2 h8)
    (cut7_4_8_us r 6 h10)
    (cut7_8_z_us r 8 4 h17)
    (cut2_7_z_8s r 7 h13)
    (cut2_6_7_us r 2 h16)
    (cut2_4_7_6s r h7)
    (cut2_8_7_us r 4 h14)
    (cut6_7_z_8s r 2 h9)
    (cut6_2_z_7s r 2 h15)
    (cut6_4_z_us r 2 6 h23)
    (cut6_8_z_us r 2 4 h18)
    (cut4_7_6_8s r h5)
    (cut4_2_6_7s r h6)
    (cut4_6_z_us r 6 2 h21)
    (cut4_8_6_us r 4 h11)
    (cut8_7_z_us r 4 8 h19)
    (cut8_2_z_us r 4 7 h24)
    (cut8_6_z_us r 4 2 h20)
    (cut8_4_z_us r 4 6 h22)

theorem seed29165 (r : Model) : Yes (asgn r) (seeds 29165) :=
  moveClause r 29165 (sparseMask 0x93018303d10609069b06c1076f0791084b086508e308ef0a97316b316f31b131b53345336b33eb33ed355d3657365936fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq7130 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6660 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 7 2 6 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h13)
    (cut7_6_8_us r 2 h9)
    (cut7_5_8_us r 6 h11)
    (cut7_8_z_us r 8 5 h17)
    (cut2_7_z_8s r 7 h14)
    (cut2_6_7_us r 2 h16)
    (cut2_5_7_6s r h7)
    (cut2_8_7_5s r h8)
    (cut6_7_z_8s r 2 h10)
    (cut6_2_z_7s r 2 h15)
    (cut6_5_z_us r 2 6 h23)
    (cut6_8_z_us r 2 5 h18)
    (cut5_7_6_8s r h5)
    (cut5_2_6_7s r h6)
    (cut5_6_z_us r 6 2 h21)
    (cut5_8_6_us r 5 h12)
    (cut8_7_z_us r 5 8 h19)
    (cut8_2_z_us r 5 7 h24)
    (cut8_6_z_us r 5 2 h20)
    (cut8_5_z_us r 5 6 h22)

theorem seed29166 (r : Model) : Yes (asgn r) (seeds 29166) :=
  moveClause r 29166 (sparseMask 0x93018b0609069b076f097109c709cd0a97316b316f321d3221334d3393340734093561365736593709) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq7132 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTestAdj r.q 7 2 6 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h13)
    (cut7_6_10_us r 2 h9)
    (cut7_5_10_us r 6 h11)
    (cut7_10_z_us r 10 5 h17)
    (cut2_7_z_10s r 7 h14)
    (cut2_6_7_us r 2 h16)
    (cut2_5_7_6s r h7)
    (cut2_10_7_5s r h8)
    (cut6_7_z_10s r 2 h10)
    (cut6_2_z_7s r 2 h15)
    (cut6_5_z_us r 2 6 h20)
    (cut6_10_z_us r 2 5 h18)
    (cut5_7_6_10s r h5)
    (cut5_2_6_7s r h6)
    (cut5_6_z_us r 6 2 h19)
    (cut5_10_6_us r 5 h12)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)

theorem seed29167 (r : Model) : Yes (asgn r) (seeds 29167) :=
  moveClause r 29167 (sparseMask 0x93018b03d107910848086908e308ec097d09cc09d00a97316b316f321d322133f534073409365b3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq7257 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 6 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h10)
    (cut7_6_10_us r 2 h7)
    (cut7_8_10_up r 6 h18)
    (cut7_10_z_8p r 10 h19)
    (cut2_7_z_10s r 7 h11)
    (cut2_6_7_us r 2 h13)
    (cut2_8_7_6s r h6)
    (cut2_10_7_8s r h5)
    (cut6_7_z_10s r 2 h8)
    (cut6_2_z_7s r 2 h12)
    (cut6_8_z_us r 2 6 h14)
    (cut6_10_z_8s r 2 h9)
    (cut8_7_z_10p r 6 h17)
    (cut8_2_z_us r 6 7 h16)
    (cut8_6_z_us r 6 2 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_2_z_up r 8 7)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)

theorem seed29168 (r : Model) : Yes (asgn r) (seeds 29168) :=
  moveClause r 29168 (sparseMask 0x93018303ce078e0848087908ec097509c709cc09d00a97316b316f31b131b533eb33ed340d365f378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 6 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h10)
    (cut7_6_8_us r 2 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)
    (cut2_7_z_8s r 7 h11)
    (cut2_6_7_us r 2 h13)
    (cut2_10_7_6s r h6)
    (cut2_8_7_10s r h5)
    (cut6_7_z_8s r 2 h9)
    (cut6_2_z_7s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_8_z_10s r 2 h7)
    (cut10_7_z_up r 6 8)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)
    (cut10_8_z_up r 6 10)
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_6_10_up r 2 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed29169 (r : Model) : Yes (asgn r) (seeds 29169) :=
  moveClause r 29169 (sparseMask 0x930187090f0966097509c709ca0a97316b316f31e931ed33f933fb3411365f3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 6 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_9_us r 7 h10)
    (cut7_6_9_us r 2 h8)
    (cut7_10_9_up r 6 h16)
    (cut7_9_z_10p r 9 h15)
    (cut2_7_z_9s r 7 h11)
    (cut2_6_7_us r 2 h13)
    (cut2_10_7_6s r h6)
    (cut2_9_7_10s r h5)
    (cut6_7_z_9s r 2 h9)
    (cut6_2_z_7s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_9_z_10s r 2 h7)
    (cut10_7_z_up r 6 9)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)
    (cut10_9_z_up r 6 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)

theorem seed29170 (r : Model) : Yes (asgn r) (seeds 29170) :=
  moveClause r 29170 (sparseMask 0x93018703d1084a08ee090f0966097d09d00aa9317731e931ed37693791) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq490 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 8 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_9_us r 7 h7)
    (cut7_8_9_up r 2 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)
    (cut2_7_z_9s r 7 h8)
    (cut2_8_7_us r 2 h9)
    (cut2_10_7_8s r h6)
    (cut2_9_7_10s r h5)
    (cut8_7_z_9p r 2 h11)
    (cut8_2_z_us r 2 7 h10)
    (cut8_10_z_up r 2 8 h14)
    (cut8_9_z_10p r 2)
    (cut10_7_z_up r 8 9)
    (cut10_2_z_up r 8 7)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)

theorem seed29171 (r : Model) : Yes (asgn r) (seeds 29171) :=
  moveClause r 29171 (sparseMask 0x93018301f702ae02c202d403d103e2084b085608ef08f609210968096e0a410aaf3177318131b131b531ef372737293813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 2 9 1 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_9_8_up r 2 h23)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut2_7_z_8s r 7 h10)
    (cut2_9_7_us r 2 h11)
    (cut2_1_7_9s r h6)
    (cut2_8_7_us r 1 h12)
    (cut9_7_z_up r 2 8 h21)
    (cut9_2_z_up r 2 7 h20)
    (cut9_1_z_up r 2 9 h19)
    (cut9_8_z_up r 2 1 h22)
    (cut1_7_9_8s r h5)
    (cut1_2_9_7s r h7)
    (cut1_9_z_us r 9 2 h13)
    (cut1_8_9_us r 1 h8)
    (cut8_7_z_us r 1 8 h15)
    (cut8_2_z_us r 1 7 h16)
    (cut8_9_z_up r 1 2 h24)
    (cut8_1_z_9p r 1 h18)

theorem seed29172 (r : Model) : Yes (asgn r) (seeds 29172) :=
  moveClause r 29172 (sparseMask 0x93018303d103e2041904c404d804ea084b085608ef08f6093d0968096e0aaf0b0b3177318131b131b53293376b376d3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7394 r) rfl
  let h7 := neg h (eq7393 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 2 9 3 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_9_8_up r 2 h23)
    (cut7_3_8_9p r h18)
    (cut7_8_z_us r 8 3 h14)
    (cut2_7_z_8s r 7 h10)
    (cut2_9_7_us r 2 h11)
    (cut2_3_7_9s r h7)
    (cut2_8_7_us r 3 h12)
    (cut9_7_z_up r 2 8 h21)
    (cut9_2_z_up r 2 7 h17)
    (cut9_3_z_up r 2 9 h20)
    (cut9_8_z_up r 2 3 h22)
    (cut3_7_9_8s r h5)
    (cut3_2_9_7s r h6)
    (cut3_9_z_us r 9 2 h13)
    (cut3_8_9_us r 3 h8)
    (cut8_7_z_us r 3 8 h15)
    (cut8_2_z_us r 3 7 h16)
    (cut8_9_z_up r 3 2 h24)
    (cut8_3_z_9p r 3 h19)

theorem seed29173 (r : Model) : Yes (asgn r) (seeds 29173) :=
  moveClause r 29173 (sparseMask 0x93018b03e2061b06aa06d009570966097109cd0aaf3181321d3221338735613773377538eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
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
  fiveTestAdj r.q 7 2 9 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h10)
    (cut7_9_10_up r 2 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)
    (cut2_7_z_10s r 7 h11)
    (cut2_9_7_us r 2 h12)
    (cut2_5_7_9s r h7)
    (cut2_10_7_5s r h8)
    (cut9_7_z_10p r 2)
    (cut9_2_z_up r 2 7 h15)
    (cut9_5_z_up r 2 9 h17)
    (cut9_10_z_up r 2 5)
    (cut5_7_9_10s r h5)
    (cut5_2_9_7s r h6)
    (cut5_9_z_us r 9 2 h14)
    (cut5_10_9_us r 5 h9)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed29174 (r : Model) : Yes (asgn r) (seeds 29174) :=
  moveClause r 29174 (sparseMask 0x93018b03e206f9077c079e083809610966097509cd0aaf3181321d32213403365f37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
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
  fiveTestAdj r.q 7 2 9 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h9)
    (cut7_9_10_up r 2 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)
    (cut2_7_z_10s r 7 h10)
    (cut2_9_7_us r 2 h11)
    (cut2_6_7_9s r h6)
    (cut2_10_7_6s r h7)
    (cut9_7_z_10p r 2)
    (cut9_2_z_up r 2 7 h14)
    (cut9_6_z_up r 2 9 h16)
    (cut9_10_z_up r 2 6)
    (cut6_7_9_10p r h17)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h13)
    (cut6_10_9_us r 6 h8)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)

theorem seed29175 (r : Model) : Yes (asgn r) (seeds 29175) :=
  moveClause r 29175 (sparseMask 0x93018b03d003e2087308f60966096e097d09cc0aaf3181321d32213769377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 7 2 9 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_10_us r 7 h7)
    (cut7_9_10_up r 2 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)
    (cut2_7_z_10s r 7 h8)
    (cut2_9_7_us r 2 h9)
    (cut2_8_7_9s r h5)
    (cut2_10_7_8s r h6)
    (cut9_7_z_10p r 2)
    (cut9_2_z_up r 2 7 h11)
    (cut9_8_z_up r 2 9 h12)
    (cut9_10_z_up r 2 8)
    (cut8_7_9_10p r )
    (cut8_2_9_up r 7 h10)
    (cut8_9_z_up r 9 2 h14)
    (cut8_10_9_up r 8)
    (cut10_7_z_up r 8 10)
    (cut10_2_z_up r 8 7)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)

theorem seed29176 (r : Model) : Yes (asgn r) (seeds 29176) :=
  moveClause r 29176 (sparseMask 0x93018303ce03e208480856087908ec096809810aaf318131b131b5377d378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7402 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := pos h (eq488 r) rfl
  let h11 := pos h (eq498 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTestAdj r.q 7 2 9 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_2_8_us r 7 h7)
    (cut7_9_8_up r 2 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)
    (cut2_7_z_8s r 7 h8)
    (cut2_9_7_us r 2 h9)
    (cut2_10_7_9s r h6)
    (cut2_8_7_10s r h5)
    (cut9_7_z_up r 2 8 h13)
    (cut9_2_z_up r 2 7 h11)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut10_7_z_up r 9 8)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut8_7_10_up r 8 h12)
    (cut8_2_10_up r 7 h10)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)

theorem seed29177 (r : Model) : Yes (asgn r) (seeds 29177) :=
  moveClause r 29177 (sparseMask 0x93018301fd02ac02c003d1084b08ef099109cc09d00a410ab33177318b31b131b53223373f3741382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7372 r) rfl
  let h7 := neg h (eq7371 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 10 1 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_10_8_up r 2 h19)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut2_7_z_8s r 7 h10)
    (cut2_10_7_us r 2 h11)
    (cut2_1_7_10s r h6)
    (cut2_8_7_us r 1 h12)
    (cut10_7_z_up r 2 8)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut1_7_10_8s r h5)
    (cut1_2_10_7s r h7)
    (cut1_10_z_us r 10 2 h13)
    (cut1_8_10_us r 1 h8)
    (cut8_7_z_us r 1 8 h15)
    (cut8_2_z_us r 1 7 h16)
    (cut8_10_z_up r 1 2 h20)
    (cut8_1_z_10p r 1 h18)

theorem seed29178 (r : Model) : Yes (asgn r) (seeds 29178) :=
  moveClause r 29178 (sparseMask 0x93018703e2062106aa085608fd096909bf09ca0ab3318b31e931ed339b355f3787378938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7408 r) rfl
  let h7 := neg h (eq7407 r) rfl
  let h8 := neg h (eq7131 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 10 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_9_us r 7 h10)
    (cut7_10_9_up r 2 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)
    (cut2_7_z_9s r 7 h11)
    (cut2_10_7_us r 2 h12)
    (cut2_5_7_10s r h7)
    (cut2_9_7_5s r h8)
    (cut10_7_z_up r 2 9)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_7_10_9s r h5)
    (cut5_2_10_7s r h6)
    (cut5_10_z_us r 10 2 h13)
    (cut5_9_10_us r 5 h9)
    (cut9_7_z_up r 5 9 h17)
    (cut9_2_z_up r 5 7 h15)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed29179 (r : Model) : Yes (asgn r) (seeds 29179) :=
  moveClause r 29179 (sparseMask 0x93018303d106ff077e078e083a084b086908ef09c709cc09d00ab3318b31b131b5340d365b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 2 10 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_8_us r 7 h9)
    (cut7_10_8_up r 2 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)
    (cut2_7_z_8s r 7 h10)
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_8_7_6s r h7)
    (cut10_7_z_up r 2 8)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut6_7_10_8p r h18)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_8_10_us r 6 h8)
    (cut8_7_z_us r 6 8 h14)
    (cut8_2_z_us r 6 7 h15)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h17)

theorem seed29180 (r : Model) : Yes (asgn r) (seeds 29180) :=
  moveClause r 29180 (sparseMask 0x93018703e206ff077c083808560901096909c709ca0ab3318b31e931ed3411365d378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 2 10 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)
    (cut2_7_z_9s r 7 h10)
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_9_7_6s r h7)
    (cut10_7_z_up r 2 9)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut6_7_10_9p r h16)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_9_10_us r 6 h8)
    (cut9_7_z_up r 6 9 h17)
    (cut9_2_z_up r 6 7 h14)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)

theorem seed29181 (r : Model) : Yes (asgn r) (seeds 29181) :=
  moveClause r 29181 (sparseMask 0xcd0117018301ab04d9052b05db084b087d08c508ef09e90b230b6b308b3091317131793255325732613277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAdj r.q 7 3 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h7)
    (cut7_0_8_us r 3 h12)
    (cut7_4_8_us r 0 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut3_7_z_8s r 7 h8)
    (cut3_0_7_us r 3 h14)
    (cut3_4_7_us r 0 h11)
    (cut3_8_7_us r 4 h9)
    (cut0_7_z_8s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut0_4_z_us r 3 0 h21)
    (cut0_8_z_us r 3 4 h18)
    (cut4_7_z_8s r 0 h6)
    (cut4_3_z_7s r 0 h10)
    (cut4_0_z_us r 0 3 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_3_z_us r 4 7 h22)
    (cut8_0_z_us r 4 3 h23)
    (cut8_4_z_us r 4 0 h20)

theorem seed29182 (r : Model) : Yes (asgn r) (seeds 29182) :=
  moveClause r 29182 (sparseMask 0xcd0117018701c004ea052b05ec08560913094b096909e90b230b71308b3091317b3183325532573263328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTestAdj r.q 7 3 0 4 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h7)
    (cut7_0_9_us r 3 h12)
    (cut7_4_9_us r 0 h5)
    (cut7_9_z_us r 9 4 h16)
    (cut3_7_z_9s r 7 h8)
    (cut3_0_7_us r 3 h14)
    (cut3_4_7_us r 0 h11)
    (cut3_9_7_us r 4 h9)
    (cut0_7_z_9s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut0_4_z_us r 3 0 h19)
    (cut0_9_z_us r 3 4 h18)
    (cut4_7_z_9s r 0 h6)
    (cut4_3_z_7s r 0 h10)
    (cut4_0_z_us r 0 3 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut9_7_z_up r 4 9 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut9_0_z_up r 4 3 h21)
    (cut9_4_z_up r 4 0 h23)

theorem seed29183 (r : Model) : Yes (asgn r) (seeds 29183) :=
  moveClause r 29183 (sparseMask 0xcd018301aa01c004d804ea084a0856087308ee08f609130968096e09e90c8d308b30913171317931b732633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 0 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h6)
    (cut7_0_8_us r 3 h10)
    (cut7_9_8_up r 0 h23)
    (cut7_8_z_9p r 8 h21)
    (cut3_7_z_8s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h8)
    (cut3_8_7_9s r h5)
    (cut0_7_z_8s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_9_z_us r 3 0 h14)
    (cut0_8_z_9s r 3 h9)
    (cut9_7_z_up r 0 8 h20)
    (cut9_3_z_up r 0 7 h18)
    (cut9_0_z_up r 0 3 h16)
    (cut9_8_z_up r 0 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_0_9_up r 3 h15)
    (cut8_9_z_up r 9 0 h24)

theorem seed29184 (r : Model) : Yes (asgn r) (seeds 29184) :=
  moveClause r 29184 (sparseMask 0xcd018b01c004ea09130966098109ca09e90c8d308b30913185318d31f5326332a732a937b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 3 0 9 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h6)
    (cut7_0_10_us r 3 h10)
    (cut7_9_10_up r 0 h17)
    (cut7_10_z_9p r 10 h18)
    (cut3_7_z_10s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h8)
    (cut3_10_7_9s r h5)
    (cut0_7_z_10s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_9_z_us r 3 0 h14)
    (cut0_10_z_9s r 3 h9)
    (cut9_7_z_10p r 0)
    (cut9_3_z_up r 0 7 h16)
    (cut9_0_z_up r 0 3 h15)
    (cut9_10_z_up r 0 9)
    (cut10_7_z_up r 9 10)
    (cut10_3_z_up r 9 7)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)

theorem seed29185 (r : Model) : Yes (asgn r) (seeds 29185) :=
  moveClause r 29185 (sparseMask 0xcd0187090f0966098509ca09e90ccb308b3091317b318331f33265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 3 0 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_9_us r 7 h6)
    (cut7_0_9_us r 3 h10)
    (cut7_10_9_up r 0 h16)
    (cut7_9_z_10p r 9 h15)
    (cut3_7_z_9s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_10_7_us r 0 h8)
    (cut3_9_7_10s r h5)
    (cut0_7_z_9s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_10_z_us r 3 0 h14)
    (cut0_9_z_10s r 3 h9)
    (cut10_7_z_up r 0 9)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)
    (cut10_9_z_up r 0 10)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)

theorem seed29186 (r : Model) : Yes (asgn r) (seeds 29186) :=
  moveClause r 29186 (sparseMask 0x6900cd018701c0020102d404ea08560913092109690a4f0ac30c8d308b309131513155317b318331e731eb3263328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 7 3 1 0 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h5)
    (cut7_1_9_us r 3 h8)
    (cut7_0_9_us r 1 h10)
    (cut7_9_z_us r 9 0 h16)
    (cut3_7_z_9s r 7 h6)
    (cut3_1_7_us r 3 h12)
    (cut3_0_7_us r 1 h14)
    (cut3_9_7_us r 0 h7)
    (cut1_7_z_9s r 3 h9)
    (cut1_3_z_7s r 3 h13)
    (cut1_0_z_us r 3 1 h20)
    (cut1_9_z_us r 3 0 h17)
    (cut0_7_z_9s r 1 h11)
    (cut0_3_z_7s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut0_9_z_us r 1 0 h18)
    (cut9_7_z_up r 0 9 h24)
    (cut9_3_z_up r 0 7 h23)
    (cut9_1_z_up r 0 3 h22)
    (cut9_0_z_up r 0 1 h21)

theorem seed29187 (r : Model) : Yes (asgn r) (seeds 29187) :=
  moveClause r 29187 (sparseMask 0x6900cd018b02010985099109cd0a4f0ac30ccb308b3091315131553185318d321b321f326532a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTestAdj r.q 7 3 1 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h5)
    (cut7_1_10_us r 3 h8)
    (cut7_0_10_us r 1 h10)
    (cut7_10_z_us r 10 0 h16)
    (cut3_7_z_10s r 7 h6)
    (cut3_1_7_us r 3 h12)
    (cut3_0_7_us r 1 h14)
    (cut3_10_7_us r 0 h7)
    (cut1_7_z_10s r 3 h9)
    (cut1_3_z_7s r 3 h13)
    (cut1_0_z_us r 3 1 h20)
    (cut1_10_z_us r 3 0 h17)
    (cut0_7_z_10s r 1 h11)
    (cut0_3_z_7s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut0_10_z_us r 1 0 h18)
    (cut10_7_z_up r 0 10)
    (cut10_3_z_up r 0 7)
    (cut10_1_z_up r 0 3)
    (cut10_0_z_up r 0 1)

theorem seed29188 (r : Model) : Yes (asgn r) (seeds 29188) :=
  moveClause r 29188 (sparseMask 0xcd018702c302d404d904ea084a0856088f08ee08f609090968096e0a410ac33151315531bb31e731eb3261328f3291379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 1 8 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h6)
    (cut7_1_9_us r 3 h9)
    (cut7_8_9_up r 1 h21)
    (cut7_9_z_8p r 9 h23)
    (cut3_7_z_9s r 7 h7)
    (cut3_1_7_us r 3 h12)
    (cut3_8_7_us r 1 h8)
    (cut3_9_7_8s r h5)
    (cut1_7_z_9s r 3 h10)
    (cut1_3_z_7s r 3 h13)
    (cut1_8_z_us r 3 1 h14)
    (cut1_9_z_8s r 3 h11)
    (cut8_7_z_9p r 1 h19)
    (cut8_3_z_us r 1 7 h15)
    (cut8_1_z_us r 1 3 h16)
    (cut8_9_z_up r 1 8 h24)
    (cut9_7_z_up r 8 9 h20)
    (cut9_3_z_up r 8 7 h18)
    (cut9_1_z_up r 8 3 h17)
    (cut9_8_z_up r 8 1 h22)

theorem seed29189 (r : Model) : Yes (asgn r) (seeds 29189) :=
  moveClause r 29189 (sparseMask 0xcd018302c202d404d804ea084a0856087308ee08f609210968096e0a490ac33151315531af31b331ef32633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 1 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h6)
    (cut7_1_8_us r 3 h10)
    (cut7_9_8_up r 1 h23)
    (cut7_8_z_9p r 8 h21)
    (cut3_7_z_8s r 7 h7)
    (cut3_1_7_us r 3 h12)
    (cut3_9_7_us r 1 h8)
    (cut3_8_7_9s r h5)
    (cut1_7_z_8s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut1_9_z_us r 3 1 h14)
    (cut1_8_z_9s r 3 h9)
    (cut9_7_z_up r 1 8 h20)
    (cut9_3_z_up r 1 7 h18)
    (cut9_1_z_up r 1 3 h16)
    (cut9_8_z_up r 1 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_1_9_up r 3 h15)
    (cut8_9_z_up r 9 1 h24)

theorem seed29190 (r : Model) : Yes (asgn r) (seeds 29190) :=
  moveClause r 29190 (sparseMask 0xcd018302c004d60848087908ec099109cc09d00a4d0ac33151315531af31b3322332653277327937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 1 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h6)
    (cut7_1_8_us r 3 h10)
    (cut7_10_8_up r 1 h19)
    (cut7_8_z_10p r 8 h18)
    (cut3_7_z_8s r 7 h7)
    (cut3_1_7_us r 3 h12)
    (cut3_10_7_us r 1 h8)
    (cut3_8_7_10s r h5)
    (cut1_7_z_8s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut1_10_z_us r 3 1 h14)
    (cut1_8_z_10s r 3 h9)
    (cut10_7_z_up r 1 8)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h16)
    (cut8_1_10_up r 3 h15)
    (cut8_10_z_up r 10 1 h20)

theorem seed29191 (r : Model) : Yes (asgn r) (seeds 29191) :=
  moveClause r 29191 (sparseMask 0xcd018303d003e204d804ea084a0856087308ee08f6092f0968096e0aaf0ad13153315731b131b531f132633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 2 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h6)
    (cut7_2_8_us r 3 h10)
    (cut7_9_8_up r 2 h23)
    (cut7_8_z_9p r 8 h21)
    (cut3_7_z_8s r 7 h7)
    (cut3_2_7_us r 3 h12)
    (cut3_9_7_us r 2 h8)
    (cut3_8_7_9s r h5)
    (cut2_7_z_8s r 3 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_9_z_us r 3 2 h14)
    (cut2_8_z_9s r 3 h9)
    (cut9_7_z_up r 2 8 h20)
    (cut9_3_z_up r 2 7 h18)
    (cut9_2_z_up r 2 3 h16)
    (cut9_8_z_up r 2 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_2_9_up r 3 h15)
    (cut8_9_z_up r 9 2 h24)

theorem seed29192 (r : Model) : Yes (asgn r) (seeds 29192) :=
  moveClause r 29192 (sparseMask 0xcd018303ce04d60848087908ec099d09cc09d00ab30ad13153315731b131b5322532653277327937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 2 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h6)
    (cut7_2_8_us r 3 h10)
    (cut7_10_8_up r 2 h19)
    (cut7_8_z_10p r 8 h18)
    (cut3_7_z_8s r 7 h7)
    (cut3_2_7_us r 3 h12)
    (cut3_10_7_us r 2 h8)
    (cut3_8_7_10s r h5)
    (cut2_7_z_8s r 3 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_10_z_us r 3 2 h14)
    (cut2_8_z_10s r 3 h9)
    (cut10_7_z_up r 2 8)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h16)
    (cut8_2_10_up r 3 h15)
    (cut8_10_z_up r 10 2 h20)

theorem seed29193 (r : Model) : Yes (asgn r) (seeds 29193) :=
  moveClause r 29193 (sparseMask 0xcd0187090f0966099d09ca0ab30ad13153315731e931ed32293265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 3 2 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_9_us r 7 h6)
    (cut7_2_9_us r 3 h10)
    (cut7_10_9_up r 2 h16)
    (cut7_9_z_10p r 9 h15)
    (cut3_7_z_9s r 7 h7)
    (cut3_2_7_us r 3 h12)
    (cut3_10_7_us r 2 h8)
    (cut3_9_7_10s r h5)
    (cut2_7_z_9s r 3 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_10_z_us r 3 2 h14)
    (cut2_9_z_10s r 3 h9)
    (cut10_7_z_up r 2 9)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)

theorem seed29194 (r : Model) : Yes (asgn r) (seeds 29194) :=
  moveClause r 29194 (sparseMask 0xcd0117018301ab04d9052b05db084b087d08c508ef09fd0adf0c4d308b3091317131793255325732613277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAdj r.q 7 3 4 0 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h7)
    (cut7_4_8_us r 3 h5)
    (cut7_0_8_us r 4 h12)
    (cut7_8_z_us r 8 0 h16)
    (cut3_7_z_8s r 7 h8)
    (cut3_4_7_us r 3 h11)
    (cut3_0_7_us r 4 h14)
    (cut3_8_7_us r 0 h9)
    (cut4_7_z_8s r 3 h6)
    (cut4_3_z_7s r 3 h10)
    (cut4_0_z_us r 3 4 h24)
    (cut4_8_z_us r 3 0 h17)
    (cut0_7_z_8s r 4 h13)
    (cut0_3_z_7s r 4 h15)
    (cut0_4_z_us r 4 3 h21)
    (cut0_8_z_us r 4 0 h18)
    (cut8_7_z_us r 0 8 h19)
    (cut8_3_z_us r 0 7 h22)
    (cut8_4_z_us r 0 3 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed29195 (r : Model) : Yes (asgn r) (seeds 29195) :=
  moveClause r 29195 (sparseMask 0xcd018704d904ea05db05ec084a085608c508ee08f609090968096e0adf0b6b325532573261328f329132df32eb32ed379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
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
  fiveTestAdj r.q 7 3 4 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h9)
    (cut7_4_9_us r 3 h6)
    (cut7_8_9_up r 4 h21)
    (cut7_9_z_8p r 9 h23)
    (cut3_7_z_9s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_8_7_us r 4 h11)
    (cut3_9_7_8s r h5)
    (cut4_7_z_9s r 3 h7)
    (cut4_3_z_7s r 3 h12)
    (cut4_8_z_us r 3 4 h14)
    (cut4_9_z_8s r 3 h8)
    (cut8_7_z_9p r 4 h19)
    (cut8_3_z_us r 4 7 h16)
    (cut8_4_z_us r 4 3 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut9_7_z_up r 8 9 h20)
    (cut9_3_z_up r 8 7 h17)
    (cut9_4_z_up r 8 3 h18)
    (cut9_8_z_up r 8 4 h22)

theorem seed29196 (r : Model) : Yes (asgn r) (seeds 29196) :=
  moveClause r 29196 (sparseMask 0xcd018b04d905db084808c508ec097d09cc09d00adf0b6b32553257326132a732a932e132fb32fd37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 7 3 4 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h9)
    (cut7_4_10_us r 3 h6)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)
    (cut3_7_z_10s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_8_7_us r 4 h11)
    (cut3_10_7_8s r h5)
    (cut4_7_z_10s r 3 h7)
    (cut4_3_z_7s r 3 h12)
    (cut4_8_z_us r 3 4 h14)
    (cut4_10_z_8s r 3 h8)
    (cut8_7_z_10p r 4 h17)
    (cut8_3_z_us r 4 7 h16)
    (cut8_4_z_us r 4 3 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_3_z_up r 8 7)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)

theorem seed29197 (r : Model) : Yes (asgn r) (seeds 29197) :=
  moveClause r 29197 (sparseMask 0xcd018304d804ea05da05ec084a0856087308ee08f6094b0968096e0adf0b713255325732633277327932db32dd32ef37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 4 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h9)
    (cut7_4_8_us r 3 h7)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)
    (cut3_7_z_8s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_9_7_us r 4 h11)
    (cut3_8_7_9s r h5)
    (cut4_7_z_8s r 3 h8)
    (cut4_3_z_7s r 3 h12)
    (cut4_9_z_us r 3 4 h14)
    (cut4_8_z_9s r 3 h6)
    (cut9_7_z_up r 4 8 h20)
    (cut9_3_z_up r 4 7 h16)
    (cut9_4_z_up r 4 3 h18)
    (cut9_8_z_up r 4 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h15)
    (cut8_4_9_up r 3 h17)
    (cut8_9_z_up r 9 4 h24)

theorem seed29198 (r : Model) : Yes (asgn r) (seeds 29198) :=
  moveClause r 29198 (sparseMask 0xcd018304d605d80848087908ec09b509cc09d00adf0b753255325732653277327932db32dd32ff37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 4 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h9)
    (cut7_4_8_us r 3 h7)
    (cut7_10_8_up r 4 h19)
    (cut7_8_z_10p r 8 h18)
    (cut3_7_z_8s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_10_7_us r 4 h11)
    (cut3_8_7_10s r h5)
    (cut4_7_z_8s r 3 h8)
    (cut4_3_z_7s r 3 h12)
    (cut4_10_z_us r 3 4 h14)
    (cut4_8_z_10s r 3 h6)
    (cut10_7_z_up r 4 8)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h15)
    (cut8_4_10_up r 3 h16)
    (cut8_10_z_up r 10 4 h20)

theorem seed29199 (r : Model) : Yes (asgn r) (seeds 29199) :=
  moveClause r 29199 (sparseMask 0x3300cd0145018301ab04d9062506c1084b08d508ef0aed0c4d30f531793259325b326132773279331b331d33553369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6870 r) rfl
  let h8 := neg h (eq6842 r) rfl
  let h9 := neg h (eq6841 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6566 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 7 3 5 0 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h10)
    (cut7_5_8_us r 3 h5)
    (cut7_0_8_us r 5 h15)
    (cut7_8_z_us r 8 0 h17)
    (cut3_7_z_8s r 7 h11)
    (cut3_5_7_us r 3 h14)
    (cut3_0_7_5s r h8)
    (cut3_8_7_us r 0 h12)
    (cut5_7_z_8s r 3 h6)
    (cut5_3_z_7s r 3 h13)
    (cut5_0_z_us r 3 5 h24)
    (cut5_8_z_us r 3 0 h18)
    (cut0_7_5_8s r h7)
    (cut0_3_5_7s r h9)
    (cut0_5_z_us r 5 3 h21)
    (cut0_8_5_us r 0 h16)
    (cut8_7_z_us r 0 8 h19)
    (cut8_3_z_us r 0 7 h22)
    (cut8_5_z_us r 0 3 h20)
    (cut8_0_z_us r 0 5 h23)

theorem seed29200 (r : Model) : Yes (asgn r) (seeds 29200) :=
  moveClause r 29200 (sparseMask 0x3d00cd016d018701c004ea0703079e0856096109690af90c8d313f3183325d325f3263328f329133ad33af33e133f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 7 3 6 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h10)
    (cut7_6_9_us r 3 h5)
    (cut7_0_9_us r 6 h15)
    (cut7_9_z_us r 9 0 h17)
    (cut3_7_z_9s r 7 h11)
    (cut3_6_7_us r 3 h14)
    (cut3_0_7_6s r h8)
    (cut3_9_7_us r 0 h12)
    (cut6_7_z_9s r 3 h6)
    (cut6_3_z_7s r 3 h13)
    (cut6_0_z_us r 3 6 h20)
    (cut6_9_z_us r 3 0 h18)
    (cut0_7_6_9s r h7)
    (cut0_3_6_7s r h9)
    (cut0_6_z_us r 6 3 h19)
    (cut0_9_6_us r 0 h16)
    (cut9_7_z_up r 0 9 h24)
    (cut9_3_z_up r 0 7 h22)
    (cut9_6_z_up r 0 3 h23)
    (cut9_0_z_up r 0 6 h21)

theorem seed29201 (r : Model) : Yes (asgn r) (seeds 29201) :=
  moveClause r 29201 (sparseMask 0xcd018304d6078e0848087908ec097509c709cc09d00af9325d325f3277327933eb33ed340d36a337bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 6 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h10)
    (cut7_6_8_us r 3 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)
    (cut3_7_z_8s r 7 h11)
    (cut3_6_7_us r 3 h13)
    (cut3_10_7_6s r h6)
    (cut3_8_7_10s r h5)
    (cut6_7_z_8s r 3 h9)
    (cut6_3_z_7s r 3 h12)
    (cut6_10_z_us r 3 6 h14)
    (cut6_8_z_10s r 3 h7)
    (cut10_7_z_up r 6 8)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)
    (cut10_8_z_up r 6 10)
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h15)
    (cut8_6_10_up r 3 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed29202 (r : Model) : Yes (asgn r) (seeds 29202) :=
  moveClause r 29202 (sparseMask 0xcd0187090f0966097509c709ca0af9325d325f328f329133f933fb341136a337c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 3 6 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_9_us r 7 h10)
    (cut7_6_9_us r 3 h8)
    (cut7_10_9_up r 6 h16)
    (cut7_9_z_10p r 9 h15)
    (cut3_7_z_9s r 7 h11)
    (cut3_6_7_us r 3 h13)
    (cut3_10_7_6s r h6)
    (cut3_9_7_10s r h5)
    (cut6_7_z_9s r 3 h9)
    (cut6_3_z_7s r 3 h12)
    (cut6_10_z_us r 3 6 h14)
    (cut6_9_z_10s r 3 h7)
    (cut10_7_z_up r 6 9)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)
    (cut10_9_z_up r 6 10)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)

theorem seed29203 (r : Model) : Yes (asgn r) (seeds 29203) :=
  moveClause r 29203 (sparseMask 0x5100cd0187018e01ab01c004d904ea084a0856087d08ee08f60969096e0b0b0c8d31b932613263328f3291341f34213483) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 8 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h8)
    (cut7_8_9_up r 3 h22)
    (cut7_0_9_8p r h17)
    (cut7_9_z_us r 9 0 h13)
    (cut3_7_z_9s r 7 h9)
    (cut3_8_7_us r 3 h11)
    (cut3_0_7_8s r h6)
    (cut3_9_7_us r 0 h10)
    (cut8_7_z_9p r 3 h20)
    (cut8_3_z_us r 3 7 h15)
    (cut8_0_z_us r 3 8 h16)
    (cut8_9_z_up r 3 0 h24)
    (cut0_7_8_9s r h5)
    (cut0_3_8_7s r h7)
    (cut0_8_z_us r 8 3 h14)
    (cut0_9_8_us r 0 h12)
    (cut9_7_z_up r 0 9 h21)
    (cut9_3_z_up r 0 7 h19)
    (cut9_8_z_up r 0 3 h23)
    (cut9_0_z_up r 0 8 h18)

theorem seed29204 (r : Model) : Yes (asgn r) (seeds 29204) :=
  moveClause r 29204 (sparseMask 0xcd018704d904ea061506ae06c106d0084a085608d508ee08f608fd0969096e0b0b3261328f3291336f35a7379737993893) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq7167 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 8 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h10)
    (cut7_8_9_up r 3 h22)
    (cut7_5_9_8p r h18)
    (cut7_9_z_us r 9 5 h13)
    (cut3_7_z_9s r 7 h11)
    (cut3_8_7_us r 3 h12)
    (cut3_5_7_8s r h7)
    (cut3_9_7_5s r h8)
    (cut8_7_z_9p r 3 h20)
    (cut8_3_z_us r 3 7 h16)
    (cut8_5_z_us r 3 8 h15)
    (cut8_9_z_up r 3 5 h24)
    (cut5_7_8_9s r h5)
    (cut5_3_8_7s r h6)
    (cut5_8_z_us r 8 3 h14)
    (cut5_9_8_us r 5 h9)
    (cut9_7_z_up r 5 9 h21)
    (cut9_3_z_up r 5 7 h17)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h19)

theorem seed29205 (r : Model) : Yes (asgn r) (seeds 29205) :=
  moveClause r 29205 (sparseMask 0xcd018b04d9061506ac06c1084808d508ec097109cd09d00b0b326132a732a9337335a937973799389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq7168 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 8 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h10)
    (cut7_8_10_up r 3 h19)
    (cut7_5_10_8p r h17)
    (cut7_10_z_us r 10 5 h13)
    (cut3_7_z_10s r 7 h11)
    (cut3_8_7_us r 3 h12)
    (cut3_5_7_8s r h7)
    (cut3_10_7_5s r h8)
    (cut8_7_z_10p r 3 h18)
    (cut8_3_z_us r 3 7 h16)
    (cut8_5_z_us r 3 8 h15)
    (cut8_10_z_up r 3 5 h20)
    (cut5_7_8_10s r h5)
    (cut5_3_8_7s r h6)
    (cut5_8_z_us r 8 3 h14)
    (cut5_10_8_us r 5 h9)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed29206 (r : Model) : Yes (asgn r) (seeds 29206) :=
  moveClause r 29206 (sparseMask 0xcd018b04d906f3077e0791083a084808e308ec097509cd09d00b0b326132a732a933f536a3379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 8 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h9)
    (cut7_8_10_up r 3 h19)
    (cut7_6_10_8p r h16)
    (cut7_10_z_us r 10 6 h12)
    (cut3_7_z_10s r 7 h10)
    (cut3_8_7_us r 3 h11)
    (cut3_6_7_8s r h6)
    (cut3_10_7_6s r h7)
    (cut8_7_z_10p r 3 h18)
    (cut8_3_z_us r 3 7 h15)
    (cut8_6_z_us r 3 8 h14)
    (cut8_10_z_up r 3 6 h20)
    (cut6_7_8_10p r h17)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h13)
    (cut6_10_8_us r 6 h8)
    (cut10_7_z_up r 6 10)
    (cut10_3_z_up r 6 7)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)

theorem seed29207 (r : Model) : Yes (asgn r) (seeds 29207) :=
  moveClause r 29207 (sparseMask 0xcd018704d9084a08ee090f0966097d09d00b0b3261328f329137a137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq622 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 8 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_9_us r 7 h7)
    (cut7_8_9_up r 3 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)
    (cut3_7_z_9s r 7 h8)
    (cut3_8_7_us r 3 h9)
    (cut3_10_7_8s r h6)
    (cut3_9_7_10s r h5)
    (cut8_7_z_9p r 3 h11)
    (cut8_3_z_us r 3 7 h10)
    (cut8_10_z_up r 3 8 h14)
    (cut8_9_z_10p r 3)
    (cut10_7_z_up r 8 9)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed29208 (r : Model) : Yes (asgn r) (seeds 29208) :=
  moveClause r 29208 (sparseMask 0x5b00cd0183018e01aa01c004d904ea084b085608ef08f609130968096e0b110c4d31b73261326332773279342334253483) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6974 r) rfl
  let h7 := neg h (eq6973 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq1163 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAdj r.q 7 3 9 0 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h8)
    (cut7_9_8_up r 3 h23)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut3_7_z_8s r 7 h9)
    (cut3_9_7_us r 3 h10)
    (cut3_0_7_9s r h6)
    (cut3_8_7_us r 0 h11)
    (cut9_7_z_up r 3 8 h21)
    (cut9_3_z_up r 3 7 h20)
    (cut9_0_z_up r 3 9 h19)
    (cut9_8_z_up r 3 0 h22)
    (cut0_7_9_8s r h5)
    (cut0_3_9_7s r h7)
    (cut0_9_z_us r 9 3 h13)
    (cut0_8_9_us r 0 h12)
    (cut8_7_z_us r 0 8 h15)
    (cut8_3_z_us r 0 7 h16)
    (cut8_9_z_up r 0 3 h24)
    (cut8_0_z_9p r 0 h18)

theorem seed29209 (r : Model) : Yes (asgn r) (seeds 29209) :=
  moveClause r 29209 (sparseMask 0xcd018301f702ae02c202d404d904ea084b085608ef08f609210968096e0a410b1131ef3261326332773279372b372d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1314 r) rfl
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
  fiveTestAdj r.q 7 3 9 1 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h8)
    (cut7_9_8_up r 3 h23)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)
    (cut3_7_z_8s r 7 h9)
    (cut3_9_7_us r 3 h10)
    (cut3_1_7_9s r h6)
    (cut3_8_7_us r 1 h11)
    (cut9_7_z_up r 3 8 h21)
    (cut9_3_z_up r 3 7 h20)
    (cut9_1_z_up r 3 9 h19)
    (cut9_8_z_up r 3 1 h22)
    (cut1_7_9_8s r h5)
    (cut1_3_9_7s r h7)
    (cut1_9_z_us r 9 3 h13)
    (cut1_8_9_us r 1 h12)
    (cut8_7_z_us r 1 8 h15)
    (cut8_3_z_us r 1 7 h16)
    (cut8_9_z_up r 1 3 h24)
    (cut8_1_z_9p r 1 h18)

theorem seed29210 (r : Model) : Yes (asgn r) (seeds 29210) :=
  moveClause r 29210 (sparseMask 0xcd018304d904ea052105c605da05ec084b085608ef08f6094b0968096e0b110b6b326132633277327932ef37a337a5387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 7 3 9 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h9)
    (cut7_9_8_up r 3 h23)
    (cut7_4_8_9p r h18)
    (cut7_8_z_us r 8 4 h14)
    (cut3_7_z_8s r 7 h10)
    (cut3_9_7_us r 3 h11)
    (cut3_4_7_9s r h7)
    (cut3_8_7_us r 4 h12)
    (cut9_7_z_up r 3 8 h21)
    (cut9_3_z_up r 3 7 h17)
    (cut9_4_z_up r 3 9 h20)
    (cut9_8_z_up r 3 4 h22)
    (cut4_7_9_8s r h5)
    (cut4_3_9_7s r h6)
    (cut4_9_z_us r 9 3 h13)
    (cut4_8_9_us r 4 h8)
    (cut8_7_z_us r 4 8 h15)
    (cut8_3_z_us r 4 7 h16)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h19)

theorem seed29211 (r : Model) : Yes (asgn r) (seeds 29211) :=
  moveClause r 29211 (sparseMask 0xcd018b04ea061b06aa06d009570966097109cd0b11326332a732a9338735a937a737a938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7168 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 7 3 9 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h10)
    (cut7_9_10_up r 3 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)
    (cut3_7_z_10s r 7 h11)
    (cut3_9_7_us r 3 h12)
    (cut3_5_7_9s r h7)
    (cut3_10_7_5s r h8)
    (cut9_7_z_10p r 3)
    (cut9_3_z_up r 3 7 h15)
    (cut9_5_z_up r 3 9 h17)
    (cut9_10_z_up r 3 5)
    (cut5_7_9_10s r h5)
    (cut5_3_9_7s r h6)
    (cut5_9_z_us r 9 3 h14)
    (cut5_10_9_us r 5 h9)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed29212 (r : Model) : Yes (asgn r) (seeds 29212) :=
  moveClause r 29212 (sparseMask 0xcd018b04d804ea087308f60966096e097d09cc0b11326332a732a937a137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTestAdj r.q 7 3 9 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_10_us r 7 h7)
    (cut7_9_10_up r 3 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)
    (cut3_7_z_10s r 7 h8)
    (cut3_9_7_us r 3 h9)
    (cut3_8_7_9s r h5)
    (cut3_10_7_8s r h6)
    (cut9_7_z_10p r 3)
    (cut9_3_z_up r 3 7 h11)
    (cut9_8_z_up r 3 9 h12)
    (cut9_10_z_up r 3 8)
    (cut8_7_9_10p r )
    (cut8_3_9_up r 7 h10)
    (cut8_9_z_up r 9 3 h14)
    (cut8_10_9_up r 8)
    (cut10_7_z_up r 8 10)
    (cut10_3_z_up r 8 7)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed29213 (r : Model) : Yes (asgn r) (seeds 29213) :=
  moveClause r 29213 (sparseMask 0xcd018304d604ea08480856087908ec096809810b1132633277327937b137bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTestAdj r.q 7 3 9 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h7)
    (cut7_9_8_up r 3 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)
    (cut3_7_z_8s r 7 h8)
    (cut3_9_7_us r 3 h9)
    (cut3_10_7_9s r h6)
    (cut3_8_7_10s r h5)
    (cut9_7_z_up r 3 8 h13)
    (cut9_3_z_up r 3 7 h11)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_7_z_up r 9 8)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_7_10_up r 8 h12)
    (cut8_3_10_up r 7 h10)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed29214 (r : Model) : Yes (asgn r) (seeds 29214) :=
  moveClause r 29214 (sparseMask 0xcd018304d9052705c405d8084b08ef09b509cc09d00b150b6b326132653277327932ff37b337b5388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 10 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_8_us r 7 h9)
    (cut7_10_8_up r 3 h19)
    (cut7_4_8_10p r h17)
    (cut7_8_z_us r 8 4 h14)
    (cut3_7_z_8s r 7 h10)
    (cut3_10_7_us r 3 h11)
    (cut3_4_7_10s r h7)
    (cut3_8_7_us r 4 h12)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_7_10_8s r h5)
    (cut4_3_10_7s r h6)
    (cut4_10_z_us r 10 3 h13)
    (cut4_8_10_us r 4 h8)
    (cut8_7_z_us r 4 8 h15)
    (cut8_3_z_us r 4 7 h16)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h18)

theorem seed29215 (r : Model) : Yes (asgn r) (seeds 29215) :=
  moveClause r 29215 (sparseMask 0xcd018704ea06ff077c083808560901096909c709ca0b153265328f3291341136a137bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 3 10 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h9)
    (cut7_10_9_up r 3 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)
    (cut3_7_z_9s r 7 h10)
    (cut3_10_7_us r 3 h11)
    (cut3_6_7_10s r h6)
    (cut3_9_7_6s r h7)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_7_10_9p r h16)
    (cut6_3_10_7s r h5)
    (cut6_10_z_us r 10 3 h12)
    (cut6_9_10_us r 6 h8)
    (cut9_7_z_up r 6 9 h17)
    (cut9_3_z_up r 6 7 h14)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed29216 (r : Model) : Yes (asgn r) (seeds 29216) :=
  moveClause r 29216 (sparseMask 0xcd018704d604ea085608790909096809ca09d00b153265328f3291379f37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 3 10 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_3_9_us r 7 h7)
    (cut7_10_9_up r 3 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)
    (cut3_7_z_9s r 7 h8)
    (cut3_10_7_us r 3 h9)
    (cut3_8_7_10s r h5)
    (cut3_9_7_8s r h6)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut8_7_10_9p r )
    (cut8_3_10_up r 7 h10)
    (cut8_10_z_up r 10 3 h15)
    (cut8_9_10_up r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut9_3_z_up r 8 7 h11)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)

theorem seed29217 (r : Model) : Yes (asgn r) (seeds 29217) :=
  moveClause r 29217 (sparseMask 0xcd018304d8084a087308ee090f09cc0b1532653277327937af37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAdj r.q 7 3 10 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_3_8_us r 7 h7)
    (cut7_10_8_up r 3 h13)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h12)
    (cut3_7_z_8s r 7 h8)
    (cut3_10_7_us r 3 h9)
    (cut3_9_7_10s r h5)
    (cut3_8_7_9s r h6)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut9_7_10_up r 8)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut8_7_9_up r 8 h11)
    (cut8_3_9_up r 7 h10)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)

theorem seed29218 (r : Model) : Yes (asgn r) (seeds 29218) :=
  moveClause r 29218 (sparseMask 0xdd0107018301ab042304d905db084b087d08b308ef09fd0ac10b0b30bf30c131713179325532573277327932cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 7 4 0 3 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_4_8_us r 7 h5)
    (cut7_0_8_us r 4 h12)
    (cut7_3_8_us r 0 h8)
    (cut7_8_z_us r 8 3 h16)
    (cut4_7_z_8s r 7 h6)
    (cut4_0_7_us r 4 h14)
    (cut4_3_7_us r 0 h10)
    (cut4_8_7_us r 3 h7)
    (cut0_7_z_8s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut0_3_z_us r 4 0 h22)
    (cut0_8_z_us r 4 3 h18)
    (cut3_7_z_8s r 0 h9)
    (cut3_4_z_7s r 0 h11)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut8_7_z_us r 3 8 h19)
    (cut8_4_z_us r 3 7 h20)
    (cut8_0_z_us r 3 4 h23)
    (cut8_3_z_us r 3 0 h21)

theorem seed29219 (r : Model) : Yes (asgn r) (seeds 29219) :=
  moveClause r 29219 (sparseMask 0x1070145018301ab05db062506c1084b086508d508ef09fd0b8130bf30c130f53171317932c532c732db32dd3369336b35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 7 4 0 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_4_8_us r 7 h8)
    (cut7_0_8_us r 4 h12)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut4_7_z_8s r 7 h9)
    (cut4_0_7_us r 4 h15)
    (cut4_5_7_us r 0 h11)
    (cut4_8_7_5s r h5)
    (cut0_7_z_8s r 4 h13)
    (cut0_4_z_7s r 4 h16)
    (cut0_5_z_us r 4 0 h21)
    (cut0_8_z_5s r 4 h14)
    (cut5_7_z_8s r 0 h7)
    (cut5_4_z_7s r 0 h10)
    (cut5_0_z_us r 0 4 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut8_7_z_us r 5 8 h19)
    (cut8_4_z_us r 5 7 h22)
    (cut8_0_z_us r 5 4 h23)
    (cut8_5_z_us r 5 0 h20)

theorem seed29220 (r : Model) : Yes (asgn r) (seeds 29220) :=
  moveClause r 29220 (sparseMask 0x330135018301ab05db06c1084b08c508ef0b230b6b30b730b930e930f130f5317932c532c732db32dd335533573369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 7 5 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h5)
    (cut7_0_8_us r 5 h13)
    (cut7_4_8_us r 0 h9)
    (cut7_8_z_us r 8 4 h19)
    (cut5_7_z_8s r 7 h6)
    (cut5_0_7_us r 5 h15)
    (cut5_4_7_us r 0 h11)
    (cut5_8_7_us r 4 h7)
    (cut0_7_5_8s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut0_4_5_us r 0 h18)
    (cut0_8_5_us r 4 h14)
    (cut4_7_z_8s r 0 h10)
    (cut4_5_z_7s r 0 h12)
    (cut4_0_z_5s r 0 h17)
    (cut4_8_z_us r 0 4 h20)
    (cut8_7_z_us r 4 8 h21)
    (cut8_5_z_us r 4 7 h22)
    (cut8_0_z_us r 4 5 h24)
    (cut8_4_z_us r 4 0 h23)

theorem seed29221 (r : Model) : Yes (asgn r) (seeds 29221) :=
  moveClause r 29221 (sparseMask 0x8b018301ab03d1060f06c1084b087d08ef09d10c4d3071307730e930f130f9316331673171317931b533573369336b356d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7138 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 5 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_2_8_us r 5 h9)
    (cut7_0_8_us r 2 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_2_7_us r 5 h12)
    (cut5_0_7_us r 2 h15)
    (cut5_8_7_us r 0 h8)
    (cut2_7_5_8s r h5)
    (cut2_5_z_7s r 5 h13)
    (cut2_0_5_us r 2 h17)
    (cut2_8_5_us r 0 h14)
    (cut0_7_z_8s r 2 h11)
    (cut0_5_z_7s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut0_8_z_us r 2 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_5_z_us r 0 7 h22)
    (cut8_2_z_us r 0 5 h23)
    (cut8_0_z_us r 0 2 h24)

theorem seed29222 (r : Model) : Yes (asgn r) (seeds 29222) :=
  moveClause r 29222 (sparseMask 0x8b018b060f09a909cd0a6d0b1530d130d5310d3163316732213259325b32a732a9335f33913393358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAlt r.q 7 5 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h6)
    (cut7_2_10_us r 5 h13)
    (cut7_3_10_us r 2 h9)
    (cut7_10_z_us r 10 3 h19)
    (cut5_7_z_10s r 7 h7)
    (cut5_2_7_us r 5 h14)
    (cut5_3_7_us r 2 h11)
    (cut5_10_7_us r 3 h8)
    (cut2_7_5_10s r h5)
    (cut2_5_z_7s r 5 h15)
    (cut2_3_5_us r 2 h18)
    (cut2_10_5_us r 3 h16)
    (cut3_7_z_10s r 2 h10)
    (cut3_5_z_7s r 2 h12)
    (cut3_2_z_5s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)

theorem seed29223 (r : Model) : Yes (asgn r) (seeds 29223) :=
  moveClause r 29223 (sparseMask 0xc5018301ab04d9060f06c1084b087d08ef09e90c4d3073307930e930f13171317932373259325b327933573369336b35b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 5 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_3_8_us r 5 h9)
    (cut7_0_8_us r 3 h13)
    (cut7_8_z_us r 8 0 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_3_7_us r 5 h10)
    (cut5_0_7_us r 3 h15)
    (cut5_8_7_us r 0 h8)
    (cut3_7_5_8s r h5)
    (cut3_5_z_7s r 5 h11)
    (cut3_0_5_us r 3 h17)
    (cut3_8_5_us r 0 h12)
    (cut0_7_z_8s r 3 h14)
    (cut0_5_z_7s r 3 h16)
    (cut0_3_z_5s r 3 h18)
    (cut0_8_z_us r 3 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_5_z_us r 0 7 h22)
    (cut8_3_z_us r 0 5 h23)
    (cut8_0_z_us r 0 3 h24)

theorem seed29224 (r : Model) : Yes (asgn r) (seeds 29224) :=
  moveClause r 29224 (sparseMask 0xc5018b04d9060f06c1084808ec097d09cc09d00b0b32373259325b32a933573391339335b535c937ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 5 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h8)
    (cut7_3_10_us r 5 h11)
    (cut7_8_10_up r 3 h18)
    (cut7_10_z_8p r 10 h19)
    (cut5_7_z_10s r 7 h9)
    (cut5_3_7_us r 5 h12)
    (cut5_8_7_us r 3 h10)
    (cut5_10_7_8s r h5)
    (cut3_7_5_10s r h6)
    (cut3_5_z_7s r 5 h13)
    (cut3_8_5_us r 3 h14)
    (cut3_10_5_8s r h7)
    (cut8_7_z_10p r 3 h17)
    (cut8_5_z_us r 3 7 h15)
    (cut8_3_z_us r 3 5 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)

theorem seed29225 (r : Model) : Yes (asgn r) (seeds 29225) :=
  moveClause r 29225 (sparseMask 0xff018301ab05db060f06c1084b087d08ef09fd0c4d30b730b930e930f13171317932b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 5 4 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_4_8_us r 5 h9)
    (cut7_0_8_us r 4 h13)
    (cut7_8_z_us r 8 0 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_0_7_us r 4 h15)
    (cut5_8_7_us r 0 h8)
    (cut4_7_5_8s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_8_5_us r 0 h12)
    (cut0_7_z_8s r 4 h14)
    (cut0_5_z_7s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_8_z_us r 4 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_5_z_us r 0 7 h22)
    (cut8_4_z_us r 0 5 h23)
    (cut8_0_z_us r 0 4 h24)

theorem seed29226 (r : Model) : Yes (asgn r) (seeds 29226) :=
  moveClause r 29226 (sparseMask 0xff018701c005ec060f06d008560913096909fd0c8d30b730b930e930f1317b318332b532c532c732ed335b337d337f35e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 5 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_9_us r 7 h6)
    (cut7_4_9_us r 5 h9)
    (cut7_0_9_us r 4 h13)
    (cut7_9_z_us r 9 0 h19)
    (cut5_7_z_9s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_0_7_us r 4 h15)
    (cut5_9_7_us r 0 h8)
    (cut4_7_5_9s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_9_5_us r 0 h12)
    (cut0_7_z_9s r 4 h14)
    (cut0_5_z_7s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_9_z_us r 4 0 h20)
    (cut9_7_z_up r 0 9 h24)
    (cut9_5_z_up r 0 7 h23)
    (cut9_4_z_up r 0 5 h22)
    (cut9_0_z_up r 0 4 h21)

theorem seed29227 (r : Model) : Yes (asgn r) (seeds 29227) :=
  moveClause r 29227 (sparseMask 0xff018302c305db060f06c1084b088f08ef0a410b2530d730db3161316531af31b332b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 7 5 4 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_4_8_us r 5 h9)
    (cut7_1_8_us r 4 h13)
    (cut7_8_z_us r 8 1 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_1_7_us r 4 h15)
    (cut5_8_7_us r 1 h8)
    (cut4_7_5_8s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_8_5_us r 1 h12)
    (cut1_7_z_8s r 4 h14)
    (cut1_5_z_7s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_8_z_us r 4 1 h20)
    (cut8_7_z_us r 1 8 h21)
    (cut8_5_z_us r 1 7 h22)
    (cut8_4_z_us r 1 5 h23)
    (cut8_1_z_us r 1 4 h24)

theorem seed29228 (r : Model) : Yes (asgn r) (seeds 29228) :=
  moveClause r 29228 (sparseMask 0xff018702d405ec060f06d00856092109690a490b2530d730db3161316531e731eb32b532c532c732ed335b337d337f35e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6689 r) rfl
  let h14 := neg h (eq6687 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 5 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_9_us r 7 h6)
    (cut7_4_9_us r 5 h9)
    (cut7_1_9_us r 4 h13)
    (cut7_9_z_us r 9 1 h19)
    (cut5_7_z_9s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_1_7_us r 4 h15)
    (cut5_9_7_us r 1 h8)
    (cut4_7_5_9s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_9_5_us r 1 h12)
    (cut1_7_z_9s r 4 h14)
    (cut1_5_z_7s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_9_z_us r 4 1 h20)
    (cut9_7_z_up r 1 9 h24)
    (cut9_5_z_up r 1 7 h23)
    (cut9_4_z_up r 1 5 h22)
    (cut9_1_z_up r 1 4 h21)

theorem seed29229 (r : Model) : Yes (asgn r) (seeds 29229) :=
  moveClause r 29229 (sparseMask 0xff018b060f099109cd0a4d0b2530d730db31613165321b321f32b732c532c732fd335f3391339335f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6713 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 7 5 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h6)
    (cut7_4_10_us r 5 h9)
    (cut7_1_10_us r 4 h13)
    (cut7_10_z_us r 10 1 h19)
    (cut5_7_z_10s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_1_7_us r 4 h15)
    (cut5_10_7_us r 1 h8)
    (cut4_7_5_10s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_10_5_us r 1 h12)
    (cut1_7_z_10s r 4 h14)
    (cut1_5_z_7s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_10_z_us r 4 1 h20)
    (cut10_7_z_up r 1 10)
    (cut10_5_z_up r 1 7)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed29230 (r : Model) : Yes (asgn r) (seeds 29230) :=
  moveClause r 29230 (sparseMask 0xff018303d105db060f06c1084b08a108ef0aa90b3330d930dd3163316731b131b532b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6660 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 7 5 4 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_4_8_us r 5 h9)
    (cut7_2_8_us r 4 h13)
    (cut7_8_z_us r 8 2 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_2_7_us r 4 h15)
    (cut5_8_7_us r 2 h8)
    (cut4_7_5_8s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_8_5_us r 2 h12)
    (cut2_7_z_8s r 4 h14)
    (cut2_5_z_7s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_8_z_us r 4 2 h20)
    (cut8_7_z_us r 2 8 h21)
    (cut8_5_z_us r 2 7 h22)
    (cut8_4_z_us r 2 5 h23)
    (cut8_2_z_us r 2 4 h24)

theorem seed29231 (r : Model) : Yes (asgn r) (seeds 29231) :=
  moveClause r 29231 (sparseMask 0xff018304d905db060f06c1084b08b308ef0b0b0b41322f32313259325b3277327932b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6759 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 7 5 4 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h6)
    (cut7_4_8_us r 5 h9)
    (cut7_3_8_us r 4 h13)
    (cut7_8_z_us r 8 3 h19)
    (cut5_7_z_8s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_3_7_us r 4 h15)
    (cut5_8_7_us r 3 h8)
    (cut4_7_5_8s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_8_5_us r 3 h12)
    (cut3_7_z_8s r 4 h14)
    (cut3_5_z_7s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_8_z_us r 4 3 h20)
    (cut8_7_z_us r 3 8 h21)
    (cut8_5_z_us r 3 7 h22)
    (cut8_4_z_us r 3 5 h23)
    (cut8_3_z_us r 3 4 h24)

theorem seed29232 (r : Model) : Yes (asgn r) (seeds 29232) :=
  moveClause r 29232 (sparseMask 0xff018704ea05ec060f06d00856093d09690b110b41322f32313259325b328f329132b532c532c732ed335b337d337f35e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6771 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 5 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_9_us r 7 h6)
    (cut7_4_9_us r 5 h9)
    (cut7_3_9_us r 4 h13)
    (cut7_9_z_us r 9 3 h19)
    (cut5_7_z_9s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_3_7_us r 4 h15)
    (cut5_9_7_us r 3 h8)
    (cut4_7_5_9s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_9_5_us r 3 h12)
    (cut3_7_z_9s r 4 h14)
    (cut3_5_z_7s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_9_z_us r 4 3 h20)
    (cut9_7_z_up r 3 9 h24)
    (cut9_5_z_up r 3 7 h23)
    (cut9_4_z_up r 3 5 h22)
    (cut9_3_z_up r 3 4 h21)

theorem seed29233 (r : Model) : Yes (asgn r) (seeds 29233) :=
  moveClause r 29233 (sparseMask 0xff018b060f09a909cd0b150b41322f32313259325b32a732a932b732c532c732fd335f3391339335f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6784 r) rfl
  let h14 := neg h (eq6783 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAlt r.q 7 5 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h6)
    (cut7_4_10_us r 5 h9)
    (cut7_3_10_us r 4 h13)
    (cut7_10_z_us r 10 3 h19)
    (cut5_7_z_10s r 7 h7)
    (cut5_4_7_us r 5 h10)
    (cut5_3_7_us r 4 h15)
    (cut5_10_7_us r 3 h8)
    (cut4_7_5_10s r h5)
    (cut4_5_z_7s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h12)
    (cut3_7_z_10s r 4 h14)
    (cut3_5_z_7s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h20)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed29234 (r : Model) : Yes (asgn r) (seeds 29234) :=
  moveClause r 29234 (sparseMask 0xff018305b105db060f06c10791084b086908e308ef0b5932af32c532c732dd335133533369336b33eb33ed35d135e136f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7188 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6810 r) rfl
  let h15 := neg h (eq6799 r) rfl
  let h16 := neg h (eq6798 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq730 r) rfl
  fiveTestAlt r.q 7 5 4 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_8_us r 7 h10)
    (cut7_4_8_us r 5 h14)
    (cut7_6_8_us r 4 h8)
    (cut7_8_z_us r 8 6 h18)
    (cut5_7_z_8s r 7 h11)
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_8_7_6s r h5)
    (cut4_7_5_8s r h6)
    (cut4_5_z_7s r 5 h16)
    (cut4_6_5_us r 4 h17)
    (cut4_8_5_6s r h7)
    (cut6_7_z_8s r 4 h9)
    (cut6_5_z_7s r 4 h12)
    (cut6_4_z_us r 4 5 h24)
    (cut6_8_z_us r 4 6 h19)
    (cut8_7_z_us r 6 8 h20)
    (cut8_5_z_us r 6 7 h22)
    (cut8_4_z_us r 6 5 h23)
    (cut8_6_z_us r 6 4 h21)

theorem seed29235 (r : Model) : Yes (asgn r) (seeds 29235) :=
  moveClause r 29235 (sparseMask 0xff018705b105ec060f06d0079e08560901096109690b5932af32c532c732ed33513353337d337f33f933fb35d335e936f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq7189 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6818 r) rfl
  let h15 := neg h (eq6799 r) rfl
  let h16 := neg h (eq6798 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 5 4 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_9_us r 7 h10)
    (cut7_4_9_us r 5 h14)
    (cut7_6_9_us r 4 h8)
    (cut7_9_z_us r 9 6 h18)
    (cut5_7_z_9s r 7 h11)
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_9_7_6s r h5)
    (cut4_7_5_9s r h6)
    (cut4_5_z_7s r 5 h16)
    (cut4_6_5_us r 4 h17)
    (cut4_9_5_6s r h7)
    (cut6_7_z_9s r 4 h9)
    (cut6_5_z_7s r 4 h12)
    (cut6_4_z_us r 4 5 h20)
    (cut6_9_z_us r 4 6 h19)
    (cut9_7_z_up r 6 9 h24)
    (cut9_5_z_up r 6 7 h22)
    (cut9_4_z_up r 6 5 h21)
    (cut9_6_z_up r 6 4 h23)

theorem seed29236 (r : Model) : Yes (asgn r) (seeds 29236) :=
  moveClause r 29236 (sparseMask 0xff018b05b1060f097509c709cd0b5932af32c532c732fd33513353339133933407340935d535f136fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6826 r) rfl
  let h15 := neg h (eq6799 r) rfl
  let h16 := neg h (eq6798 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 7 5 4 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h10)
    (cut7_4_10_us r 5 h14)
    (cut7_6_10_us r 4 h8)
    (cut7_10_z_us r 10 6 h18)
    (cut5_7_z_10s r 7 h11)
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_10_7_6s r h5)
    (cut4_7_5_10s r h6)
    (cut4_5_z_7s r 5 h16)
    (cut4_6_5_us r 4 h17)
    (cut4_10_5_6s r h7)
    (cut6_7_z_10s r 4 h9)
    (cut6_5_z_7s r 4 h12)
    (cut6_4_z_us r 4 5 h20)
    (cut6_10_z_us r 4 6 h19)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed29237 (r : Model) : Yes (asgn r) (seeds 29237) :=
  moveClause r 29237 (sparseMask 0xff018b05db060f06c1084808ec097d09cc09d00b6b32b332c532c732fd33573391339335e535f137ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 5 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h8)
    (cut7_4_10_us r 5 h11)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)
    (cut5_7_z_10s r 7 h9)
    (cut5_4_7_us r 5 h12)
    (cut5_8_7_us r 4 h10)
    (cut5_10_7_8s r h5)
    (cut4_7_5_10s r h6)
    (cut4_5_z_7s r 5 h13)
    (cut4_8_5_us r 4 h14)
    (cut4_10_5_8s r h7)
    (cut8_7_z_10p r 4 h17)
    (cut8_5_z_us r 4 7 h15)
    (cut8_4_z_us r 4 5 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)

theorem seed29238 (r : Model) : Yes (asgn r) (seeds 29238) :=
  moveClause r 29238 (sparseMask 0xff018305da05ec060f06c006d0084a0856087308ee08f60968096e0b7132b532c532c732dd335b3369336b35e135eb37f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7196 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 5 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_5_8_us r 7 h8)
    (cut7_4_8_us r 5 h11)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)
    (cut5_7_z_8s r 7 h9)
    (cut5_4_7_us r 5 h12)
    (cut5_9_7_us r 4 h10)
    (cut5_8_7_9s r h5)
    (cut4_7_5_8s r h7)
    (cut4_5_z_7s r 5 h13)
    (cut4_9_5_us r 4 h14)
    (cut4_8_5_9s r h6)
    (cut9_7_z_up r 4 8 h20)
    (cut9_5_z_up r 4 7 h18)
    (cut9_4_z_up r 4 5 h16)
    (cut9_8_z_up r 4 9 h22)
    (cut8_7_9_up r 8 h19)
    (cut8_5_9_up r 7 h17)
    (cut8_4_9_up r 5 h15)
    (cut8_9_z_up r 9 4 h24)

theorem seed29239 (r : Model) : Yes (asgn r) (seeds 29239) :=
  moveClause r 29239 (sparseMask 0xff018b05ec060f06d00966098109ca0b7132b532c532c732fd335b3391339335ed35f137f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 5 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_5_10_us r 7 h8)
    (cut7_4_10_us r 5 h11)
    (cut7_9_10_up r 4 h17)
    (cut7_10_z_9p r 10 h18)
    (cut5_7_z_10s r 7 h9)
    (cut5_4_7_us r 5 h12)
    (cut5_9_7_us r 4 h10)
    (cut5_10_7_9s r h5)
    (cut4_7_5_10s r h6)
    (cut4_5_z_7s r 5 h13)
    (cut4_9_5_us r 4 h14)
    (cut4_10_5_9s r h7)
    (cut9_7_z_10p r 4)
    (cut9_5_z_up r 4 7 h16)
    (cut9_4_z_up r 4 5 h15)
    (cut9_10_z_up r 4 9)
    (cut10_7_z_up r 9 10)
    (cut10_5_z_up r 9 7)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed29240 (r : Model) : Yes (asgn r) (seeds 29240) :=
  moveClause r 29240 (sparseMask 0xff018305d8060f06be0848087908ec09cc09d00b7532b732c532c732dd335f3369336b35e135f337fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7196 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 5 4 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_5_8_us r 7 h8)
    (cut7_4_8_us r 5 h11)
    (cut7_10_8_up r 4 h19)
    (cut7_8_z_10p r 8 h18)
    (cut5_7_z_8s r 7 h9)
    (cut5_4_7_us r 5 h12)
    (cut5_10_7_us r 4 h10)
    (cut5_8_7_10s r h5)
    (cut4_7_5_8s r h7)
    (cut4_5_z_7s r 5 h13)
    (cut4_10_5_us r 4 h14)
    (cut4_8_5_10s r h6)
    (cut10_7_z_up r 4 8)
    (cut10_5_z_up r 4 7)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut8_7_10_up r 8 h17)
    (cut8_5_10_up r 7 h16)
    (cut8_4_10_up r 5 h15)
    (cut8_10_z_up r 10 4 h20)

theorem seed29241 (r : Model) : Yes (asgn r) (seeds 29241) :=
  moveClause r 29241 (sparseMask 0xff0187060f090f096609ca0b7532b732c532c732ed335f337d337f35e935f537fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7200 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 5 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_5_9_us r 7 h8)
    (cut7_4_9_us r 5 h11)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)
    (cut5_7_z_9s r 7 h9)
    (cut5_4_7_us r 5 h12)
    (cut5_10_7_us r 4 h10)
    (cut5_9_7_10s r h5)
    (cut4_7_5_9s r h7)
    (cut4_5_z_7s r 5 h13)
    (cut4_10_5_us r 4 h14)
    (cut4_9_5_10s r h6)
    (cut10_7_z_up r 4 9)
    (cut10_5_z_up r 4 7)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut9_7_10_up r 9)
    (cut9_5_10_up r 7)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)

theorem seed29242 (r : Model) : Yes (asgn r) (seeds 29242) :=
  moveClause r 29242 (sparseMask 0x3d015d018301ab04d90791084b08b308ef0ac10b0b307f30853129313131353179325d325f3277327933dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 7 6 0 3 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h5)
    (cut7_0_8_us r 6 h13)
    (cut7_3_8_us r 0 h9)
    (cut7_8_z_us r 8 3 h19)
    (cut6_7_z_8s r 7 h6)
    (cut6_0_7_us r 6 h15)
    (cut6_3_7_us r 0 h11)
    (cut6_8_7_us r 3 h7)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut0_3_6_us r 0 h18)
    (cut0_8_6_us r 3 h14)
    (cut3_7_z_8s r 0 h10)
    (cut3_6_z_7s r 0 h12)
    (cut3_0_z_6s r 0 h17)
    (cut3_8_z_us r 0 3 h20)
    (cut8_7_z_us r 3 8 h21)
    (cut8_6_z_us r 3 7 h22)
    (cut8_0_z_us r 3 6 h24)
    (cut8_3_z_us r 3 0 h23)

theorem seed29243 (r : Model) : Yes (asgn r) (seeds 29243) :=
  moveClause r 29243 (sparseMask 0x3d015d018301ab05db0791084b08c508ef0b230b6b30bb30bd312931313135317932c932cb32db32dd33dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAdj r.q 7 6 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h5)
    (cut7_0_8_us r 6 h13)
    (cut7_4_8_us r 0 h9)
    (cut7_8_z_us r 8 4 h19)
    (cut6_7_z_8s r 7 h6)
    (cut6_0_7_us r 6 h15)
    (cut6_4_7_us r 0 h11)
    (cut6_8_7_us r 4 h7)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut0_4_6_us r 0 h18)
    (cut0_8_6_us r 4 h14)
    (cut4_7_z_8s r 0 h10)
    (cut4_6_z_7s r 0 h12)
    (cut4_0_z_6s r 0 h17)
    (cut4_8_z_us r 0 4 h20)
    (cut8_7_z_us r 4 8 h21)
    (cut8_6_z_us r 4 7 h22)
    (cut8_0_z_us r 4 6 h24)
    (cut8_4_z_us r 4 0 h23)

theorem seed29244 (r : Model) : Yes (asgn r) (seeds 29244) :=
  moveClause r 29244 (sparseMask 0x15d018301ab01e502c30791084b087d08ef0a4f0c4d307b30813129313131373169316d3171317931b333df33eb33ed361d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7226 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6508 r) rfl
  let h18 := neg h (eq6505 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 7 6 1 0 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_1_8_us r 6 h9)
    (cut7_0_8_us r 1 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_1_7_us r 6 h12)
    (cut6_0_7_us r 1 h15)
    (cut6_8_7_us r 0 h8)
    (cut1_7_6_8s r h5)
    (cut1_6_z_7s r 6 h13)
    (cut1_0_6_us r 1 h17)
    (cut1_8_6_us r 0 h14)
    (cut0_7_z_8s r 1 h11)
    (cut0_6_z_7s r 1 h16)
    (cut0_1_z_6s r 1 h18)
    (cut0_8_z_us r 1 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_1_z_us r 0 6 h23)
    (cut8_0_z_us r 0 1 h24)

theorem seed29245 (r : Model) : Yes (asgn r) (seeds 29245) :=
  moveClause r 29245 (sparseMask 0x8f018301ab03d106ed0791084b087d08ef09d10c4d307d3083312931313139316b316f3171317931b533df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6509 r) rfl
  let h18 := neg h (eq6506 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 6 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h9)
    (cut7_0_8_us r 2 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_2_7_us r 6 h12)
    (cut6_0_7_us r 2 h15)
    (cut6_8_7_us r 0 h8)
    (cut2_7_6_8s r h5)
    (cut2_6_z_7s r 6 h13)
    (cut2_0_6_us r 2 h17)
    (cut2_8_6_us r 0 h14)
    (cut0_7_z_8s r 2 h11)
    (cut0_6_z_7s r 2 h16)
    (cut0_2_z_6s r 2 h18)
    (cut0_8_z_us r 2 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_2_z_us r 0 6 h23)
    (cut8_0_z_us r 0 2 h24)

theorem seed29246 (r : Model) : Yes (asgn r) (seeds 29246) :=
  moveClause r 29246 (sparseMask 0x15d018301ab02f903d10791084b087d08ef09d10c4d307d3083312931313139316b316f3171317931b533df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6509 r) rfl
  let h18 := neg h (eq6506 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 7 6 2 0 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h9)
    (cut7_0_8_us r 2 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_2_7_us r 6 h12)
    (cut6_0_7_us r 2 h15)
    (cut6_8_7_us r 0 h8)
    (cut2_7_6_8s r h5)
    (cut2_6_z_7s r 6 h13)
    (cut2_0_6_us r 2 h17)
    (cut2_8_6_us r 0 h14)
    (cut0_7_z_8s r 2 h11)
    (cut0_6_z_7s r 2 h16)
    (cut0_2_z_6s r 2 h18)
    (cut0_8_z_us r 2 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_2_z_us r 0 6 h23)
    (cut8_0_z_us r 0 2 h24)

theorem seed29247 (r : Model) : Yes (asgn r) (seeds 29247) :=
  moveClause r 29247 (sparseMask 0x8f018303d104d906ed0791084b08b308ef0a6d0b0b311331173139316b316f31b5325d325f3277327933df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 7 6 2 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h13)
    (cut7_3_8_us r 2 h9)
    (cut7_8_z_us r 8 3 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_2_7_us r 6 h14)
    (cut6_3_7_us r 2 h11)
    (cut6_8_7_us r 3 h8)
    (cut2_7_6_8s r h5)
    (cut2_6_z_7s r 6 h15)
    (cut2_3_6_us r 2 h18)
    (cut2_8_6_us r 3 h16)
    (cut3_7_z_8s r 2 h10)
    (cut3_6_z_7s r 2 h12)
    (cut3_2_z_6s r 2 h17)
    (cut3_8_z_us r 2 3 h20)
    (cut8_7_z_us r 3 8 h21)
    (cut8_6_z_us r 3 7 h22)
    (cut8_2_z_us r 3 6 h24)
    (cut8_3_z_us r 3 2 h23)

theorem seed29248 (r : Model) : Yes (asgn r) (seeds 29248) :=
  moveClause r 29248 (sparseMask 0x8f018b06ed09a909cd0a6d0b1531133117314d316b316f3221325d325f32a732a933e7340734093691) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAlt r.q 7 6 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h6)
    (cut7_2_10_us r 6 h13)
    (cut7_3_10_us r 2 h9)
    (cut7_10_z_us r 10 3 h19)
    (cut6_7_z_10s r 7 h7)
    (cut6_2_7_us r 6 h14)
    (cut6_3_7_us r 2 h11)
    (cut6_10_7_us r 3 h8)
    (cut2_7_6_10s r h5)
    (cut2_6_z_7s r 6 h15)
    (cut2_3_6_us r 2 h18)
    (cut2_10_6_us r 3 h16)
    (cut3_7_z_10s r 2 h10)
    (cut3_6_z_7s r 2 h12)
    (cut3_2_z_6s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut10_7_z_up r 3 10)
    (cut10_6_z_up r 3 7)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)

theorem seed29249 (r : Model) : Yes (asgn r) (seeds 29249) :=
  moveClause r 29249 (sparseMask 0x8f018303d105db06ed0791084b08c508ef0a7d0b6b311b311f3139316b316f31b532c932cb32db32dd33df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 7 6 2 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h13)
    (cut7_4_8_us r 2 h9)
    (cut7_8_z_us r 8 4 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_2_7_us r 6 h14)
    (cut6_4_7_us r 2 h11)
    (cut6_8_7_us r 4 h8)
    (cut2_7_6_8s r h5)
    (cut2_6_z_7s r 6 h15)
    (cut2_4_6_us r 2 h18)
    (cut2_8_6_us r 4 h16)
    (cut4_7_z_8s r 2 h10)
    (cut4_6_z_7s r 2 h12)
    (cut4_2_z_6s r 2 h17)
    (cut4_8_z_us r 2 4 h20)
    (cut8_7_z_us r 4 8 h21)
    (cut8_6_z_us r 4 7 h22)
    (cut8_2_z_us r 4 6 h24)
    (cut8_4_z_us r 4 2 h23)

theorem seed29250 (r : Model) : Yes (asgn r) (seeds 29250) :=
  moveClause r 29250 (sparseMask 0x8f018303d106c106ed0791084b086508d508ef0a8b31233127316b316f31b5335133533369336b33df33eb33ed354d366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq7122 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 7 6 2 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h7)
    (cut7_2_8_us r 6 h14)
    (cut7_5_8_us r 2 h10)
    (cut7_8_z_us r 8 5 h19)
    (cut6_7_z_8s r 7 h8)
    (cut6_2_7_us r 6 h15)
    (cut6_5_7_us r 2 h12)
    (cut6_8_7_us r 5 h9)
    (cut2_7_6_8s r h5)
    (cut2_6_z_7s r 6 h16)
    (cut2_5_6_us r 2 h18)
    (cut2_8_6_5s r h6)
    (cut5_7_z_8s r 2 h11)
    (cut5_6_z_7s r 2 h13)
    (cut5_2_z_6s r 2 h17)
    (cut5_8_z_us r 2 5 h20)
    (cut8_7_z_us r 5 8 h21)
    (cut8_6_z_us r 5 7 h22)
    (cut8_2_z_us r 5 6 h24)
    (cut8_5_z_us r 5 2 h23)

theorem seed29251 (r : Model) : Yes (asgn r) (seeds 29251) :=
  moveClause r 29251 (sparseMask 0xc9018301ab04d906ed0791084b087d08ef09e90c4d307f30853129313131713179324b325d325f327933df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 6 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h9)
    (cut7_0_8_us r 3 h13)
    (cut7_8_z_us r 8 0 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_3_7_us r 6 h10)
    (cut6_0_7_us r 3 h15)
    (cut6_8_7_us r 0 h8)
    (cut3_7_6_8s r h5)
    (cut3_6_z_7s r 6 h11)
    (cut3_0_6_us r 3 h17)
    (cut3_8_6_us r 0 h12)
    (cut0_7_z_8s r 3 h14)
    (cut0_6_z_7s r 3 h16)
    (cut0_3_z_6s r 3 h18)
    (cut0_8_z_us r 3 0 h20)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_3_z_us r 0 6 h23)
    (cut8_0_z_us r 0 3 h24)

theorem seed29252 (r : Model) : Yes (asgn r) (seeds 29252) :=
  moveClause r 29252 (sparseMask 0xc9018b06ed098509cd09e90ccb307f3085312931313185318d324f325d325f32a933e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1220 r) rfl
  fiveTestAlt r.q 7 6 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h9)
    (cut7_0_10_us r 3 h13)
    (cut7_10_z_us r 10 0 h19)
    (cut6_7_z_10s r 7 h7)
    (cut6_3_7_us r 6 h10)
    (cut6_0_7_us r 3 h15)
    (cut6_10_7_us r 0 h8)
    (cut3_7_6_10s r h5)
    (cut3_6_z_7s r 6 h11)
    (cut3_0_6_us r 3 h17)
    (cut3_10_6_us r 0 h12)
    (cut0_7_z_10s r 3 h14)
    (cut0_6_z_7s r 3 h16)
    (cut0_3_z_6s r 3 h18)
    (cut0_10_z_us r 3 0 h20)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)

theorem seed29253 (r : Model) : Yes (asgn r) (seeds 29253) :=
  moveClause r 29253 (sparseMask 0xc9018302c304d906ed0791084b088f08ef0a410ac3311131153169316d31af31b3324b325d325f327933df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 7 6 3 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h9)
    (cut7_1_8_us r 3 h13)
    (cut7_8_z_us r 8 1 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_3_7_us r 6 h10)
    (cut6_1_7_us r 3 h15)
    (cut6_8_7_us r 1 h8)
    (cut3_7_6_8s r h5)
    (cut3_6_z_7s r 6 h11)
    (cut3_1_6_us r 3 h17)
    (cut3_8_6_us r 1 h12)
    (cut1_7_z_8s r 3 h14)
    (cut1_6_z_7s r 3 h16)
    (cut1_3_z_6s r 3 h18)
    (cut1_8_z_us r 3 1 h20)
    (cut8_7_z_us r 1 8 h21)
    (cut8_6_z_us r 1 7 h22)
    (cut8_3_z_us r 1 6 h23)
    (cut8_1_z_us r 1 3 h24)

theorem seed29254 (r : Model) : Yes (asgn r) (seeds 29254) :=
  moveClause r 29254 (sparseMask 0xc9018b06ed099109cd0a4d0ac3311131153169316d321b321f324f325d325f32a933e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6713 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 7 6 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h9)
    (cut7_1_10_us r 3 h13)
    (cut7_10_z_us r 10 1 h19)
    (cut6_7_z_10s r 7 h7)
    (cut6_3_7_us r 6 h10)
    (cut6_1_7_us r 3 h15)
    (cut6_10_7_us r 1 h8)
    (cut3_7_6_10s r h5)
    (cut3_6_z_7s r 6 h11)
    (cut3_1_6_us r 3 h17)
    (cut3_10_6_us r 1 h12)
    (cut1_7_z_10s r 3 h14)
    (cut1_6_z_7s r 3 h16)
    (cut1_3_z_6s r 3 h18)
    (cut1_10_z_us r 3 1 h20)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed29255 (r : Model) : Yes (asgn r) (seeds 29255) :=
  moveClause r 29255 (sparseMask 0xc9018304d905db06ed0791084b08c508ef0adf0b6b32413243324b325d325f327932c932cb32db32dd33df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6737 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 7 6 3 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h13)
    (cut7_4_8_us r 3 h9)
    (cut7_8_z_us r 8 4 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_3_7_us r 6 h14)
    (cut6_4_7_us r 3 h11)
    (cut6_8_7_us r 4 h8)
    (cut3_7_6_8s r h5)
    (cut3_6_z_7s r 6 h15)
    (cut3_4_6_us r 3 h18)
    (cut3_8_6_us r 4 h16)
    (cut4_7_z_8s r 3 h10)
    (cut4_6_z_7s r 3 h12)
    (cut4_3_z_6s r 3 h17)
    (cut4_8_z_us r 3 4 h20)
    (cut8_7_z_us r 4 8 h21)
    (cut8_6_z_us r 4 7 h22)
    (cut8_3_z_us r 4 6 h24)
    (cut8_4_z_us r 4 3 h23)

theorem seed29256 (r : Model) : Yes (asgn r) (seeds 29256) :=
  moveClause r 29256 (sparseMask 0xc9018704ea05ec06ed079e0856094b09690adf0b7132413243324d325d325f329132c932cb32eb32ed33e333f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6738 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 6 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_9_us r 7 h6)
    (cut7_3_9_us r 6 h13)
    (cut7_4_9_us r 3 h9)
    (cut7_9_z_us r 9 4 h19)
    (cut6_7_z_9s r 7 h7)
    (cut6_3_7_us r 6 h14)
    (cut6_4_7_us r 3 h11)
    (cut6_9_7_us r 4 h8)
    (cut3_7_6_9s r h5)
    (cut3_6_z_7s r 6 h15)
    (cut3_4_6_us r 3 h18)
    (cut3_9_6_us r 4 h16)
    (cut4_7_z_9s r 3 h10)
    (cut4_6_z_7s r 3 h12)
    (cut4_3_z_6s r 3 h17)
    (cut4_9_z_us r 3 4 h20)
    (cut9_7_z_up r 4 9 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut9_3_z_up r 4 6 h21)
    (cut9_4_z_up r 4 3 h22)

theorem seed29257 (r : Model) : Yes (asgn r) (seeds 29257) :=
  moveClause r 29257 (sparseMask 0xc9018304d906c106ed0791084b086508d508ef0aed32453247325d325f3279335133533369336b33df33eb33ed359936ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7160 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6760 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 7 6 3 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h7)
    (cut7_3_8_us r 6 h14)
    (cut7_5_8_us r 3 h10)
    (cut7_8_z_us r 8 5 h19)
    (cut6_7_z_8s r 7 h8)
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_8_7_us r 5 h9)
    (cut3_7_6_8s r h5)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_8_6_5s r h6)
    (cut5_7_z_8s r 3 h11)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_8_z_us r 3 5 h20)
    (cut8_7_z_us r 5 8 h21)
    (cut8_6_z_us r 5 7 h22)
    (cut8_3_z_us r 5 6 h24)
    (cut8_5_z_us r 5 3 h23)

theorem seed29258 (r : Model) : Yes (asgn r) (seeds 29258) :=
  moveClause r 29258 (sparseMask 0xc9018704ea06d006ed079e085608fd095709690aed32453247325d325f329133513353337d337f33e333f933fb359b36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7161 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 6 3 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_9_us r 7 h7)
    (cut7_3_9_us r 6 h14)
    (cut7_5_9_us r 3 h10)
    (cut7_9_z_us r 9 5 h19)
    (cut6_7_z_9s r 7 h8)
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_9_7_us r 5 h9)
    (cut3_7_6_9s r h5)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_9_6_5s r h6)
    (cut5_7_z_9s r 3 h11)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_9_z_us r 3 5 h20)
    (cut9_7_z_up r 5 9 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut9_3_z_up r 5 6 h21)
    (cut9_5_z_up r 5 3 h22)

theorem seed29259 (r : Model) : Yes (asgn r) (seeds 29259) :=
  moveClause r 29259 (sparseMask 0xc9018b06ed097109bf09cd0aed32453247325d325f32a9335133533391339333e734073409359d36c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1249 r) rfl
  fiveTestAlt r.q 7 6 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h7)
    (cut7_3_10_us r 6 h14)
    (cut7_5_10_us r 3 h10)
    (cut7_10_z_us r 10 5 h19)
    (cut6_7_z_10s r 7 h8)
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_10_7_us r 5 h9)
    (cut3_7_6_10s r h5)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_10_6_5s r h6)
    (cut5_7_z_10s r 3 h11)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_10_z_us r 3 5 h20)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed29260 (r : Model) : Yes (asgn r) (seeds 29260) :=
  moveClause r 29260 (sparseMask 0xc9018304d804ea06ed0790079e084a0856087308e208ee08f60968096e0b11324d325d325f327933e333eb33ed36ad36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7298 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 6 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_6_8_us r 7 h7)
    (cut7_3_8_us r 6 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)
    (cut6_7_z_8s r 7 h8)
    (cut6_3_7_us r 6 h11)
    (cut6_9_7_us r 3 h9)
    (cut6_8_7_9p r h20)
    (cut3_7_6_8s r h6)
    (cut3_6_z_7s r 6 h12)
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut9_7_z_up r 3 8 h19)
    (cut9_6_z_up r 3 7 h17)
    (cut9_3_z_up r 3 6 h15)
    (cut9_8_z_up r 3 9 h22)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut8_3_9_up r 6 h14)
    (cut8_9_z_up r 9 3 h24)

theorem seed29261 (r : Model) : Yes (asgn r) (seeds 29261) :=
  moveClause r 29261 (sparseMask 0xc9018304d606ed078e0848087908e008ec09cc09d00b15324f325d325f327933e733eb33ed36ad36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7298 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1137 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 6 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_6_8_us r 7 h7)
    (cut7_3_8_us r 6 h10)
    (cut7_10_8_up r 3 h19)
    (cut7_8_z_10p r 8 h18)
    (cut6_7_z_8s r 7 h8)
    (cut6_3_7_us r 6 h11)
    (cut6_10_7_us r 3 h9)
    (cut6_8_7_10p r h17)
    (cut3_7_6_8s r h6)
    (cut3_6_z_7s r 6 h12)
    (cut3_10_6_us r 3 h13)
    (cut3_8_6_10s r h5)
    (cut10_7_z_up r 3 8)
    (cut10_6_z_up r 3 7)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_7_10_up r 8 h16)
    (cut8_6_10_up r 7 h15)
    (cut8_3_10_up r 6 h14)
    (cut8_10_z_up r 10 3 h20)

theorem seed29262 (r : Model) : Yes (asgn r) (seeds 29262) :=
  moveClause r 29262 (sparseMask 0xc9018706ed090f095e096609ca0b15324f325d325f329133e733f933fb36bb36cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7305 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 6 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_6_9_us r 7 h7)
    (cut7_3_9_us r 6 h10)
    (cut7_10_9_up r 3 h16)
    (cut7_9_z_10p r 9 h15)
    (cut6_7_z_9s r 7 h8)
    (cut6_3_7_us r 6 h11)
    (cut6_10_7_us r 3 h9)
    (cut6_9_7_10p r h14)
    (cut3_7_6_9s r h6)
    (cut3_6_z_7s r 6 h12)
    (cut3_10_6_us r 3 h13)
    (cut3_9_6_10s r h5)
    (cut10_7_z_up r 3 9)
    (cut10_6_z_up r 3 7)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed29263 (r : Model) : Yes (asgn r) (seeds 29263) :=
  moveClause r 29263 (sparseMask 0x103018701c005ec06ed079e08560913096909fd0c8d30bb30bd31293131317b318332c132c932cb32ed33e333f933fb36e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6538 r) rfl
  let h18 := neg h (eq6537 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 6 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_9_us r 7 h6)
    (cut7_4_9_us r 6 h9)
    (cut7_0_9_us r 4 h13)
    (cut7_9_z_us r 9 0 h19)
    (cut6_7_z_9s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut6_0_7_us r 4 h15)
    (cut6_9_7_us r 0 h8)
    (cut4_7_6_9s r h5)
    (cut4_6_z_7s r 6 h11)
    (cut4_0_6_us r 4 h17)
    (cut4_9_6_us r 0 h12)
    (cut0_7_z_9s r 4 h14)
    (cut0_6_z_7s r 4 h16)
    (cut0_4_z_6s r 4 h18)
    (cut0_9_z_us r 4 0 h20)
    (cut9_7_z_up r 0 9 h24)
    (cut9_6_z_up r 0 7 h23)
    (cut9_4_z_up r 0 6 h22)
    (cut9_0_z_up r 0 4 h21)

theorem seed29264 (r : Model) : Yes (asgn r) (seeds 29264) :=
  moveClause r 29264 (sparseMask 0x103018302c305db06ed0791084b088f08ef0a410b253119311d3169316d31af31b332bf32c932cb32dd33df33eb33ed36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 7 6 4 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_4_8_us r 6 h9)
    (cut7_1_8_us r 4 h13)
    (cut7_8_z_us r 8 1 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut6_1_7_us r 4 h15)
    (cut6_8_7_us r 1 h8)
    (cut4_7_6_8s r h5)
    (cut4_6_z_7s r 6 h11)
    (cut4_1_6_us r 4 h17)
    (cut4_8_6_us r 1 h12)
    (cut1_7_z_8s r 4 h14)
    (cut1_6_z_7s r 4 h16)
    (cut1_4_z_6s r 4 h18)
    (cut1_8_z_us r 4 1 h20)
    (cut8_7_z_us r 1 8 h21)
    (cut8_6_z_us r 1 7 h22)
    (cut8_4_z_us r 1 6 h23)
    (cut8_1_z_us r 1 4 h24)

theorem seed29265 (r : Model) : Yes (asgn r) (seeds 29265) :=
  moveClause r 29265 (sparseMask 0x103018703e205ec06ed079e0856092f09690aaf0b33311b311f316b316f31e931ed32c132c932cb32ed33e333f933fb36e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6688 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 7 6 4 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_9_us r 7 h6)
    (cut7_4_9_us r 6 h9)
    (cut7_2_9_us r 4 h13)
    (cut7_9_z_us r 9 2 h19)
    (cut6_7_z_9s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut6_2_7_us r 4 h15)
    (cut6_9_7_us r 2 h8)
    (cut4_7_6_9s r h5)
    (cut4_6_z_7s r 6 h11)
    (cut4_2_6_us r 4 h17)
    (cut4_9_6_us r 2 h12)
    (cut2_7_z_9s r 4 h14)
    (cut2_6_z_7s r 4 h16)
    (cut2_4_z_6s r 4 h18)
    (cut2_9_z_us r 4 2 h20)
    (cut9_7_z_up r 2 9 h24)
    (cut9_6_z_up r 2 7 h23)
    (cut9_4_z_up r 2 6 h22)
    (cut9_2_z_up r 2 4 h21)

theorem seed29266 (r : Model) : Yes (asgn r) (seeds 29266) :=
  moveClause r 29266 (sparseMask 0x103018304d905db06ed0791084b08b308ef0b0b0b4132413243325d325f3277327932bf32c932cb32dd33df33eb33ed36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6759 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 7 6 4 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_4_8_us r 6 h9)
    (cut7_3_8_us r 4 h13)
    (cut7_8_z_us r 8 3 h19)
    (cut6_7_z_8s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut6_3_7_us r 4 h15)
    (cut6_8_7_us r 3 h8)
    (cut4_7_6_8s r h5)
    (cut4_6_z_7s r 6 h11)
    (cut4_3_6_us r 4 h17)
    (cut4_8_6_us r 3 h12)
    (cut3_7_z_8s r 4 h14)
    (cut3_6_z_7s r 4 h16)
    (cut3_4_z_6s r 4 h18)
    (cut3_8_z_us r 4 3 h20)
    (cut8_7_z_us r 3 8 h21)
    (cut8_6_z_us r 3 7 h22)
    (cut8_4_z_us r 3 6 h23)
    (cut8_3_z_us r 3 4 h24)

theorem seed29267 (r : Model) : Yes (asgn r) (seeds 29267) :=
  moveClause r 29267 (sparseMask 0x103018b05db06ed0791084808ec097d09c609cc09d00b6b32bf32c932cb32fd33df3407340936e136f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 6 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h7)
    (cut7_4_10_us r 6 h10)
    (cut7_8_10_up r 4 h17)
    (cut7_10_z_8p r 10 h19)
    (cut6_7_z_10s r 7 h8)
    (cut6_4_7_us r 6 h11)
    (cut6_8_7_us r 4 h9)
    (cut6_10_7_8p r h18)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h12)
    (cut4_8_6_us r 4 h13)
    (cut4_10_6_8s r h6)
    (cut8_7_z_10p r 4 h16)
    (cut8_6_z_us r 4 7 h14)
    (cut8_4_z_us r 4 6 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed29268 (r : Model) : Yes (asgn r) (seeds 29268) :=
  moveClause r 29268 (sparseMask 0x15d018b050f05db0791084808ec097d09c609cc09d00b6b32bf32c932cb32fd33df3407340936e136f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 7 6 4 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h7)
    (cut7_4_10_us r 6 h10)
    (cut7_8_10_up r 4 h17)
    (cut7_10_z_8p r 10 h19)
    (cut6_7_z_10s r 7 h8)
    (cut6_4_7_us r 6 h11)
    (cut6_8_7_us r 4 h9)
    (cut6_10_7_8p r h18)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h12)
    (cut4_8_6_us r 4 h13)
    (cut4_10_6_8s r h6)
    (cut8_7_z_10p r 4 h16)
    (cut8_6_z_us r 4 7 h14)
    (cut8_4_z_us r 4 6 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed29269 (r : Model) : Yes (asgn r) (seeds 29269) :=
  moveClause r 29269 (sparseMask 0x103018305da05ec06ed0790079e084a0856087308e208ee08f60968096e0b7132c132c932cb32dd33e333eb33ed36dd36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7322 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 6 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_6_8_us r 7 h7)
    (cut7_4_8_us r 6 h10)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)
    (cut6_7_z_8s r 7 h8)
    (cut6_4_7_us r 6 h11)
    (cut6_9_7_us r 4 h9)
    (cut6_8_7_9p r h20)
    (cut4_7_6_8s r h6)
    (cut4_6_z_7s r 6 h12)
    (cut4_9_6_us r 4 h13)
    (cut4_8_6_9s r h5)
    (cut9_7_z_up r 4 8 h19)
    (cut9_6_z_up r 4 7 h17)
    (cut9_4_z_up r 4 6 h15)
    (cut9_8_z_up r 4 9 h22)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut8_4_9_up r 6 h14)
    (cut8_9_z_up r 9 4 h24)

theorem seed29270 (r : Model) : Yes (asgn r) (seeds 29270) :=
  moveClause r 29270 (sparseMask 0x15d018b050f05ec079e0966098109c409ca0b7132c132c932cb32fd33e33407340936eb36f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 7 6 4 9 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_10_us r 7 h7)
    (cut7_4_10_us r 6 h10)
    (cut7_9_10_up r 4 h16)
    (cut7_10_z_9p r 10 h18)
    (cut6_7_z_10s r 7 h8)
    (cut6_4_7_us r 6 h11)
    (cut6_9_7_us r 4 h9)
    (cut6_10_7_9p r h17)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h12)
    (cut4_9_6_us r 4 h13)
    (cut4_10_6_9s r h6)
    (cut9_7_z_10p r 4)
    (cut9_6_z_up r 4 7 h15)
    (cut9_4_z_up r 4 6 h14)
    (cut9_10_z_up r 4 9)
    (cut10_7_z_up r 9 10)
    (cut10_6_z_up r 9 7)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed29271 (r : Model) : Yes (asgn r) (seeds 29271) :=
  moveClause r 29271 (sparseMask 0x330131018301ab06c106ed0791084b08ef0c4d30df30e730f531313179333f3345335133533355336b33df33eb33ed36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6870 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6859 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6596 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 7 6 5 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h6)
    (cut7_5_8_us r 6 h9)
    (cut7_0_8_us r 5 h15)
    (cut7_8_z_us r 8 0 h20)
    (cut6_7_z_8s r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_0_7_us r 5 h16)
    (cut6_8_7_us r 0 h8)
    (cut5_7_6_8s r h5)
    (cut5_6_z_7s r 6 h12)
    (cut5_0_6_us r 5 h18)
    (cut5_8_6_us r 0 h13)
    (cut0_7_5_8s r h10)
    (cut0_6_5_7s r h14)
    (cut0_5_z_6s r 5 h19)
    (cut0_8_5_us r 0 h17)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_5_z_us r 0 6 h23)
    (cut8_0_z_us r 0 5 h24)

theorem seed29272 (r : Model) : Yes (asgn r) (seeds 29272) :=
  moveClause r 29272 (sparseMask 0x1310183040104d906c106ed0791084b08ef0b0b323732453247325f3279334533513353336b33df33eb33ed35a335b136fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7172 r) rfl
  let h7 := neg h (eq7165 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6862 r) rfl
  let h15 := neg h (eq6760 r) rfl
  let h16 := neg h (eq6747 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq6727 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAlt r.q 7 6 5 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_6_8_us r 7 h8)
    (cut7_5_8_us r 6 h11)
    (cut7_3_8_us r 5 h15)
    (cut7_8_z_us r 8 3 h20)
    (cut6_7_z_8s r 7 h9)
    (cut6_5_7_us r 6 h12)
    (cut6_3_7_us r 5 h16)
    (cut6_8_7_us r 3 h10)
    (cut5_7_6_8s r h5)
    (cut5_6_z_7s r 6 h13)
    (cut5_3_6_us r 5 h17)
    (cut5_8_6_us r 3 h14)
    (cut3_7_5_8s r h6)
    (cut3_6_5_7s r h7)
    (cut3_5_z_6s r 5 h18)
    (cut3_8_5_us r 3 h19)
    (cut8_7_z_us r 3 8 h21)
    (cut8_6_z_us r 3 7 h22)
    (cut8_5_z_us r 3 6 h23)
    (cut8_3_z_us r 3 5 h24)

theorem seed29273 (r : Model) : Yes (asgn r) (seeds 29273) :=
  moveClause r 29273 (sparseMask 0x131018706ed090f095e0966097109ca334d33513353337f33e733f933fb3703370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7341 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 7 6 5 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut7_6_9_us r 7 h7)
    (cut7_5_9_us r 6 h10)
    (cut7_10_9_up r 5 h16)
    (cut7_9_z_10p r 9 h15)
    (cut6_7_z_9s r 7 h8)
    (cut6_5_7_us r 6 h11)
    (cut6_10_7_us r 5 h9)
    (cut6_9_7_10p r h14)
    (cut5_7_6_9s r h6)
    (cut5_6_z_7s r 6 h12)
    (cut5_10_6_us r 5 h13)
    (cut5_9_6_10s r h5)
    (cut10_7_z_up r 5 9)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)

theorem seed29274 (r : Model) : Yes (asgn r) (seeds 29274) :=
  moveClause r 29274 (sparseMask 0x4b018702ae02c302d405db05ec084a0856086d08ee08f6094b0969096e0a0d0b7131753197319b31bb32cd32eb32ed3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 7 8 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_9_up r 7 h22)
    (cut7_1_9_8p r h17)
    (cut7_4_9_us r 1 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut8_7_z_9p r 7 h20)
    (cut8_1_z_us r 7 8 h16)
    (cut8_4_z_us r 7 1 h15)
    (cut8_9_z_up r 7 4 h24)
    (cut1_7_8_9s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut1_4_8_us r 1 h11)
    (cut1_9_8_us r 4 h9)
    (cut4_7_z_9s r 1 h7)
    (cut4_8_z_7s r 1 h8)
    (cut4_1_z_8s r 1 h10)
    (cut4_9_z_us r 1 4 h14)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut9_1_z_up r 4 8 h18)
    (cut9_4_z_up r 4 1 h19)

theorem seed29275 (r : Model) : Yes (asgn r) (seeds 29275) :=
  moveClause r 29275 (sparseMask 0x4b018b02ac02c305db0848086d08ec09b509cd09d00a0d0b7531753197319b31c332cd32fb32fd382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h19)
    (cut7_1_10_8p r h17)
    (cut7_4_10_us r 1 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut8_7_z_10p r 7 h18)
    (cut8_1_z_us r 7 8 h16)
    (cut8_4_z_us r 7 1 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut1_4_8_us r 1 h11)
    (cut1_10_8_us r 4 h9)
    (cut4_7_z_10s r 1 h7)
    (cut4_8_z_7s r 1 h8)
    (cut4_1_z_8s r 1 h10)
    (cut4_10_z_us r 1 4 h14)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)

theorem seed29276 (r : Model) : Yes (asgn r) (seeds 29276) :=
  moveClause r 29276 (sparseMask 0x4b018b02ac02c307910848086d08ec097509c709cd09d00a2b317531a731ab33df340734093621382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7228 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h19)
    (cut7_1_10_8p r h17)
    (cut7_6_10_us r 1 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut8_7_z_10p r 7 h18)
    (cut8_1_z_us r 7 8 h16)
    (cut8_6_z_us r 7 1 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut1_6_8_us r 1 h11)
    (cut1_10_8_6s r h6)
    (cut6_7_z_10s r 1 h8)
    (cut6_8_z_7s r 1 h9)
    (cut6_1_z_8s r 1 h10)
    (cut6_10_z_us r 1 6 h14)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)

theorem seed29277 (r : Model) : Yes (asgn r) (seeds 29277) :=
  moveClause r 29277 (sparseMask 0x97018701ab01c003bc03d103e2084a0856086d08ee08f609130969096e09d10c8d3095309b31733177317b318331bd383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6666 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6633 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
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
  fiveTestAlt r.q 7 8 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_9_up r 7 h22)
    (cut7_2_9_8p r h18)
    (cut7_0_9_us r 2 h7)
    (cut7_9_z_us r 9 0 h13)
    (cut8_7_z_9p r 7 h20)
    (cut8_2_z_us r 7 8 h15)
    (cut8_0_z_us r 7 2 h16)
    (cut8_9_z_up r 7 0 h24)
    (cut2_7_8_9s r h5)
    (cut2_8_z_7s r 8 h9)
    (cut2_0_8_us r 2 h11)
    (cut2_9_8_us r 0 h6)
    (cut0_7_z_9s r 2 h8)
    (cut0_8_z_7s r 2 h10)
    (cut0_2_z_8s r 2 h12)
    (cut0_9_z_us r 2 0 h14)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_2_z_up r 0 8 h19)
    (cut9_0_z_up r 0 2 h17)

theorem seed29278 (r : Model) : Yes (asgn r) (seeds 29278) :=
  moveClause r 29278 (sparseMask 0x97018703bc03d103e205db05ec084a0856086d08ee08f6094b0969096e0a7d0b7131773199319d31bd32cd32eb32ed383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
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
  fiveTestAlt r.q 7 8 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_9_up r 7 h22)
    (cut7_2_9_8p r h17)
    (cut7_4_9_us r 2 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut8_7_z_9p r 7 h20)
    (cut8_2_z_us r 7 8 h16)
    (cut8_4_z_us r 7 2 h15)
    (cut8_9_z_up r 7 4 h24)
    (cut2_7_8_9s r h5)
    (cut2_8_z_7s r 8 h12)
    (cut2_4_8_us r 2 h11)
    (cut2_9_8_us r 4 h9)
    (cut4_7_z_9s r 2 h7)
    (cut4_8_z_7s r 2 h8)
    (cut4_2_z_8s r 2 h10)
    (cut4_9_z_us r 2 4 h14)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut9_2_z_up r 4 8 h18)
    (cut9_4_z_up r 4 2 h19)

theorem seed29279 (r : Model) : Yes (asgn r) (seeds 29279) :=
  moveClause r 29279 (sparseMask 0x97018b03ba03d105db0848086d08ec09b509cd09d00a7d0b7531773199319d31c532cd32fb32fd3853) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 7 8 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_8_10_up r 7 h19)
    (cut7_2_10_8p r h17)
    (cut7_4_10_us r 2 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut8_7_z_10p r 7 h18)
    (cut8_2_z_us r 7 8 h16)
    (cut8_4_z_us r 7 2 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut2_7_8_10s r h5)
    (cut2_8_z_7s r 8 h12)
    (cut2_4_8_us r 2 h11)
    (cut2_10_8_us r 4 h9)
    (cut4_7_z_10s r 2 h7)
    (cut4_8_z_7s r 2 h8)
    (cut4_2_z_8s r 2 h10)
    (cut4_10_z_us r 2 4 h14)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

end ElevenFiveSAT
