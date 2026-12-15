import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22586 (r : Model) : Yes (asgn r) (seeds 22586) :=
  moveClause r 22586 (sparseMask 0x330245043f0621099109a909bf09e109f90b15306f30733075307931073109310f320b320f329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_3_5_us r 1 h14)
    (cut0_10_5_us r 3 h10)
    (cut0_5_z_10s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_3_z_us r 0 1 h19)
    (cut1_10_z_us r 0 3 h18)
    (cut1_5_z_10s r 0 h8)
    (cut3_0_z_5s r 1 h12)
    (cut3_1_z_us r 1 0 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_5_z_10s r 1 h6)
    (cut10_0_z_up r 3 5)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut5_0_10_us r 5 h9)
    (cut5_1_10_us r 0 h7)
    (cut5_3_10_us r 1 h5)
    (cut5_10_z_us r 10 3 h16)

theorem seed22594 (r : Model) : Yes (asgn r) (seeds 22594) :=
  moveClause r 22594 (sparseMask 0x3d0245043f06ff099109a909c709e109f90b15307b307f3081308531473149314f3213321732a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_3_6_us r 1 h14)
    (cut0_10_6_us r 3 h10)
    (cut0_6_z_10s r 6 h11)
    (cut1_0_z_6s r 0 h13)
    (cut1_3_z_us r 0 1 h19)
    (cut1_10_z_us r 0 3 h18)
    (cut1_6_z_10s r 0 h8)
    (cut3_0_z_6s r 1 h12)
    (cut3_1_z_us r 1 0 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_6_z_10s r 1 h6)
    (cut10_0_z_up r 3 6)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut6_0_10_us r 6 h9)
    (cut6_1_10_us r 0 h7)
    (cut6_3_10_us r 1 h5)
    (cut6_10_z_us r 10 3 h16)

theorem seed22597 (r : Model) : Yes (asgn r) (seeds 22597) :=
  moveClause r 22597 (sparseMask 0x470245043f07c7099109a909cd09e109f90b153087308b308d309131853187318d321b321f32a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6514 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_3_7_us r 1 h14)
    (cut0_10_7_us r 3 h10)
    (cut0_7_z_10s r 7 h11)
    (cut1_0_z_7s r 0 h13)
    (cut1_3_z_us r 0 1 h19)
    (cut1_10_z_us r 0 3 h18)
    (cut1_7_z_10s r 0 h8)
    (cut3_0_z_7s r 1 h12)
    (cut3_1_z_us r 1 0 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_7_z_10s r 1 h6)
    (cut10_0_z_up r 3 7)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut7_0_10_us r 7 h9)
    (cut7_1_10_us r 0 h7)
    (cut7_3_10_us r 1 h5)
    (cut7_10_z_us r 10 3 h16)

theorem seed22600 (r : Model) : Yes (asgn r) (seeds 22600) :=
  moveClause r 22600 (sparseMask 0x5b0245043f090f099109a909e109f90b15309f30a330a530a931f331f5322732ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_3_9_us r 1 h11)
    (cut0_10_9_us r 3 h7)
    (cut0_9_z_10s r 9 h8)
    (cut1_0_z_9s r 0 h10)
    (cut1_3_z_us r 0 1 h15)
    (cut1_10_z_us r 0 3 h14)
    (cut1_9_z_10s r 0 h6)
    (cut3_0_z_9s r 1 h9)
    (cut3_1_z_us r 1 0 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut3_9_z_10s r 1 h5)
    (cut10_0_z_up r 3 9)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)

theorem seed22601 (r : Model) : Yes (asgn r) (seeds 22601) :=
  moveClause r 22601 (sparseMask 0x6502450267043f047d0547057f0985099109a909b509e10a0d0b150b4130ab30af30b130b530cb30cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6546 r) rfl
  let h6 := neg h (eq6545 r) rfl
  let h7 := neg h (eq6534 r) rfl
  let h8 := neg h (eq6532 r) rfl
  let h9 := neg h (eq6531 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h10)
    (cut0_4_10_us r 1 h6)
    (cut0_3_10_us r 4 h9)
    (cut0_10_z_us r 10 3 h14)
    (cut1_0_z_10s r 0 h8)
    (cut1_4_z_us r 0 1 h16)
    (cut1_3_z_us r 0 4 h18)
    (cut1_10_z_us r 0 3 h13)
    (cut4_0_z_10s r 1 h5)
    (cut4_1_z_us r 1 0 h19)
    (cut4_3_z_us r 1 4 h17)
    (cut4_10_z_us r 1 3 h11)
    (cut3_0_z_10s r 4 h7)
    (cut3_1_z_us r 4 0 h20)
    (cut3_4_z_us r 4 1 h15)
    (cut3_10_z_us r 4 3 h12)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)

theorem seed22602 (r : Model) : Yes (asgn r) (seeds 22602) :=
  moveClause r 22602 (sparseMask 0x690117014502010267028102f3038f052b054705990625063d0655068509d109e10a0d0b4d3071307730d930dd322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6552 r) rfl
  let h9 := neg h (eq6503 r) rfl
  let h10 := neg h (eq6500 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_4_z_us r 2 1 h17)
    (cut0_5_z_us r 2 4 h14)
    (cut0_2_z_5s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_4_z_us r 0 1 h16)
    (cut1_5_z_us r 0 4 h13)
    (cut1_2_z_5s r 0 h6)
    (cut4_0_z_us r 1 2 h23)
    (cut4_1_z_us r 1 0 h20)
    (cut4_5_z_us r 1 4 h11)
    (cut4_2_z_5s r 1 h7)
    (cut5_0_z_us r 4 2 h22)
    (cut5_1_z_us r 4 0 h19)
    (cut5_4_z_us r 4 1 h15)
    (cut5_2_z_us r 4 5 h18)
    (cut2_0_5_us r 2 h9)
    (cut2_1_5_us r 0 h5)
    (cut2_4_5_us r 1 h8)
    (cut2_5_z_us r 5 4 h12)

theorem seed22608 (r : Model) : Yes (asgn r) (seeds 22608) :=
  moveClause r 22608 (sparseMask 0x690117016d02010267029902f903a7052b054705b107030719072f075b09d109e10a0d0b59307d3083311b311f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6587 r) rfl
  let h8 := neg h (eq6585 r) rfl
  let h9 := neg h (eq6509 r) rfl
  let h10 := neg h (eq6506 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_4_z_us r 2 1 h17)
    (cut0_6_z_us r 2 4 h14)
    (cut0_2_z_6s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_4_z_us r 0 1 h16)
    (cut1_6_z_us r 0 4 h13)
    (cut1_2_z_6s r 0 h6)
    (cut4_0_z_us r 1 2 h23)
    (cut4_1_z_us r 1 0 h20)
    (cut4_6_z_us r 1 4 h11)
    (cut4_2_z_6s r 1 h7)
    (cut6_0_z_us r 4 2 h22)
    (cut6_1_z_us r 4 0 h19)
    (cut6_4_z_us r 4 1 h15)
    (cut6_2_z_us r 4 6 h18)
    (cut2_0_6_us r 2 h9)
    (cut2_1_6_us r 0 h5)
    (cut2_4_6_us r 1 h8)
    (cut2_6_z_us r 6 4 h12)

theorem seed22609 (r : Model) : Yes (asgn r) (seeds 22609) :=
  moveClause r 22609 (sparseMask 0x690117016d020102670299040704af052b054705b1070307190745075b09e109e90a0d0b59307f30853111311532413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq517 r) rfl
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
  fiveTest r.q 0 1 4 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_4_z_us r 3 1 h17)
    (cut0_6_z_us r 3 4 h14)
    (cut0_3_z_6s r 3 h10)
    (cut1_0_z_us r 0 3 h24)
    (cut1_4_z_us r 0 1 h16)
    (cut1_6_z_us r 0 4 h13)
    (cut1_3_z_6s r 0 h8)
    (cut4_0_z_us r 1 3 h23)
    (cut4_1_z_us r 1 0 h20)
    (cut4_6_z_us r 1 4 h11)
    (cut4_3_z_6s r 1 h5)
    (cut6_0_z_us r 4 3 h22)
    (cut6_1_z_us r 4 0 h19)
    (cut6_4_z_us r 4 1 h15)
    (cut6_3_z_us r 4 6 h18)
    (cut3_0_6_us r 3 h9)
    (cut3_1_6_us r 0 h7)
    (cut3_4_6_us r 1 h6)
    (cut3_6_z_us r 6 4 h12)

theorem seed22612 (r : Model) : Yes (asgn r) (seeds 22612) :=
  moveClause r 22612 (sparseMask 0x33016d02670299054705b10609069b0719075b076f09e10a0d0b59306f307530b730b930df30e130e73121312532b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_4_5_us r 1 h13)
    (cut0_6_5_us r 4 h10)
    (cut0_5_z_6s r 5 h11)
    (cut1_0_z_5s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_6_z_us r 0 4 h18)
    (cut1_5_z_6s r 0 h8)
    (cut4_0_z_5s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_6_z_us r 1 4 h17)
    (cut4_5_z_6s r 1 h6)
    (cut6_0_z_us r 4 5 h24)
    (cut6_1_z_us r 4 0 h22)
    (cut6_4_z_us r 4 1 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_1_6_us r 0 h7)
    (cut5_4_6_us r 1 h5)
    (cut5_6_z_us r 6 4 h16)

theorem seed22617 (r : Model) : Yes (asgn r) (seeds 22617) :=
  moveClause r 22617 (sparseMask 0x690117018f0201026702af02ff03bd052b054705c707cb07df07f3081b09d109e10a0d0b633089308f315b315f32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6619 r) rfl
  let h8 := neg h (eq6617 r) rfl
  let h9 := neg h (eq6515 r) rfl
  let h10 := neg h (eq6512 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1019 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_4_z_us r 2 1 h17)
    (cut0_7_z_us r 2 4 h14)
    (cut0_2_z_7s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_4_z_us r 0 1 h16)
    (cut1_7_z_us r 0 4 h13)
    (cut1_2_z_7s r 0 h6)
    (cut4_0_z_us r 1 2 h23)
    (cut4_1_z_us r 1 0 h20)
    (cut4_7_z_us r 1 4 h11)
    (cut4_2_z_7s r 1 h7)
    (cut7_0_z_us r 4 2 h22)
    (cut7_1_z_us r 4 0 h19)
    (cut7_4_z_us r 4 1 h15)
    (cut7_2_z_us r 4 7 h18)
    (cut2_0_7_us r 2 h9)
    (cut2_1_7_us r 0 h5)
    (cut2_4_7_us r 1 h8)
    (cut2_7_z_us r 7 4 h12)

theorem seed22621 (r : Model) : Yes (asgn r) (seeds 22621) :=
  moveClause r 22621 (sparseMask 0x33018f026702af054705c7060f06af07df081b082d09e10a0d0b63306f307530b730b930e930eb30f13161316532c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 1 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_4_5_us r 1 h13)
    (cut0_7_5_us r 4 h10)
    (cut0_5_z_7s r 5 h11)
    (cut1_0_z_5s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_7_z_us r 0 4 h18)
    (cut1_5_z_7s r 0 h8)
    (cut4_0_z_5s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_7_z_us r 1 4 h17)
    (cut4_5_z_7s r 1 h6)
    (cut7_0_z_us r 4 5 h24)
    (cut7_1_z_us r 4 0 h22)
    (cut7_4_z_us r 4 1 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_1_7_us r 0 h7)
    (cut5_4_7_us r 1 h5)
    (cut5_7_z_us r 7 4 h16)

theorem seed22624 (r : Model) : Yes (asgn r) (seeds 22624) :=
  moveClause r 22624 (sparseMask 0x3d018f026702af054705c706ed078107df081b083d09e10a0d0b63307b308130bb30bd3129312b31313169316d32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_4_6_us r 1 h13)
    (cut0_7_6_us r 4 h10)
    (cut0_6_z_7s r 6 h11)
    (cut1_0_z_6s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_7_z_us r 0 4 h18)
    (cut1_6_z_7s r 0 h8)
    (cut4_0_z_6s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_7_z_us r 1 4 h17)
    (cut4_6_z_7s r 1 h6)
    (cut7_0_z_us r 4 6 h24)
    (cut7_1_z_us r 4 0 h22)
    (cut7_4_z_us r 4 1 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_1_7_us r 0 h7)
    (cut6_4_7_us r 1 h5)
    (cut6_7_z_us r 7 4 h16)

theorem seed22626 (r : Model) : Yes (asgn r) (seeds 22626) :=
  moveClause r 22626 (sparseMask 0x5101ab026702af02c3054705c705db07df081b084b086d08ef09e10a0d0b633093309930c330c5317131733175317932cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 1 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_4_8_us r 1 h11)
    (cut0_7_8_us r 4 h9)
    (cut0_8_z_7s r 8 h8)
    (cut1_0_z_8s r 0 h12)
    (cut1_4_z_us r 0 1 h20)
    (cut1_7_z_us r 0 4 h17)
    (cut1_8_z_7s r 0 h7)
    (cut4_0_z_8s r 1 h10)
    (cut4_1_z_us r 1 0 h23)
    (cut4_7_z_us r 1 4 h16)
    (cut4_8_z_7s r 1 h5)
    (cut7_0_z_8s r 4 h6)
    (cut7_1_z_us r 4 0 h22)
    (cut7_4_z_us r 4 1 h19)
    (cut7_8_z_us r 4 7 h14)
    (cut8_0_z_us r 7 8 h24)
    (cut8_1_z_us r 7 0 h21)
    (cut8_4_z_us r 7 1 h18)
    (cut8_7_z_us r 7 4 h15)

theorem seed22628 (r : Model) : Yes (asgn r) (seeds 22628) :=
  moveClause r 22628 (sparseMask 0x5b01c0026702af02d4054705c705ec07df081b08560905096909e10a0d0b63309f30a530c730c9317b317d317f318332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 1 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_4_9_us r 1 h11)
    (cut0_7_9_us r 4 h9)
    (cut0_9_z_7s r 9 h8)
    (cut1_0_z_9s r 0 h12)
    (cut1_4_z_us r 0 1 h18)
    (cut1_7_z_us r 0 4 h16)
    (cut1_9_z_7s r 0 h7)
    (cut4_0_z_9s r 1 h10)
    (cut4_1_z_us r 1 0 h20)
    (cut4_7_z_us r 1 4 h15)
    (cut4_9_z_7s r 1 h5)
    (cut7_0_z_9s r 4 h6)
    (cut7_1_z_us r 4 0 h19)
    (cut7_4_z_us r 4 1 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_4_z_up r 7 1 h23)
    (cut9_7_z_up r 7 4 h24)

theorem seed22630 (r : Model) : Yes (asgn r) (seeds 22630) :=
  moveClause r 22630 (sparseMask 0x65026702af054705c707df081b097909cd09e10a0d0b6330ab30b130cb30cd318531873189318d32d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 1 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h13)
    (cut0_4_10_us r 1 h11)
    (cut0_7_10_us r 4 h9)
    (cut0_10_z_7s r 10 h8)
    (cut1_0_z_10s r 0 h12)
    (cut1_4_z_us r 0 1 h18)
    (cut1_7_z_us r 0 4 h16)
    (cut1_10_z_7s r 0 h7)
    (cut4_0_z_10s r 1 h10)
    (cut4_1_z_us r 1 0 h20)
    (cut4_7_z_us r 1 4 h15)
    (cut4_10_z_7s r 1 h5)
    (cut7_0_z_10s r 4 h6)
    (cut7_1_z_us r 4 0 h19)
    (cut7_4_z_us r 4 1 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)

theorem seed22631 (r : Model) : Yes (asgn r) (seeds 22631) :=
  moveClause r 22631 (sparseMask 0x69011701ab0201026702c3030503d1052b054705db087d088f08a108c509d109e10a0d0b6b3095309b3199319d32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 1 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_4_z_us r 2 1 h17)
    (cut0_8_z_us r 2 4 h14)
    (cut0_2_z_8s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_4_z_us r 0 1 h16)
    (cut1_8_z_us r 0 4 h13)
    (cut1_2_z_8s r 0 h6)
    (cut4_0_z_us r 1 2 h23)
    (cut4_1_z_us r 1 0 h20)
    (cut4_8_z_us r 1 4 h11)
    (cut4_2_z_8s r 1 h7)
    (cut8_0_z_us r 4 2 h22)
    (cut8_1_z_us r 4 0 h19)
    (cut8_4_z_us r 4 1 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut2_0_8_us r 2 h9)
    (cut2_1_8_us r 0 h5)
    (cut2_4_8_us r 1 h8)
    (cut2_8_z_us r 8 4 h12)

theorem seed22634 (r : Model) : Yes (asgn r) (seeds 22634) :=
  moveClause r 22634 (sparseMask 0x3301ab026702c3054705db061506c1088f08c508d509e10a0d0b6b306f307530b730b930f330f530fb319f31a332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_4_5_us r 1 h13)
    (cut0_8_5_us r 4 h10)
    (cut0_5_z_8s r 5 h11)
    (cut1_0_z_5s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_8_z_us r 0 4 h18)
    (cut1_5_z_8s r 0 h8)
    (cut4_0_z_5s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_8_z_us r 1 4 h17)
    (cut4_5_z_8s r 1 h6)
    (cut8_0_z_us r 4 5 h24)
    (cut8_1_z_us r 4 0 h22)
    (cut8_4_z_us r 4 1 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_1_8_us r 0 h7)
    (cut5_4_8_us r 1 h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed22637 (r : Model) : Yes (asgn r) (seeds 22637) :=
  moveClause r 22637 (sparseMask 0x3d01ab026702c3054705db06f30791088f08c508e309e10a0d0b6b307b308130bb30bd31333135313b31a731ab32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 1 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_4_6_us r 1 h13)
    (cut0_8_6_us r 4 h10)
    (cut0_6_z_8s r 6 h11)
    (cut1_0_z_6s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_8_z_us r 0 4 h18)
    (cut1_6_z_8s r 0 h8)
    (cut4_0_z_6s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_8_z_us r 1 4 h17)
    (cut4_6_z_8s r 1 h6)
    (cut8_0_z_us r 4 6 h24)
    (cut8_1_z_us r 4 0 h22)
    (cut8_4_z_us r 4 1 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_1_8_us r 0 h7)
    (cut6_4_8_us r 1 h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed22642 (r : Model) : Yes (asgn r) (seeds 22642) :=
  moveClause r 22642 (sparseMask 0x4701ab026702c3054705db07bb084b088f08c508ef09e10a0d0b6b3087308d30bf30c131713173317931af31b332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 1 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_4_7_us r 1 h13)
    (cut0_8_7_us r 4 h10)
    (cut0_7_z_8s r 7 h11)
    (cut1_0_z_7s r 0 h14)
    (cut1_4_z_us r 0 1 h21)
    (cut1_8_z_us r 0 4 h18)
    (cut1_7_z_8s r 0 h8)
    (cut4_0_z_7s r 1 h12)
    (cut4_1_z_us r 1 0 h23)
    (cut4_8_z_us r 1 4 h17)
    (cut4_7_z_8s r 1 h6)
    (cut8_0_z_us r 4 7 h24)
    (cut8_1_z_us r 4 0 h22)
    (cut8_4_z_us r 4 1 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_1_8_us r 0 h7)
    (cut7_4_8_us r 1 h5)
    (cut7_8_z_us r 8 4 h16)

theorem seed22647 (r : Model) : Yes (asgn r) (seeds 22647) :=
  moveClause r 22647 (sparseMask 0x5b01aa01c0026702c302d4054705db05ec088f08c508f60909096e09e10a0d0b6b309f30a530c730c931b731b931bb32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 1 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_4_9_us r 1 h10)
    (cut0_8_9_us r 4 h8)
    (cut0_9_z_8s r 9 h7)
    (cut1_0_z_9s r 0 h11)
    (cut1_4_z_us r 0 1 h16)
    (cut1_8_z_us r 0 4 h14)
    (cut1_9_z_8s r 0 h6)
    (cut4_0_z_9s r 1 h9)
    (cut4_1_z_us r 1 0 h18)
    (cut4_8_z_us r 1 4 h13)
    (cut4_9_z_8s r 1 h5)
    (cut8_0_z_9p r 4 h19)
    (cut8_1_z_us r 4 0 h17)
    (cut8_4_z_us r 4 1 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_1_z_up r 8 0 h21)
    (cut9_4_z_up r 8 1 h22)
    (cut9_8_z_up r 8 4 h23)

theorem seed22649 (r : Model) : Yes (asgn r) (seeds 22649) :=
  moveClause r 22649 (sparseMask 0x6501a6026702c3054705db088f08c5097d09d009e10a0d0b6b30ab30b130cb30cd31bf31c131c332e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 1 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_4_10_us r 1 h10)
    (cut0_8_10_us r 4 h8)
    (cut0_10_z_8s r 10 h7)
    (cut1_0_z_10s r 0 h11)
    (cut1_4_z_us r 0 1 h16)
    (cut1_8_z_us r 0 4 h14)
    (cut1_10_z_8s r 0 h6)
    (cut4_0_z_10s r 1 h9)
    (cut4_1_z_us r 1 0 h18)
    (cut4_8_z_us r 1 4 h13)
    (cut4_10_z_8s r 1 h5)
    (cut8_0_z_10p r 4 h19)
    (cut8_1_z_us r 4 0 h17)
    (cut8_4_z_us r 4 1 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_1_z_up r 8 0)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)

theorem seed22650 (r : Model) : Yes (asgn r) (seeds 22650) :=
  moveClause r 22650 (sparseMask 0x69011701c00201026702d4030b03e2052b054705ec09130921092f094b09d109e10a0d0b7130a130a731d131d5327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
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
  fiveTest r.q 0 1 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h18)
    (cut0_4_z_us r 2 1 h16)
    (cut0_9_z_us r 2 4 h14)
    (cut0_2_z_9s r 2 h10)
    (cut1_0_z_us r 0 2 h20)
    (cut1_4_z_us r 0 1 h15)
    (cut1_9_z_us r 0 4 h13)
    (cut1_2_z_9s r 0 h6)
    (cut4_0_z_us r 1 2 h19)
    (cut4_1_z_us r 1 0 h17)
    (cut4_9_z_us r 1 4 h11)
    (cut4_2_z_9s r 1 h7)
    (cut9_0_z_up r 4 2 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_4_z_up r 4 1 h24)
    (cut9_2_z_up r 4 9 h23)
    (cut2_0_9_us r 2 h9)
    (cut2_1_9_us r 0 h5)
    (cut2_4_9_us r 1 h8)
    (cut2_9_z_us r 9 4 h12)

theorem seed22653 (r : Model) : Yes (asgn r) (seeds 22653) :=
  moveClause r 22653 (sparseMask 0x3301c0026702d4054705ec061b06d00921094b095709e10a0d0b71306f307530b730b930fd30ff310531d731db32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_4_5_us r 1 h13)
    (cut0_9_5_us r 4 h10)
    (cut0_5_z_9s r 5 h11)
    (cut1_0_z_5s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_9_z_us r 0 4 h18)
    (cut1_5_z_9s r 0 h8)
    (cut4_0_z_5s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_5_z_9s r 1 h6)
    (cut9_0_z_up r 4 5 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_4_z_up r 4 1 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_1_9_us r 0 h7)
    (cut5_4_9_us r 1 h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed22656 (r : Model) : Yes (asgn r) (seeds 22656) :=
  moveClause r 22656 (sparseMask 0x3d01c0026702d4054705ec06f9079e0921094b096109e10a0d0b71307b308130bb30bd313d313f314531df31e332e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 1 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_4_6_us r 1 h13)
    (cut0_9_6_us r 4 h10)
    (cut0_6_z_9s r 6 h11)
    (cut1_0_z_6s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_9_z_us r 0 4 h18)
    (cut1_6_z_9s r 0 h8)
    (cut4_0_z_6s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_6_z_9s r 1 h6)
    (cut9_0_z_up r 4 6 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_4_z_up r 4 1 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_1_9_us r 0 h7)
    (cut6_4_9_us r 1 h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed22659 (r : Model) : Yes (asgn r) (seeds 22659) :=
  moveClause r 22659 (sparseMask 0x4701c0026702d4054705ec07c108560921094b096909e10a0d0b713087308d30bf30c1317b317d318331e731eb32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 1 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_4_7_us r 1 h13)
    (cut0_9_7_us r 4 h10)
    (cut0_7_z_9s r 7 h11)
    (cut1_0_z_7s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_9_z_us r 0 4 h18)
    (cut1_7_z_9s r 0 h8)
    (cut4_0_z_7s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_7_z_9s r 1 h6)
    (cut9_0_z_up r 4 7 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_4_z_up r 4 1 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_1_9_us r 0 h7)
    (cut7_4_9_us r 1 h5)
    (cut7_9_z_us r 9 4 h16)

theorem seed22665 (r : Model) : Yes (asgn r) (seeds 22665) :=
  moveClause r 22665 (sparseMask 0x65026702d4054705ec0921094b098109e10a0d0b7130ab30b130cb30cd31f331f531f732f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 1 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_4_10_us r 1 h10)
    (cut0_9_10_us r 4 h8)
    (cut0_10_z_9s r 10 h7)
    (cut1_0_z_10s r 0 h11)
    (cut1_4_z_us r 0 1 h15)
    (cut1_9_z_us r 0 4 h14)
    (cut1_10_z_9s r 0 h6)
    (cut4_0_z_10s r 1 h9)
    (cut4_1_z_us r 1 0 h16)
    (cut4_9_z_us r 1 4 h13)
    (cut4_10_z_9s r 1 h5)
    (cut9_0_z_10p r 4)
    (cut9_1_z_up r 4 0 h17)
    (cut9_4_z_up r 4 1 h18)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_4_z_up r 9 1)
    (cut10_9_z_up r 9 4)

theorem seed22666 (r : Model) : Yes (asgn r) (seeds 22666) :=
  moveClause r 22666 (sparseMask 0x690117020102670311052b054709850991099d09b509d109e10a0d0b7530ad30b33205320932973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h18)
    (cut0_4_z_us r 2 1 h16)
    (cut0_10_z_us r 2 4 h14)
    (cut0_2_z_10s r 2 h10)
    (cut1_0_z_us r 0 2 h20)
    (cut1_4_z_us r 0 1 h15)
    (cut1_10_z_us r 0 4 h13)
    (cut1_2_z_10s r 0 h6)
    (cut4_0_z_us r 1 2 h19)
    (cut4_1_z_us r 1 0 h17)
    (cut4_10_z_us r 1 4 h11)
    (cut4_2_z_10s r 1 h7)
    (cut10_0_z_up r 4 2)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h9)
    (cut2_1_10_us r 0 h5)
    (cut2_4_10_us r 1 h8)
    (cut2_10_z_us r 10 4 h12)

theorem seed22669 (r : Model) : Yes (asgn r) (seeds 22669) :=
  moveClause r 22669 (sparseMask 0x33026705470621099109b509bf09e10a0d0b75306f307530b730b931073109310f320b320f32f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 0 1 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_4_5_us r 1 h13)
    (cut0_10_5_us r 4 h10)
    (cut0_5_z_10s r 5 h11)
    (cut1_0_z_5s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_10_z_us r 0 4 h18)
    (cut1_5_z_10s r 0 h8)
    (cut4_0_z_5s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_5_z_10s r 1 h6)
    (cut10_0_z_up r 4 5)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut5_0_10_us r 5 h9)
    (cut5_1_10_us r 0 h7)
    (cut5_4_10_us r 1 h5)
    (cut5_10_z_us r 10 4 h16)

theorem seed22672 (r : Model) : Yes (asgn r) (seeds 22672) :=
  moveClause r 22672 (sparseMask 0x3d0267054706ff099109b509c709e10a0d0b75307b308130bb30bd31473149314f3213321732f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 0 1 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_4_6_us r 1 h13)
    (cut0_10_6_us r 4 h10)
    (cut0_6_z_10s r 6 h11)
    (cut1_0_z_6s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_10_z_us r 0 4 h18)
    (cut1_6_z_10s r 0 h8)
    (cut4_0_z_6s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_6_z_10s r 1 h6)
    (cut10_0_z_up r 4 6)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut6_0_10_us r 6 h9)
    (cut6_1_10_us r 0 h7)
    (cut6_4_10_us r 1 h5)
    (cut6_10_z_us r 10 4 h16)

theorem seed22678 (r : Model) : Yes (asgn r) (seeds 22678) :=
  moveClause r 22678 (sparseMask 0x470267054707c7099109b509cd09e10a0d0b753087308d30bf30c131853187318d321b321f32fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 1 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_4_7_us r 1 h13)
    (cut0_10_7_us r 4 h10)
    (cut0_7_z_10s r 7 h11)
    (cut1_0_z_7s r 0 h14)
    (cut1_4_z_us r 0 1 h19)
    (cut1_10_z_us r 0 4 h18)
    (cut1_7_z_10s r 0 h8)
    (cut4_0_z_7s r 1 h12)
    (cut4_1_z_us r 1 0 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_7_z_10s r 1 h6)
    (cut10_0_z_up r 4 7)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut7_0_10_us r 7 h9)
    (cut7_1_10_us r 0 h7)
    (cut7_4_10_us r 1 h5)
    (cut7_10_z_us r 10 4 h16)

theorem seed22682 (r : Model) : Yes (asgn r) (seeds 22682) :=
  moveClause r 22682 (sparseMask 0x5101a6026702c0054705d80879099109b509d009e10a0d0b753093309930c330c531bf31c1322332ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 1 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_4_8_us r 1 h10)
    (cut0_10_8_us r 4 h7)
    (cut0_8_z_10s r 8 h8)
    (cut1_0_z_8s r 0 h11)
    (cut1_4_z_us r 0 1 h15)
    (cut1_10_z_us r 0 4 h14)
    (cut1_8_z_10s r 0 h6)
    (cut4_0_z_8s r 1 h9)
    (cut4_1_z_us r 1 0 h16)
    (cut4_10_z_us r 1 4 h13)
    (cut4_8_z_10s r 1 h5)
    (cut10_0_z_up r 4 8)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut8_0_10_up r 8 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_4_10_up r 1 h19)
    (cut8_10_z_up r 10 4 h20)

theorem seed22686 (r : Model) : Yes (asgn r) (seeds 22686) :=
  moveClause r 22686 (sparseMask 0x5b02670547090f099109b509e10a0d0b75309f30a530c730c931f331f532273301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 1 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_4_9_us r 1 h10)
    (cut0_10_9_us r 4 h7)
    (cut0_9_z_10s r 9 h8)
    (cut1_0_z_9s r 0 h11)
    (cut1_4_z_us r 0 1 h15)
    (cut1_10_z_us r 0 4 h14)
    (cut1_9_z_10s r 0 h6)
    (cut4_0_z_9s r 1 h9)
    (cut4_1_z_us r 1 0 h16)
    (cut4_10_z_us r 1 4 h13)
    (cut4_9_z_10s r 1 h5)
    (cut10_0_z_up r 4 9)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_9_z_up r 4 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)

theorem seed22708 (r : Model) : Yes (asgn r) (seeds 22708) :=
  moveClause r 22708 (sparseMask 0x6900a3014502010223028103150331038f050905990625063d0655068509d109e10a1d0b3330b730b930d730d930db30dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 5 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_5_z_us r 2 1 h14)
    (cut0_4_z_5s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut1_0_z_us r 0 2 h24)
    (cut1_5_z_us r 0 1 h13)
    (cut1_4_z_5s r 0 h8)
    (cut1_2_z_us r 0 4 h17)
    (cut5_0_z_us r 1 2 h22)
    (cut5_1_z_us r 1 0 h19)
    (cut5_4_z_us r 1 5 h15)
    (cut5_2_z_us r 1 4 h16)
    (cut4_0_5_us r 2 h9)
    (cut4_1_5_us r 0 h6)
    (cut4_5_z_us r 5 1 h11)
    (cut4_2_5_us r 4 h5)
    (cut2_0_z_us r 4 2 h23)
    (cut2_1_z_us r 4 0 h20)
    (cut2_5_z_us r 4 1 h12)
    (cut2_4_z_5s r 4 h7)

theorem seed22709 (r : Model) : Yes (asgn r) (seeds 22709) :=
  moveClause r 22709 (sparseMask 0x6900dd01450201024502810423043f0497050905990625063d066d068509e109e90a1d0b4130b730b930d730db322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6553 r) rfl
  let h8 := neg h (eq6551 r) rfl
  let h9 := neg h (eq6536 r) rfl
  let h10 := neg h (eq6535 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_5_z_us r 3 1 h14)
    (cut0_4_z_5s r 3 h10)
    (cut0_3_z_us r 3 4 h18)
    (cut1_0_z_us r 0 3 h24)
    (cut1_5_z_us r 0 1 h13)
    (cut1_4_z_5s r 0 h8)
    (cut1_3_z_us r 0 4 h17)
    (cut5_0_z_us r 1 3 h22)
    (cut5_1_z_us r 1 0 h19)
    (cut5_4_z_us r 1 5 h15)
    (cut5_3_z_us r 1 4 h16)
    (cut4_0_5_us r 3 h9)
    (cut4_1_5_us r 0 h7)
    (cut4_5_z_us r 5 1 h11)
    (cut4_3_5_us r 4 h5)
    (cut3_0_z_us r 4 3 h23)
    (cut3_1_z_us r 4 0 h20)
    (cut3_5_z_us r 4 1 h12)
    (cut3_4_z_5s r 4 h6)

theorem seed22712 (r : Model) : Yes (asgn r) (seeds 22712) :=
  moveClause r 22712 (sparseMask 0x3d016d028102990509059905b1063d0685069b07030719076f09e10a1d0b59307b308130d730db30df30e732af332b332d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6850 r) rfl
  let h6 := neg h (eq6849 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6559 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 5 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h13)
    (cut0_5_6_us r 1 h9)
    (cut0_4_6_5s r h6)
    (cut0_6_z_us r 6 4 h16)
    (cut1_0_z_6s r 0 h12)
    (cut1_5_z_us r 0 1 h19)
    (cut1_4_z_5s r 0 h11)
    (cut1_6_z_us r 0 4 h15)
    (cut5_0_z_6s r 1 h8)
    (cut5_1_z_us r 1 0 h23)
    (cut5_4_z_us r 1 5 h21)
    (cut5_6_z_us r 1 4 h14)
    (cut4_0_5_6s r h5)
    (cut4_1_5_us r 0 h10)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h7)
    (cut6_0_z_us r 4 6 h24)
    (cut6_1_z_us r 4 0 h22)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h20)

theorem seed22718 (r : Model) : Yes (asgn r) (seeds 22718) :=
  moveClause r 22718 (sparseMask 0x47018f028102af0509059905c7063d068506af07cb07df082d09e10a1d0b633087308d30d730db30e930f132b1332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6564 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_5_7_us r 1 h9)
    (cut0_4_7_5s r h6)
    (cut0_7_z_us r 7 4 h16)
    (cut1_0_z_7s r 0 h12)
    (cut1_5_z_us r 0 1 h19)
    (cut1_4_z_5s r 0 h11)
    (cut1_7_z_us r 0 4 h15)
    (cut5_0_z_7s r 1 h8)
    (cut5_1_z_us r 1 0 h23)
    (cut5_4_z_us r 1 5 h21)
    (cut5_7_z_us r 1 4 h14)
    (cut4_0_5_7s r h5)
    (cut4_1_5_us r 0 h10)
    (cut4_5_z_us r 5 1 h18)
    (cut4_7_5_us r 4 h7)
    (cut7_0_z_us r 4 7 h24)
    (cut7_1_z_us r 4 0 h22)
    (cut7_5_z_us r 4 1 h17)
    (cut7_4_z_us r 4 5 h20)

end ElevenFiveSAT
