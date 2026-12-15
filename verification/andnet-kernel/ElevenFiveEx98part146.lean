import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23360 (r : Model) : Yes (asgn r) (seeds 23360) :=
  moveClause r 23360 (sparseMask 0x33047d057f062109a909b509bf0ac10adf0b753073307930b730b931073109310f329f32a132f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 0 3 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_4_5_us r 3 h13)
    (cut0_10_5_us r 4 h10)
    (cut0_5_z_10s r 5 h11)
    (cut3_0_z_5s r 0 h14)
    (cut3_4_z_us r 0 3 h19)
    (cut3_10_z_us r 0 4 h18)
    (cut3_5_z_10s r 0 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_3_z_us r 3 0 h20)
    (cut4_10_z_us r 3 4 h17)
    (cut4_5_z_10s r 3 h6)
    (cut10_0_z_up r 4 5)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_5_z_up r 4 10)
    (cut5_0_10_us r 5 h9)
    (cut5_3_10_us r 0 h7)
    (cut5_4_10_us r 3 h5)
    (cut5_10_z_us r 10 4 h16)

theorem seed23361 (r : Model) : Yes (asgn r) (seeds 23361) :=
  moveClause r 23361 (sparseMask 0x47047d057f07c709a909b509cd0ac10adf0b75308b309130bf30c131853187318d32a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 3 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_4_7_us r 3 h13)
    (cut0_10_7_us r 4 h10)
    (cut0_7_z_10s r 7 h11)
    (cut3_0_z_7s r 0 h14)
    (cut3_4_z_us r 0 3 h19)
    (cut3_10_z_us r 0 4 h18)
    (cut3_7_z_10s r 0 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_3_z_us r 3 0 h20)
    (cut4_10_z_us r 3 4 h17)
    (cut4_7_z_10s r 3 h6)
    (cut10_0_z_up r 4 7)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_7_z_up r 4 10)
    (cut7_0_10_us r 7 h9)
    (cut7_3_10_us r 0 h7)
    (cut7_4_10_us r 3 h5)
    (cut7_10_z_us r 10 4 h16)

theorem seed23362 (r : Model) : Yes (asgn r) (seeds 23362) :=
  moveClause r 23362 (sparseMask 0x5101a6047d04d6057f05d8087909a909b509d00ac10adf0b753097309d30c330c531bf31c132ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 3 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_4_8_us r 3 h10)
    (cut0_10_8_us r 4 h7)
    (cut0_8_z_10s r 8 h8)
    (cut3_0_z_8s r 0 h11)
    (cut3_4_z_us r 0 3 h15)
    (cut3_10_z_us r 0 4 h14)
    (cut3_8_z_10s r 0 h6)
    (cut4_0_z_8s r 3 h9)
    (cut4_3_z_us r 3 0 h16)
    (cut4_10_z_us r 3 4 h13)
    (cut4_8_z_10s r 3 h5)
    (cut10_0_z_up r 4 8)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut8_0_10_up r 8 h17)
    (cut8_3_10_up r 0 h18)
    (cut8_4_10_up r 3 h19)
    (cut8_10_z_up r 10 4 h20)

theorem seed23363 (r : Model) : Yes (asgn r) (seeds 23363) :=
  moveClause r 23363 (sparseMask 0x5b047d057f090f09a909b50ac10adf0b7530a330a930c730c931f331f532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 3 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_4_9_us r 3 h10)
    (cut0_10_9_us r 4 h7)
    (cut0_9_z_10s r 9 h8)
    (cut3_0_z_9s r 0 h11)
    (cut3_4_z_us r 0 3 h15)
    (cut3_10_z_us r 0 4 h14)
    (cut3_9_z_10s r 0 h6)
    (cut4_0_z_9s r 3 h9)
    (cut4_3_z_us r 3 0 h16)
    (cut4_10_z_us r 3 4 h13)
    (cut4_9_z_10s r 3 h5)
    (cut10_0_z_up r 4 9)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_9_z_up r 4 10)
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)

theorem seed23364 (r : Model) : Yes (asgn r) (seeds 23364) :=
  moveClause r 23364 (sparseMask 0xa300dd014501df028103150353038f0423045b04970625063d0655066d09d109e30ac10aed306f307530cf30d3322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6549 r) rfl
  let h8 := neg h (eq6547 r) rfl
  let h9 := neg h (eq6502 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq824 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq589 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq531 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := neg h (eq427 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 3 5 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_z_us r 2 0 h17)
    (cut0_5_z_us r 2 3 h14)
    (cut0_1_z_5s r 2 h10)
    (cut0_2_z_us r 2 1 h20)
    (cut3_0_z_us r 0 2 h23)
    (cut3_5_z_us r 0 3 h11)
    (cut3_1_z_5s r 0 h7)
    (cut3_2_z_us r 0 1 h19)
    (cut5_0_z_us r 3 2 h22)
    (cut5_3_z_us r 3 0 h15)
    (cut5_1_z_us r 3 5 h21)
    (cut5_2_z_us r 3 1 h18)
    (cut1_0_5_us r 2 h9)
    (cut1_3_5_us r 0 h8)
    (cut1_5_z_us r 5 3 h13)
    (cut1_2_5_us r 1 h6)
    (cut2_0_z_us r 1 2 h24)
    (cut2_3_z_us r 1 0 h16)
    (cut2_5_z_us r 1 3 h12)
    (cut2_1_z_5s r 1 h5)

theorem seed23365 (r : Model) : Yes (asgn r) (seeds 23365) :=
  moveClause r 23365 (sparseMask 0x3d016d02f3038f03a7049704af0655066d069b07030745076f0a970ac10aed307f308530d130d530df30e530e733033305) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6830 r) rfl
  let h6 := neg h (eq6829 r) rfl
  let h7 := neg h (eq6559 r) rfl
  let h8 := neg h (eq6558 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 5 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_6_us r 0 h13)
    (cut0_5_6_us r 3 h9)
    (cut0_2_6_5s r h6)
    (cut0_6_z_us r 6 2 h16)
    (cut3_0_z_6s r 0 h12)
    (cut3_5_z_us r 0 3 h18)
    (cut3_2_z_5s r 0 h10)
    (cut3_6_z_us r 0 2 h15)
    (cut5_0_z_6s r 3 h7)
    (cut5_3_z_us r 3 0 h21)
    (cut5_2_z_us r 3 5 h23)
    (cut5_6_z_us r 3 2 h14)
    (cut2_0_5_6s r h5)
    (cut2_3_5_us r 0 h11)
    (cut2_5_z_us r 5 3 h19)
    (cut2_6_5_us r 2 h8)
    (cut6_0_z_us r 2 6 h24)
    (cut6_3_z_us r 2 0 h20)
    (cut6_5_z_us r 2 3 h17)
    (cut6_2_z_us r 2 5 h22)

theorem seed23366 (r : Model) : Yes (asgn r) (seeds 23366) :=
  moveClause r 23366 (sparseMask 0xdd0145016d01e502990423049704af0625066d069b06e7076f0a4f0ac10aed307b308130e130e331113115312131253233) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6725 r) rfl
  let h6 := neg h (eq6590 r) rfl
  let h7 := neg h (eq6588 r) rfl
  let h8 := neg h (eq6582 r) rfl
  let h9 := neg h (eq6580 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_5_z_us r 1 3 h17)
    (cut0_6_z_5s r 1 h11)
    (cut0_1_z_6s r 1 h13)
    (cut3_0_z_us r 0 1 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_6_z_5s r 0 h5)
    (cut3_1_z_6s r 0 h8)
    (cut5_0_z_us r 3 1 h23)
    (cut5_3_z_us r 3 0 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut5_1_z_6s r 3 h6)
    (cut6_0_z_us r 5 1 h22)
    (cut6_3_z_us r 5 0 h18)
    (cut6_5_z_us r 5 3 h15)
    (cut6_1_z_us r 5 6 h21)
    (cut1_0_6_us r 1 h12)
    (cut1_3_6_us r 0 h9)
    (cut1_5_6_us r 3 h7)
    (cut1_6_z_5s r 6 h10)

theorem seed23367 (r : Model) : Yes (asgn r) (seeds 23367) :=
  moveClause r 23367 (sparseMask 0xdd0145016d02f903a70423049704af0625066d069b06e7076f09d10ac10aed307d308330e130e531133117312331273233) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6725 r) rfl
  let h6 := neg h (eq6591 r) rfl
  let h7 := neg h (eq6589 r) rfl
  let h8 := neg h (eq6583 r) rfl
  let h9 := neg h (eq6581 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_5_z_us r 2 3 h17)
    (cut0_6_z_5s r 2 h11)
    (cut0_2_z_6s r 2 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_6_z_5s r 0 h5)
    (cut3_2_z_6s r 0 h8)
    (cut5_0_z_us r 3 2 h23)
    (cut5_3_z_us r 3 0 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut5_2_z_6s r 3 h6)
    (cut6_0_z_us r 5 2 h22)
    (cut6_3_z_us r 5 0 h18)
    (cut6_5_z_us r 5 3 h15)
    (cut6_2_z_us r 5 6 h21)
    (cut2_0_6_us r 2 h12)
    (cut2_3_6_us r 0 h9)
    (cut2_5_6_us r 3 h7)
    (cut2_6_z_5s r 6 h10)

theorem seed23368 (r : Model) : Yes (asgn r) (seeds 23368) :=
  moveClause r 23368 (sparseMask 0xdd0145016d0423049704af050f05b10625066d069b06e7076f09fd0ac10aed30bb30bd30e132333241324332af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h21)
    (cut0_5_z_us r 4 3 h17)
    (cut0_6_z_5s r 4 h11)
    (cut0_4_z_6s r 4 h13)
    (cut3_0_z_us r 0 4 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_6_z_5s r 0 h10)
    (cut3_4_z_6s r 0 h9)
    (cut5_0_z_us r 3 4 h23)
    (cut5_3_z_us r 3 0 h20)
    (cut5_6_z_us r 3 5 h14)
    (cut5_4_z_6s r 3 h5)
    (cut6_0_z_us r 5 4 h22)
    (cut6_3_z_us r 5 0 h19)
    (cut6_5_z_us r 5 3 h15)
    (cut6_4_z_us r 5 6 h18)
    (cut4_0_6_us r 4 h12)
    (cut4_3_6_us r 0 h8)
    (cut4_5_6_us r 3 h6)
    (cut4_6_z_5s r 6 h7)

theorem seed23369 (r : Model) : Yes (asgn r) (seeds 23369) :=
  moveClause r 23369 (sparseMask 0x47018f049704af04c5066d069b06af06e7076f078107b5083d0ac10aed308b309130e930f1312b313132333249333f3341) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6860 r) rfl
  let h6 := neg h (eq6859 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6560 r) rfl
  let h13 := neg h (eq6516 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h14)
    (cut0_5_7_us r 3 h12)
    (cut0_6_7_5s r h6)
    (cut0_7_z_6s r 7 h10)
    (cut3_0_z_7s r 0 h13)
    (cut3_5_z_us r 0 3 h20)
    (cut3_6_z_5s r 0 h8)
    (cut3_7_z_6s r 0 h7)
    (cut5_0_z_7s r 3 h11)
    (cut5_3_z_us r 3 0 h23)
    (cut5_6_z_us r 3 5 h17)
    (cut5_7_z_6s r 3 h5)
    (cut6_0_z_7s r 5 h9)
    (cut6_3_z_us r 5 0 h22)
    (cut6_5_z_us r 5 3 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut7_0_z_us r 6 7 h24)
    (cut7_3_z_us r 6 0 h21)
    (cut7_5_z_us r 6 3 h18)
    (cut7_6_z_us r 6 5 h16)

theorem seed23370 (r : Model) : Yes (asgn r) (seeds 23370) :=
  moveClause r 23370 (sparseMask 0x5101ab049704af04d9066d069b06c106e7076f0791086908e30ac10aed3097309d30f330fb3135313b3233324b33433345) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6862 r) rfl
  let h6 := neg h (eq6861 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_5_8_us r 3 h12)
    (cut0_6_8_5s r h6)
    (cut0_8_z_6s r 8 h10)
    (cut3_0_z_8s r 0 h13)
    (cut3_5_z_us r 0 3 h20)
    (cut3_6_z_5s r 0 h8)
    (cut3_8_z_6s r 0 h7)
    (cut5_0_z_8s r 3 h11)
    (cut5_3_z_us r 3 0 h23)
    (cut5_6_z_us r 3 5 h17)
    (cut5_8_z_6s r 3 h5)
    (cut6_0_z_8s r 5 h9)
    (cut6_3_z_us r 5 0 h22)
    (cut6_5_z_us r 5 3 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h21)
    (cut8_5_z_us r 6 3 h18)
    (cut8_6_z_us r 6 5 h16)

theorem seed23371 (r : Model) : Yes (asgn r) (seeds 23371) :=
  moveClause r 23371 (sparseMask 0x5b01c0049704af04ea066d069b06d006e7076f079e090109610ac10aed30a330a930fd3105313f31453233324d33473349) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6864 r) rfl
  let h6 := neg h (eq6863 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_5_9_us r 3 h12)
    (cut0_6_9_5s r h6)
    (cut0_9_z_6s r 9 h10)
    (cut3_0_z_9s r 0 h13)
    (cut3_5_z_us r 0 3 h18)
    (cut3_6_z_5s r 0 h8)
    (cut3_9_z_6s r 0 h7)
    (cut5_0_z_9s r 3 h11)
    (cut5_3_z_us r 3 0 h20)
    (cut5_6_z_us r 3 5 h16)
    (cut5_9_z_6s r 3 h5)
    (cut6_0_z_9s r 5 h9)
    (cut6_3_z_us r 5 0 h19)
    (cut6_5_z_us r 5 3 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut9_0_z_up r 6 9 h21)
    (cut9_3_z_up r 6 0 h22)
    (cut9_5_z_up r 6 3 h23)
    (cut9_6_z_up r 6 5 h24)

theorem seed23372 (r : Model) : Yes (asgn r) (seeds 23372) :=
  moveClause r 23372 (sparseMask 0xdd0145018f01eb02af0423049704c50625066d06af07b1082d0a4f0ac10aed3087308d30eb30ed31513155316131653235) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6726 r) rfl
  let h6 := neg h (eq6622 r) rfl
  let h7 := neg h (eq6620 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_5_z_us r 1 3 h17)
    (cut0_7_z_5s r 1 h11)
    (cut0_1_z_7s r 1 h13)
    (cut3_0_z_us r 0 1 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_7_z_5s r 0 h5)
    (cut3_1_z_7s r 0 h8)
    (cut5_0_z_us r 3 1 h23)
    (cut5_3_z_us r 3 0 h19)
    (cut5_7_z_us r 3 5 h14)
    (cut5_1_z_7s r 3 h6)
    (cut7_0_z_us r 5 1 h22)
    (cut7_3_z_us r 5 0 h18)
    (cut7_5_z_us r 5 3 h15)
    (cut7_1_z_us r 5 7 h21)
    (cut1_0_7_us r 1 h12)
    (cut1_3_7_us r 0 h9)
    (cut1_5_7_us r 3 h7)
    (cut1_7_z_5s r 7 h10)

theorem seed23373 (r : Model) : Yes (asgn r) (seeds 23373) :=
  moveClause r 23373 (sparseMask 0xdd0145018f02ff03bd0423049704c50625066d06af07b1082d09d10ac10aed3089308f30eb30ef31533157316331673235) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6726 r) rfl
  let h6 := neg h (eq6623 r) rfl
  let h7 := neg h (eq6621 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6613 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_5_z_us r 2 3 h17)
    (cut0_7_z_5s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_7_z_5s r 0 h5)
    (cut3_2_z_7s r 0 h8)
    (cut5_0_z_us r 3 2 h23)
    (cut5_3_z_us r 3 0 h19)
    (cut5_7_z_us r 3 5 h14)
    (cut5_2_z_7s r 3 h6)
    (cut7_0_z_us r 5 2 h22)
    (cut7_3_z_us r 5 0 h18)
    (cut7_5_z_us r 5 3 h15)
    (cut7_2_z_us r 5 7 h21)
    (cut2_0_7_us r 2 h12)
    (cut2_3_7_us r 0 h9)
    (cut2_5_7_us r 3 h7)
    (cut2_7_z_5s r 7 h10)

theorem seed23374 (r : Model) : Yes (asgn r) (seeds 23374) :=
  moveClause r 23374 (sparseMask 0xdd0145018f0423049704c5051505c70625066d06af07b1082d09fd0ac10aed30bf30c130eb32353255325732b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h21)
    (cut0_5_z_us r 4 3 h17)
    (cut0_7_z_5s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut3_0_z_us r 0 4 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_7_z_5s r 0 h10)
    (cut3_4_z_7s r 0 h9)
    (cut5_0_z_us r 3 4 h23)
    (cut5_3_z_us r 3 0 h20)
    (cut5_7_z_us r 3 5 h14)
    (cut5_4_z_7s r 3 h5)
    (cut7_0_z_us r 5 4 h22)
    (cut7_3_z_us r 5 0 h19)
    (cut7_5_z_us r 5 3 h15)
    (cut7_4_z_us r 5 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_3_7_us r 0 h8)
    (cut4_5_7_us r 3 h6)
    (cut4_7_z_5s r 7 h7)

theorem seed23375 (r : Model) : Yes (asgn r) (seeds 23375) :=
  moveClause r 23375 (sparseMask 0x5101ab049704c504d9066d06af06c107b1082d084b086d08ef0ac10aed3097309d30f330fb317331793235326133553357) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6871 r) rfl
  let h6 := neg h (eq6870 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_5_8_us r 3 h12)
    (cut0_7_8_5s r h6)
    (cut0_8_z_7s r 8 h10)
    (cut3_0_z_8s r 0 h13)
    (cut3_5_z_us r 0 3 h20)
    (cut3_7_z_5s r 0 h8)
    (cut3_8_z_7s r 0 h7)
    (cut5_0_z_8s r 3 h11)
    (cut5_3_z_us r 3 0 h23)
    (cut5_7_z_us r 3 5 h17)
    (cut5_8_z_7s r 3 h5)
    (cut7_0_z_8s r 5 h9)
    (cut7_3_z_us r 5 0 h22)
    (cut7_5_z_us r 5 3 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_3_z_us r 7 0 h21)
    (cut8_5_z_us r 7 3 h18)
    (cut8_7_z_us r 7 5 h16)

theorem seed23376 (r : Model) : Yes (asgn r) (seeds 23376) :=
  moveClause r 23376 (sparseMask 0x5b01c0049704c504ea066d06af06d007b1082d0856090509690ac10aed30a330a930fd3105317d3183323532633359335b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6873 r) rfl
  let h6 := neg h (eq6872 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_5_9_us r 3 h12)
    (cut0_7_9_5s r h6)
    (cut0_9_z_7s r 9 h10)
    (cut3_0_z_9s r 0 h13)
    (cut3_5_z_us r 0 3 h18)
    (cut3_7_z_5s r 0 h8)
    (cut3_9_z_7s r 0 h7)
    (cut5_0_z_9s r 3 h11)
    (cut5_3_z_us r 3 0 h20)
    (cut5_7_z_us r 3 5 h16)
    (cut5_9_z_7s r 3 h5)
    (cut7_0_z_9s r 5 h9)
    (cut7_3_z_us r 5 0 h19)
    (cut7_5_z_us r 5 3 h17)
    (cut7_9_z_us r 5 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_5_z_up r 7 3 h23)
    (cut9_7_z_up r 7 5 h24)

theorem seed23377 (r : Model) : Yes (asgn r) (seeds 23377) :=
  moveClause r 23377 (sparseMask 0xdd014501ab01f102c30423049704d90625066d06c1086508d50a4f0ac10aed3093309930f530f7318f3193319f31a33237) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6727 r) rfl
  let h6 := neg h (eq6653 r) rfl
  let h7 := neg h (eq6651 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_5_z_us r 1 3 h17)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut3_0_z_us r 0 1 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_8_z_5s r 0 h5)
    (cut3_1_z_8s r 0 h8)
    (cut5_0_z_us r 3 1 h23)
    (cut5_3_z_us r 3 0 h19)
    (cut5_8_z_us r 3 5 h14)
    (cut5_1_z_8s r 3 h6)
    (cut8_0_z_us r 5 1 h22)
    (cut8_3_z_us r 5 0 h18)
    (cut8_5_z_us r 5 3 h15)
    (cut8_1_z_us r 5 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_3_8_us r 0 h9)
    (cut1_5_8_us r 3 h7)
    (cut1_8_z_5s r 8 h10)

theorem seed23378 (r : Model) : Yes (asgn r) (seeds 23378) :=
  moveClause r 23378 (sparseMask 0xdd014501ab0423049704d9051b05db0625066d06c1086508d509fd0ac10aed30c330c530f53237326b326d32b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h21)
    (cut0_5_z_us r 4 3 h17)
    (cut0_8_z_5s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut3_0_z_us r 0 4 h24)
    (cut3_5_z_us r 0 3 h16)
    (cut3_8_z_5s r 0 h10)
    (cut3_4_z_8s r 0 h9)
    (cut5_0_z_us r 3 4 h23)
    (cut5_3_z_us r 3 0 h20)
    (cut5_8_z_us r 3 5 h14)
    (cut5_4_z_8s r 3 h5)
    (cut8_0_z_us r 5 4 h22)
    (cut8_3_z_us r 5 0 h19)
    (cut8_5_z_us r 5 3 h15)
    (cut8_4_z_us r 5 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_3_8_us r 0 h8)
    (cut4_5_8_us r 3 h6)
    (cut4_8_z_5s r 8 h7)

theorem seed23379 (r : Model) : Yes (asgn r) (seeds 23379) :=
  moveClause r 23379 (sparseMask 0x3d01ab049704d9066d06c106f30791086508d508e30ac10aed307f308530df30e73133313b323732733275336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_5_6_us r 3 h14)
    (cut0_8_6_5s r h7)
    (cut0_6_z_8s r 6 h12)
    (cut3_0_z_6s r 0 h15)
    (cut3_5_z_us r 0 3 h21)
    (cut3_8_z_5s r 0 h10)
    (cut3_6_z_8s r 0 h9)
    (cut5_0_z_6s r 3 h13)
    (cut5_3_z_us r 3 0 h23)
    (cut5_8_z_us r 3 5 h18)
    (cut5_6_z_8s r 3 h6)
    (cut8_0_z_us r 5 6 h24)
    (cut8_3_z_us r 5 0 h22)
    (cut8_5_z_us r 5 3 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_0_8_us r 6 h11)
    (cut6_3_8_us r 0 h8)
    (cut6_5_8_us r 3 h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed23380 (r : Model) : Yes (asgn r) (seeds 23380) :=
  moveClause r 23380 (sparseMask 0x4701ab049704d9066d06c107bb084b086508d508ef0ac10aed308b309130e930f13171317932373277327933673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h16)
    (cut0_5_7_us r 3 h14)
    (cut0_8_7_5s r h7)
    (cut0_7_z_8s r 7 h12)
    (cut3_0_z_7s r 0 h15)
    (cut3_5_z_us r 0 3 h21)
    (cut3_8_z_5s r 0 h10)
    (cut3_7_z_8s r 0 h9)
    (cut5_0_z_7s r 3 h13)
    (cut5_3_z_us r 3 0 h23)
    (cut5_8_z_us r 3 5 h18)
    (cut5_7_z_8s r 3 h6)
    (cut8_0_z_us r 5 7 h24)
    (cut8_3_z_us r 5 0 h22)
    (cut8_5_z_us r 5 3 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut7_0_8_us r 7 h11)
    (cut7_3_8_us r 0 h8)
    (cut7_5_8_us r 3 h5)
    (cut7_8_z_us r 8 5 h17)

theorem seed23381 (r : Model) : Yes (asgn r) (seeds 23381) :=
  moveClause r 23381 (sparseMask 0x6501a6049704d9066d06c1086508d5097d09d00ac10aed30af30b53107310f31c13237327d33713373) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6885 r) rfl
  let h6 := neg h (eq6884 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6727 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h13)
    (cut0_5_10_us r 3 h11)
    (cut0_8_10_5s r h6)
    (cut0_10_z_8s r 10 h9)
    (cut3_0_z_10s r 0 h12)
    (cut3_5_z_us r 0 3 h16)
    (cut3_8_z_5s r 0 h8)
    (cut3_10_z_8s r 0 h7)
    (cut5_0_z_10s r 3 h10)
    (cut5_3_z_us r 3 0 h18)
    (cut5_8_z_us r 3 5 h14)
    (cut5_10_z_8s r 3 h5)
    (cut8_0_z_10p r 5 h19)
    (cut8_3_z_us r 5 0 h17)
    (cut8_5_z_us r 5 3 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)

theorem seed23382 (r : Model) : Yes (asgn r) (seeds 23382) :=
  moveClause r 23382 (sparseMask 0xdd014501c0030b03e20423049704ea0625066d06d008fd095709d10ac10aed30a130a730ff310331c931cd31d931dd3239) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6728 r) rfl
  let h6 := neg h (eq6682 r) rfl
  let h7 := neg h (eq6680 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_5_z_us r 2 3 h16)
    (cut0_9_z_5s r 2 h11)
    (cut0_2_z_9s r 2 h13)
    (cut3_0_z_us r 0 2 h20)
    (cut3_5_z_us r 0 3 h15)
    (cut3_9_z_5s r 0 h5)
    (cut3_2_z_9s r 0 h8)
    (cut5_0_z_us r 3 2 h19)
    (cut5_3_z_us r 3 0 h17)
    (cut5_9_z_us r 3 5 h14)
    (cut5_2_z_9s r 3 h6)
    (cut9_0_z_up r 5 2 h21)
    (cut9_3_z_up r 5 0 h23)
    (cut9_5_z_up r 5 3 h24)
    (cut9_2_z_up r 5 9 h22)
    (cut2_0_9_us r 2 h12)
    (cut2_3_9_us r 0 h9)
    (cut2_5_9_us r 3 h7)
    (cut2_9_z_5s r 9 h10)

theorem seed23383 (r : Model) : Yes (asgn r) (seeds 23383) :=
  moveClause r 23383 (sparseMask 0x3d01c0049704ea066d06d006f9079e08fd095709610ac10aed307f308530df30e7313d31453239328b328d337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_5_6_us r 3 h14)
    (cut0_9_6_5s r h7)
    (cut0_6_z_9s r 6 h12)
    (cut3_0_z_6s r 0 h15)
    (cut3_5_z_us r 0 3 h19)
    (cut3_9_z_5s r 0 h10)
    (cut3_6_z_9s r 0 h9)
    (cut5_0_z_6s r 3 h13)
    (cut5_3_z_us r 3 0 h20)
    (cut5_9_z_us r 3 5 h18)
    (cut5_6_z_9s r 3 h6)
    (cut9_0_z_up r 5 6 h21)
    (cut9_3_z_up r 5 0 h22)
    (cut9_5_z_up r 5 3 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_0_9_us r 6 h11)
    (cut6_3_9_us r 0 h8)
    (cut6_5_9_us r 3 h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed23384 (r : Model) : Yes (asgn r) (seeds 23384) :=
  moveClause r 23384 (sparseMask 0x4701c0049704ea066d06d007c1085608fd095709690ac10aed308b309130e930f1317b31833239328f3291337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h16)
    (cut0_5_7_us r 3 h14)
    (cut0_9_7_5s r h7)
    (cut0_7_z_9s r 7 h12)
    (cut3_0_z_7s r 0 h15)
    (cut3_5_z_us r 0 3 h19)
    (cut3_9_z_5s r 0 h10)
    (cut3_7_z_9s r 0 h9)
    (cut5_0_z_7s r 3 h13)
    (cut5_3_z_us r 3 0 h20)
    (cut5_9_z_us r 3 5 h18)
    (cut5_7_z_9s r 3 h6)
    (cut9_0_z_up r 5 7 h21)
    (cut9_3_z_up r 5 0 h22)
    (cut9_5_z_up r 5 3 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut7_0_9_us r 7 h11)
    (cut7_3_9_us r 0 h8)
    (cut7_5_9_us r 3 h5)
    (cut7_9_z_us r 9 5 h17)

theorem seed23385 (r : Model) : Yes (asgn r) (seeds 23385) :=
  moveClause r 23385 (sparseMask 0x5101aa01c0049704d804ea066d06c006d0087308f608fd0957096e0ac10aed3097309d30f330fb31b73239329333813383) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6893 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6728 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h13)
    (cut0_5_8_us r 3 h11)
    (cut0_9_8_5s r h6)
    (cut0_8_z_9s r 8 h9)
    (cut3_0_z_8s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_9_z_5s r 0 h8)
    (cut3_8_z_9s r 0 h7)
    (cut5_0_z_8s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_9_z_us r 3 5 h14)
    (cut5_8_z_9s r 3 h5)
    (cut9_0_z_up r 5 8 h18)
    (cut9_3_z_up r 5 0 h20)
    (cut9_5_z_up r 5 3 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_5_9_up r 3 h21)
    (cut8_9_z_up r 9 5 h24)

theorem seed23386 (r : Model) : Yes (asgn r) (seeds 23386) :=
  moveClause r 23386 (sparseMask 0x65049704ea066d06d008fd095709810ac10aed30af30b53107310f31f53239329533853387) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6895 r) rfl
  let h6 := neg h (eq6894 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6728 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h13)
    (cut0_5_10_us r 3 h11)
    (cut0_9_10_5s r h6)
    (cut0_10_z_9s r 10 h9)
    (cut3_0_z_10s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_9_z_5s r 0 h8)
    (cut3_10_z_9s r 0 h7)
    (cut5_0_z_10s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_9_z_us r 3 5 h14)
    (cut5_10_z_9s r 3 h5)
    (cut9_0_z_10p r 5)
    (cut9_3_z_up r 5 0 h17)
    (cut9_5_z_up r 5 3 h18)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)

theorem seed23387 (r : Model) : Yes (asgn r) (seeds 23387) :=
  moveClause r 23387 (sparseMask 0xdd01450311042304970625066d097109bf09d10ac10aed30ad30b33109310d31fd3201320d3211323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6708 r) rfl
  let h7 := neg h (eq6706 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_5_z_us r 2 3 h16)
    (cut0_10_z_5s r 2 h11)
    (cut0_2_z_10s r 2 h13)
    (cut3_0_z_us r 0 2 h20)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h5)
    (cut3_2_z_10s r 0 h8)
    (cut5_0_z_us r 3 2 h19)
    (cut5_3_z_us r 3 0 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut5_2_z_10s r 3 h6)
    (cut10_0_z_up r 5 2)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_2_z_up r 5 10)
    (cut2_0_10_us r 2 h12)
    (cut2_3_10_us r 0 h9)
    (cut2_5_10_us r 3 h7)
    (cut2_10_z_5s r 10 h10)

theorem seed23388 (r : Model) : Yes (asgn r) (seeds 23388) :=
  moveClause r 23388 (sparseMask 0xdd01450423049705270625066d097109bf09fd0ac10aed30cb30cd3109323b329b329d32b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h18)
    (cut0_5_z_us r 4 3 h16)
    (cut0_10_z_5s r 4 h11)
    (cut0_4_z_10s r 4 h13)
    (cut3_0_z_us r 0 4 h20)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h10)
    (cut3_4_z_10s r 0 h9)
    (cut5_0_z_us r 3 4 h19)
    (cut5_3_z_us r 3 0 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut5_4_z_10s r 3 h5)
    (cut10_0_z_up r 5 4)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut4_0_10_us r 4 h12)
    (cut4_3_10_us r 0 h8)
    (cut4_5_10_us r 3 h6)
    (cut4_10_z_5s r 10 h7)

theorem seed23389 (r : Model) : Yes (asgn r) (seeds 23389) :=
  moveClause r 23389 (sparseMask 0x3d0497066d06ff097109bf09c70ac10aed307f308530df30e73147314f323b32a332a53389338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 0 3 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_5_6_us r 3 h14)
    (cut0_10_6_5s r h7)
    (cut0_6_z_10s r 6 h12)
    (cut3_0_z_6s r 0 h15)
    (cut3_5_z_us r 0 3 h19)
    (cut3_10_z_5s r 0 h10)
    (cut3_6_z_10s r 0 h9)
    (cut5_0_z_6s r 3 h13)
    (cut5_3_z_us r 3 0 h20)
    (cut5_10_z_us r 3 5 h18)
    (cut5_6_z_10s r 3 h6)
    (cut10_0_z_up r 5 6)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h11)
    (cut6_3_10_us r 0 h8)
    (cut6_5_10_us r 3 h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed23390 (r : Model) : Yes (asgn r) (seeds 23390) :=
  moveClause r 23390 (sparseMask 0x5101a6049704d6066d06be0879097109bf09d00ac10aed3097309d30f330fb31bf323b32ab33953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTest r.q 0 3 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h13)
    (cut0_5_8_us r 3 h11)
    (cut0_10_8_5s r h6)
    (cut0_8_z_10s r 8 h9)
    (cut3_0_z_8s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h8)
    (cut3_8_z_10s r 0 h7)
    (cut5_0_z_8s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut5_8_z_10s r 3 h5)
    (cut10_0_z_up r 5 8)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h17)
    (cut8_3_10_up r 0 h18)
    (cut8_5_10_up r 3 h19)
    (cut8_10_z_up r 10 5 h20)

theorem seed23391 (r : Model) : Yes (asgn r) (seeds 23391) :=
  moveClause r 23391 (sparseMask 0x5b0497066d090f097109bf0ac10aed30a330a930fd310531f3323b32ad3399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTest r.q 0 3 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_9_us r 0 h13)
    (cut0_5_9_us r 3 h11)
    (cut0_10_9_5s r h6)
    (cut0_9_z_10s r 9 h9)
    (cut3_0_z_9s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h8)
    (cut3_9_z_10s r 0 h7)
    (cut5_0_z_9s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut5_9_z_10s r 3 h5)
    (cut10_0_z_up r 5 9)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)

theorem seed23392 (r : Model) : Yes (asgn r) (seeds 23392) :=
  moveClause r 23392 (sparseMask 0xdd0117016d01e502990423047d04af052b057f05b1070307190745075b09fd0a0d0ac10af9307b3081311131153119311d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6586 r) rfl
  let h6 := neg h (eq6584 r) rfl
  let h7 := neg h (eq6582 r) rfl
  let h8 := neg h (eq6580 r) rfl
  let h9 := neg h (eq6508 r) rfl
  let h10 := neg h (eq6505 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_z_us r 4 0 h20)
    (cut0_6_z_us r 4 3 h14)
    (cut0_1_z_6s r 4 h10)
    (cut0_4_z_us r 4 1 h17)
    (cut3_0_z_us r 0 4 h24)
    (cut3_6_z_us r 0 3 h12)
    (cut3_1_z_6s r 0 h7)
    (cut3_4_z_us r 0 1 h16)
    (cut6_0_z_us r 3 4 h22)
    (cut6_3_z_us r 3 0 h18)
    (cut6_1_z_us r 3 6 h21)
    (cut6_4_z_us r 3 1 h15)
    (cut1_0_6_us r 4 h9)
    (cut1_3_6_us r 0 h8)
    (cut1_6_z_us r 6 3 h13)
    (cut1_4_6_us r 1 h6)
    (cut4_0_z_us r 1 4 h23)
    (cut4_3_z_us r 1 0 h19)
    (cut4_6_z_us r 1 3 h11)
    (cut4_1_z_6s r 1 h5)

theorem seed23393 (r : Model) : Yes (asgn r) (seeds 23393) :=
  moveClause r 23393 (sparseMask 0xdd016d01df0299042304af0609069b07030745076f0a4f0ac10af9306f307530cf30d330df30e330e73121312532453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h21)
    (cut0_6_z_us r 1 3 h18)
    (cut0_5_z_6s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut3_0_z_us r 0 1 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut3_5_z_6s r 0 h6)
    (cut3_1_z_5s r 0 h12)
    (cut6_0_z_us r 3 1 h23)
    (cut6_3_z_us r 3 0 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut6_1_z_us r 3 5 h22)
    (cut5_0_6_us r 1 h9)
    (cut5_3_6_us r 0 h5)
    (cut5_6_z_us r 6 3 h16)
    (cut5_1_6_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_3_5_us r 0 h13)
    (cut1_6_5_us r 3 h10)
    (cut1_5_z_6s r 5 h8)

theorem seed23394 (r : Model) : Yes (asgn r) (seeds 23394) :=
  moveClause r 23394 (sparseMask 0xdd016d02f303a7042304af0609069b07030745076f09d10ac10af93071307730d130d530df30e530e73123312732453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h21)
    (cut0_6_z_us r 2 3 h18)
    (cut0_5_z_6s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut3_0_z_us r 0 2 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut3_5_z_6s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut6_0_z_us r 3 2 h23)
    (cut6_3_z_us r 3 0 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut6_2_z_us r 3 5 h22)
    (cut5_0_6_us r 2 h9)
    (cut5_3_6_us r 0 h5)
    (cut5_6_z_us r 6 3 h16)
    (cut5_2_6_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_6_5_us r 3 h10)
    (cut2_5_z_6s r 5 h8)

theorem seed23395 (r : Model) : Yes (asgn r) (seeds 23395) :=
  moveClause r 23395 (sparseMask 0xdd016d042304af050905b10609069b07030745076f09fd0ac10af930b730b930df30e7322f32313245324732af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_6_z_us r 4 3 h18)
    (cut0_5_z_6s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut3_5_z_6s r 0 h9)
    (cut3_4_z_5s r 0 h11)
    (cut6_0_z_us r 3 4 h23)
    (cut6_3_z_us r 3 0 h21)
    (cut6_5_z_us r 3 6 h19)
    (cut6_4_z_us r 3 5 h20)
    (cut5_0_6_us r 4 h12)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h16)
    (cut5_4_6_us r 5 h5)
    (cut4_0_5_us r 4 h14)
    (cut4_3_5_us r 0 h10)
    (cut4_6_5_us r 3 h7)
    (cut4_5_z_6s r 5 h6)

theorem seed23396 (r : Model) : Yes (asgn r) (seeds 23396) :=
  moveClause r 23396 (sparseMask 0x47018f04af04c50609069b06af0745076f078107b1083d0ac10af9308b309130eb31293131323532453247334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6592 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_6_7_us r 3 h12)
    (cut0_5_7_6s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_6_z_us r 0 3 h19)
    (cut3_5_z_6s r 0 h9)
    (cut3_7_z_5s r 0 h10)
    (cut6_0_z_7s r 3 h11)
    (cut6_3_z_us r 3 0 h23)
    (cut6_5_z_us r 3 6 h21)
    (cut6_7_z_us r 3 5 h16)
    (cut5_0_6_7s r h5)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_0_z_us r 5 7 h24)
    (cut7_3_z_us r 5 0 h22)
    (cut7_6_z_us r 5 3 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed23397 (r : Model) : Yes (asgn r) (seeds 23397) :=
  moveClause r 23397 (sparseMask 0x5101ab04af04d90609069b06c10745076f0791086508e30ac10af93097309d30f53133313b323732453247334533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h15)
    (cut0_6_8_us r 3 h12)
    (cut0_5_8_6s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut3_0_z_8s r 0 h14)
    (cut3_6_z_us r 0 3 h19)
    (cut3_5_z_6s r 0 h9)
    (cut3_8_z_5s r 0 h10)
    (cut6_0_z_8s r 3 h11)
    (cut6_3_z_us r 3 0 h23)
    (cut6_5_z_us r 3 6 h21)
    (cut6_8_z_us r 3 5 h16)
    (cut5_0_6_8s r h5)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_3_z_us r 5 0 h22)
    (cut8_6_z_us r 5 3 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed23398 (r : Model) : Yes (asgn r) (seeds 23398) :=
  moveClause r 23398 (sparseMask 0x5b01c004af04ea0609069b06d00745076f079e08fd09610ac10af930a330a930ff313d3145323932453247334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6528 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h15)
    (cut0_6_9_us r 3 h12)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut3_0_z_9s r 0 h14)
    (cut3_6_z_us r 0 3 h18)
    (cut3_5_z_6s r 0 h9)
    (cut3_9_z_5s r 0 h10)
    (cut6_0_z_9s r 3 h11)
    (cut6_3_z_us r 3 0 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut6_9_z_us r 3 5 h16)
    (cut5_0_6_9s r h5)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut5_9_6_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_3_z_up r 5 0 h22)
    (cut9_6_z_up r 5 3 h24)
    (cut9_5_z_up r 5 6 h23)

theorem seed23399 (r : Model) : Yes (asgn r) (seeds 23399) :=
  moveClause r 23399 (sparseMask 0xdd016d018f01eb02af042304af04c507030745078107b5083d0a4f0ac10af93087308d312b312d315131553169316d3249) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6736 r) rfl
  let h6 := neg h (eq6626 r) rfl
  let h7 := neg h (eq6624 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_6_z_us r 1 3 h17)
    (cut0_7_z_6s r 1 h11)
    (cut0_1_z_7s r 1 h13)
    (cut3_0_z_us r 0 1 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_7_z_6s r 0 h5)
    (cut3_1_z_7s r 0 h8)
    (cut6_0_z_us r 3 1 h23)
    (cut6_3_z_us r 3 0 h19)
    (cut6_7_z_us r 3 6 h14)
    (cut6_1_z_7s r 3 h6)
    (cut7_0_z_us r 6 1 h22)
    (cut7_3_z_us r 6 0 h18)
    (cut7_6_z_us r 6 3 h15)
    (cut7_1_z_us r 6 7 h21)
    (cut1_0_7_us r 1 h12)
    (cut1_3_7_us r 0 h9)
    (cut1_6_7_us r 3 h7)
    (cut1_7_z_6s r 7 h10)

theorem seed23400 (r : Model) : Yes (asgn r) (seeds 23400) :=
  moveClause r 23400 (sparseMask 0xdd016d018f02ff03bd042304af04c507030745078107b5083d09d10ac10af93089308f312b312f31533157316b316f3249) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6736 r) rfl
  let h6 := neg h (eq6627 r) rfl
  let h7 := neg h (eq6625 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6613 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_6_z_us r 2 3 h17)
    (cut0_7_z_6s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_7_z_6s r 0 h5)
    (cut3_2_z_7s r 0 h8)
    (cut6_0_z_us r 3 2 h23)
    (cut6_3_z_us r 3 0 h19)
    (cut6_7_z_us r 3 6 h14)
    (cut6_2_z_7s r 3 h6)
    (cut7_0_z_us r 6 2 h22)
    (cut7_3_z_us r 6 0 h18)
    (cut7_6_z_us r 6 3 h15)
    (cut7_2_z_us r 6 7 h21)
    (cut2_0_7_us r 2 h12)
    (cut2_3_7_us r 0 h9)
    (cut2_6_7_us r 3 h7)
    (cut2_7_z_6s r 7 h10)

theorem seed23401 (r : Model) : Yes (asgn r) (seeds 23401) :=
  moveClause r 23401 (sparseMask 0xdd016d018f042304af04c5051505c707030745078107b5083d09fd0ac10af930bf30c1312b32493255325732bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h21)
    (cut0_6_z_us r 4 3 h17)
    (cut0_7_z_6s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut3_0_z_us r 0 4 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_7_z_6s r 0 h10)
    (cut3_4_z_7s r 0 h9)
    (cut6_0_z_us r 3 4 h23)
    (cut6_3_z_us r 3 0 h20)
    (cut6_7_z_us r 3 6 h14)
    (cut6_4_z_7s r 3 h5)
    (cut7_0_z_us r 6 4 h22)
    (cut7_3_z_us r 6 0 h19)
    (cut7_6_z_us r 6 3 h15)
    (cut7_4_z_us r 6 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_3_7_us r 0 h8)
    (cut4_6_7_us r 3 h6)
    (cut4_7_z_6s r 7 h7)

theorem seed23402 (r : Model) : Yes (asgn r) (seeds 23402) :=
  moveClause r 23402 (sparseMask 0x33016d018f04af04c5060f06af0745078107b5083d0ac10af93073307930e130e930f132493259325b3341334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_6_5_us r 3 h14)
    (cut0_7_5_6s r h7)
    (cut0_5_z_7s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_6_z_us r 0 3 h19)
    (cut3_7_z_6s r 0 h11)
    (cut3_5_z_7s r 0 h10)
    (cut6_0_z_us r 3 5 h24)
    (cut6_3_z_us r 3 0 h22)
    (cut6_7_z_us r 3 6 h17)
    (cut6_5_z_7s r 3 h5)
    (cut7_0_z_us r 6 5 h23)
    (cut7_3_z_us r 6 0 h21)
    (cut7_6_z_us r 6 3 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_3_7_us r 0 h9)
    (cut5_6_7_us r 3 h6)
    (cut5_7_z_6s r 7 h8)

theorem seed23403 (r : Model) : Yes (asgn r) (seeds 23403) :=
  moveClause r 23403 (sparseMask 0x5101ab04af04c504d907450781079107b5083d084b086d08ef0ac10af93097309d3133313b317331793249326133dd33df) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6939 r) rfl
  let h6 := neg h (eq6938 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq932 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_6_8_us r 3 h12)
    (cut0_7_8_6s r h6)
    (cut0_8_z_7s r 8 h10)
    (cut3_0_z_8s r 0 h13)
    (cut3_6_z_us r 0 3 h20)
    (cut3_7_z_6s r 0 h8)
    (cut3_8_z_7s r 0 h7)
    (cut6_0_z_8s r 3 h11)
    (cut6_3_z_us r 3 0 h23)
    (cut6_7_z_us r 3 6 h17)
    (cut6_8_z_7s r 3 h5)
    (cut7_0_z_8s r 6 h9)
    (cut7_3_z_us r 6 0 h22)
    (cut7_6_z_us r 6 3 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_3_z_us r 7 0 h21)
    (cut8_6_z_us r 7 3 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed23404 (r : Model) : Yes (asgn r) (seeds 23404) :=
  moveClause r 23404 (sparseMask 0x5b01c004af04c504ea07450781079e07b5083d0856090509690ac10af930a330a9313d3145317d31833249326333e133e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6941 r) rfl
  let h6 := neg h (eq6940 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_6_9_us r 3 h12)
    (cut0_7_9_6s r h6)
    (cut0_9_z_7s r 9 h10)
    (cut3_0_z_9s r 0 h13)
    (cut3_6_z_us r 0 3 h18)
    (cut3_7_z_6s r 0 h8)
    (cut3_9_z_7s r 0 h7)
    (cut6_0_z_9s r 3 h11)
    (cut6_3_z_us r 3 0 h20)
    (cut6_7_z_us r 3 6 h16)
    (cut6_9_z_7s r 3 h5)
    (cut7_0_z_9s r 6 h9)
    (cut7_3_z_us r 6 0 h19)
    (cut7_6_z_us r 6 3 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_6_z_up r 7 3 h23)
    (cut9_7_z_up r 7 6 h24)

theorem seed23405 (r : Model) : Yes (asgn r) (seeds 23405) :=
  moveClause r 23405 (sparseMask 0x6504af04c50745078107b5083d097909cd0ac10af930af30b53147314f3187318d3249326533e533e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6943 r) rfl
  let h6 := neg h (eq6942 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 0 3 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h14)
    (cut0_6_10_us r 3 h12)
    (cut0_7_10_6s r h6)
    (cut0_10_z_7s r 10 h10)
    (cut3_0_z_10s r 0 h13)
    (cut3_6_z_us r 0 3 h18)
    (cut3_7_z_6s r 0 h8)
    (cut3_10_z_7s r 0 h7)
    (cut6_0_z_10s r 3 h11)
    (cut6_3_z_us r 3 0 h20)
    (cut6_7_z_us r 3 6 h16)
    (cut6_10_z_7s r 3 h5)
    (cut7_0_z_10s r 6 h9)
    (cut7_3_z_us r 6 0 h19)
    (cut7_6_z_us r 6 3 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_6_z_up r 7 3)
    (cut10_7_z_up r 7 6)

theorem seed23406 (r : Model) : Yes (asgn r) (seeds 23406) :=
  moveClause r 23406 (sparseMask 0xdd016d01ab01f102c3042304af04d9070307450791086908e30a4f0ac10af93093309931353137318f319331a731ab324b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6737 r) rfl
  let h6 := neg h (eq6657 r) rfl
  let h7 := neg h (eq6655 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_6_z_us r 1 3 h17)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut3_0_z_us r 0 1 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_8_z_6s r 0 h5)
    (cut3_1_z_8s r 0 h8)
    (cut6_0_z_us r 3 1 h23)
    (cut6_3_z_us r 3 0 h19)
    (cut6_8_z_us r 3 6 h14)
    (cut6_1_z_8s r 3 h6)
    (cut8_0_z_us r 6 1 h22)
    (cut8_3_z_us r 6 0 h18)
    (cut8_6_z_us r 6 3 h15)
    (cut8_1_z_us r 6 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_3_8_us r 0 h9)
    (cut1_6_8_us r 3 h7)
    (cut1_8_z_6s r 8 h10)

theorem seed23407 (r : Model) : Yes (asgn r) (seeds 23407) :=
  moveClause r 23407 (sparseMask 0xdd016d01ab030503d1042304af04d9070307450791086908e309d10ac10af93095309b313531393191319531a931ad324b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6737 r) rfl
  let h6 := neg h (eq6658 r) rfl
  let h7 := neg h (eq6656 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_6_z_us r 2 3 h17)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_8_z_6s r 0 h5)
    (cut3_2_z_8s r 0 h8)
    (cut6_0_z_us r 3 2 h23)
    (cut6_3_z_us r 3 0 h19)
    (cut6_8_z_us r 3 6 h14)
    (cut6_2_z_8s r 3 h6)
    (cut8_0_z_us r 6 2 h22)
    (cut8_3_z_us r 6 0 h18)
    (cut8_6_z_us r 6 3 h15)
    (cut8_2_z_us r 6 8 h21)
    (cut2_0_8_us r 2 h12)
    (cut2_3_8_us r 0 h9)
    (cut2_6_8_us r 3 h7)
    (cut2_8_z_6s r 8 h10)

theorem seed23408 (r : Model) : Yes (asgn r) (seeds 23408) :=
  moveClause r 23408 (sparseMask 0xdd016d01ab042304af04d9051b05db070307450791086908e309fd0ac10af930c330c53135324b326b326d32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h21)
    (cut0_6_z_us r 4 3 h17)
    (cut0_8_z_6s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut3_0_z_us r 0 4 h24)
    (cut3_6_z_us r 0 3 h16)
    (cut3_8_z_6s r 0 h10)
    (cut3_4_z_8s r 0 h9)
    (cut6_0_z_us r 3 4 h23)
    (cut6_3_z_us r 3 0 h20)
    (cut6_8_z_us r 3 6 h14)
    (cut6_4_z_8s r 3 h5)
    (cut8_0_z_us r 6 4 h22)
    (cut8_3_z_us r 6 0 h19)
    (cut8_6_z_us r 6 3 h15)
    (cut8_4_z_us r 6 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_3_8_us r 0 h8)
    (cut4_6_8_us r 3 h6)
    (cut4_8_z_6s r 8 h7)

theorem seed23409 (r : Model) : Yes (asgn r) (seeds 23409) :=
  moveClause r 23409 (sparseMask 0x33016d01ab04af04d9061506c107450791086908e30ac10af93073307930e130f330fb324b326f32713345336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_6_5_us r 3 h14)
    (cut0_8_5_6s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_6_z_us r 0 3 h19)
    (cut3_8_z_6s r 0 h11)
    (cut3_5_z_8s r 0 h10)
    (cut6_0_z_us r 3 5 h24)
    (cut6_3_z_us r 3 0 h22)
    (cut6_8_z_us r 3 6 h17)
    (cut6_5_z_8s r 3 h5)
    (cut8_0_z_us r 6 5 h23)
    (cut8_3_z_us r 6 0 h21)
    (cut8_6_z_us r 6 3 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_3_8_us r 0 h9)
    (cut5_6_8_us r 3 h6)
    (cut5_8_z_6s r 8 h8)

theorem seed23410 (r : Model) : Yes (asgn r) (seeds 23410) :=
  moveClause r 23410 (sparseMask 0x4701ab04af04d90745079107bb084b086908e308ef0ac10af9308b30913129313131713179324b3277327933e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h16)
    (cut0_6_7_us r 3 h14)
    (cut0_8_7_6s r h7)
    (cut0_7_z_8s r 7 h12)
    (cut3_0_z_7s r 0 h15)
    (cut3_6_z_us r 0 3 h21)
    (cut3_8_z_6s r 0 h10)
    (cut3_7_z_8s r 0 h9)
    (cut6_0_z_7s r 3 h13)
    (cut6_3_z_us r 3 0 h23)
    (cut6_8_z_us r 3 6 h18)
    (cut6_7_z_8s r 3 h6)
    (cut8_0_z_us r 6 7 h24)
    (cut8_3_z_us r 6 0 h22)
    (cut8_6_z_us r 6 3 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_0_8_us r 7 h11)
    (cut7_3_8_us r 0 h8)
    (cut7_6_8_us r 3 h5)
    (cut7_8_z_us r 8 6 h17)

theorem seed23411 (r : Model) : Yes (asgn r) (seeds 23411) :=
  moveClause r 23411 (sparseMask 0x5b01aa01c004af04d904ea07450791079e086908e308f60909096e0ac10af930a330a9313d314531b9324b327b33ef33f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6948 r) rfl
  let h6 := neg h (eq6947 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6737 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h13)
    (cut0_6_9_us r 3 h11)
    (cut0_8_9_6s r h6)
    (cut0_9_z_8s r 9 h9)
    (cut3_0_z_9s r 0 h12)
    (cut3_6_z_us r 0 3 h16)
    (cut3_8_z_6s r 0 h8)
    (cut3_9_z_8s r 0 h7)
    (cut6_0_z_9s r 3 h10)
    (cut6_3_z_us r 3 0 h18)
    (cut6_8_z_us r 3 6 h14)
    (cut6_9_z_8s r 3 h5)
    (cut8_0_z_9p r 6 h19)
    (cut8_3_z_us r 6 0 h17)
    (cut8_6_z_us r 6 3 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_3_z_up r 8 0 h21)
    (cut9_6_z_up r 8 3 h22)
    (cut9_8_z_up r 8 6 h23)

theorem seed23412 (r : Model) : Yes (asgn r) (seeds 23412) :=
  moveClause r 23412 (sparseMask 0x6501a604af04d907450791086908e3097d09d00ac10af930af30b53147314f31c1324b327d33f333f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6950 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6737 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h13)
    (cut0_6_10_us r 3 h11)
    (cut0_8_10_6s r h6)
    (cut0_10_z_8s r 10 h9)
    (cut3_0_z_10s r 0 h12)
    (cut3_6_z_us r 0 3 h16)
    (cut3_8_z_6s r 0 h8)
    (cut3_10_z_8s r 0 h7)
    (cut6_0_z_10s r 3 h10)
    (cut6_3_z_us r 3 0 h18)
    (cut6_8_z_us r 3 6 h14)
    (cut6_10_z_8s r 3 h5)
    (cut8_0_z_10p r 6 h19)
    (cut8_3_z_us r 6 0 h17)
    (cut8_6_z_us r 6 3 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_6_z_up r 8 3)
    (cut10_8_z_up r 8 6)

theorem seed23413 (r : Model) : Yes (asgn r) (seeds 23413) :=
  moveClause r 23413 (sparseMask 0xdd016d01c0030b03e2042304af04ea07030745079e0901096109d10ac10af930a130a7313f314331c931cd31e131e5324d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6738 r) rfl
  let h6 := neg h (eq6686 r) rfl
  let h7 := neg h (eq6684 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 6 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_6_z_us r 2 3 h16)
    (cut0_9_z_6s r 2 h11)
    (cut0_2_z_9s r 2 h13)
    (cut3_0_z_us r 0 2 h20)
    (cut3_6_z_us r 0 3 h15)
    (cut3_9_z_6s r 0 h5)
    (cut3_2_z_9s r 0 h8)
    (cut6_0_z_us r 3 2 h19)
    (cut6_3_z_us r 3 0 h17)
    (cut6_9_z_us r 3 6 h14)
    (cut6_2_z_9s r 3 h6)
    (cut9_0_z_up r 6 2 h21)
    (cut9_3_z_up r 6 0 h23)
    (cut9_6_z_up r 6 3 h24)
    (cut9_2_z_up r 6 9 h22)
    (cut2_0_9_us r 2 h12)
    (cut2_3_9_us r 0 h9)
    (cut2_6_9_us r 3 h7)
    (cut2_9_z_6s r 9 h10)

theorem seed23414 (r : Model) : Yes (asgn r) (seeds 23414) :=
  moveClause r 23414 (sparseMask 0x33016d01c004af04ea061b06d00745079e090109610ac10af93073307930e130fd3105324d328732893349337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_6_5_us r 3 h14)
    (cut0_9_5_6s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_6_z_us r 0 3 h18)
    (cut3_9_z_6s r 0 h11)
    (cut3_5_z_9s r 0 h10)
    (cut6_0_z_us r 3 5 h20)
    (cut6_3_z_us r 3 0 h19)
    (cut6_9_z_us r 3 6 h17)
    (cut6_5_z_9s r 3 h5)
    (cut9_0_z_up r 6 5 h21)
    (cut9_3_z_up r 6 0 h22)
    (cut9_6_z_up r 6 3 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut5_0_9_us r 5 h12)
    (cut5_3_9_us r 0 h9)
    (cut5_6_9_us r 3 h6)
    (cut5_9_z_6s r 9 h8)

theorem seed23415 (r : Model) : Yes (asgn r) (seeds 23415) :=
  moveClause r 23415 (sparseMask 0x5101aa01c004af04d804ea07450790079e087308f609010961096e0ac10af93097309d3133313b31b7324d329333fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTest r.q 0 3 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h13)
    (cut0_6_8_us r 3 h11)
    (cut0_9_8_6s r h6)
    (cut0_8_z_9s r 8 h9)
    (cut3_0_z_8s r 0 h12)
    (cut3_6_z_us r 0 3 h15)
    (cut3_9_z_6s r 0 h8)
    (cut3_8_z_9s r 0 h7)
    (cut6_0_z_8s r 3 h10)
    (cut6_3_z_us r 3 0 h16)
    (cut6_9_z_us r 3 6 h14)
    (cut6_8_z_9s r 3 h5)
    (cut9_0_z_up r 6 8 h18)
    (cut9_3_z_up r 6 0 h20)
    (cut9_6_z_up r 6 3 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_6_9_up r 3 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed23416 (r : Model) : Yes (asgn r) (seeds 23416) :=
  moveClause r 23416 (sparseMask 0x33016d04af06210745097509c70ac10af93073307930e13107310f324f329f32a1334d3389338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_6_5_us r 3 h14)
    (cut0_10_5_6s r h7)
    (cut0_5_z_10s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_6_z_us r 0 3 h18)
    (cut3_10_z_6s r 0 h11)
    (cut3_5_z_10s r 0 h10)
    (cut6_0_z_us r 3 5 h20)
    (cut6_3_z_us r 3 0 h19)
    (cut6_10_z_us r 3 6 h17)
    (cut6_5_z_10s r 3 h5)
    (cut10_0_z_up r 6 5)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_0_10_us r 5 h12)
    (cut5_3_10_us r 0 h9)
    (cut5_6_10_us r 3 h6)
    (cut5_10_z_6s r 10 h8)

theorem seed23417 (r : Model) : Yes (asgn r) (seeds 23417) :=
  moveClause r 23417 (sparseMask 0x4704af074507c7097509c709cd0ac10af9308b3091312931313185318d324f32a732a9340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 0 3 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h16)
    (cut0_6_7_us r 3 h14)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h12)
    (cut3_0_z_7s r 0 h15)
    (cut3_6_z_us r 0 3 h19)
    (cut3_10_z_6s r 0 h10)
    (cut3_7_z_10s r 0 h9)
    (cut6_0_z_7s r 3 h13)
    (cut6_3_z_us r 3 0 h20)
    (cut6_10_z_us r 3 6 h18)
    (cut6_7_z_10s r 3 h6)
    (cut10_0_z_up r 6 7)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h11)
    (cut7_3_10_us r 0 h8)
    (cut7_6_10_us r 3 h5)
    (cut7_10_z_us r 10 6 h17)

theorem seed23418 (r : Model) : Yes (asgn r) (seeds 23418) :=
  moveClause r 23418 (sparseMask 0x5b04af0745090f097509c70ac10af930a330a9313d314531f3324f32ad340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6739 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTest r.q 0 3 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_9_us r 0 h13)
    (cut0_6_9_us r 3 h11)
    (cut0_10_9_6s r h6)
    (cut0_9_z_10s r 9 h9)
    (cut3_0_z_9s r 0 h12)
    (cut3_6_z_us r 0 3 h15)
    (cut3_10_z_6s r 0 h8)
    (cut3_9_z_10s r 0 h7)
    (cut6_0_z_9s r 3 h10)
    (cut6_3_z_us r 3 0 h16)
    (cut6_10_z_us r 3 6 h14)
    (cut6_9_z_10s r 3 h5)
    (cut10_0_z_up r 6 9)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)

theorem seed23419 (r : Model) : Yes (asgn r) (seeds 23419) :=
  moveClause r 23419 (sparseMask 0x6900dd018f0201024502af0423043f04c5051505c707cb07df0807081b0a4f0ac10b030b2530bf30c13159315d32553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6618 r) rfl
  let h8 := neg h (eq6616 r) rfl
  let h9 := neg h (eq6540 r) rfl
  let h10 := neg h (eq6539 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 3 7 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h18)
    (cut0_7_z_us r 1 3 h14)
    (cut0_4_z_7s r 1 h10)
    (cut0_1_z_us r 1 4 h21)
    (cut3_0_z_us r 0 1 h23)
    (cut3_7_z_us r 0 3 h12)
    (cut3_4_z_7s r 0 h6)
    (cut3_1_z_us r 0 4 h20)
    (cut7_0_z_us r 3 1 h22)
    (cut7_3_z_us r 3 0 h16)
    (cut7_4_z_us r 3 7 h15)
    (cut7_1_z_us r 3 4 h19)
    (cut4_0_7_us r 1 h9)
    (cut4_3_7_us r 0 h5)
    (cut4_7_z_us r 7 3 h11)
    (cut4_1_7_us r 4 h7)
    (cut1_0_z_us r 4 1 h24)
    (cut1_3_z_us r 4 0 h17)
    (cut1_7_z_us r 4 3 h13)
    (cut1_4_z_7s r 4 h8)

theorem seed23420 (r : Model) : Yes (asgn r) (seeds 23420) :=
  moveClause r 23420 (sparseMask 0xdd018f01df02af042304c5060f06af07cb0807082d0a4f0ac10b03306f307530cf30d330e930ed30f1316131653259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h21)
    (cut0_7_z_us r 1 3 h18)
    (cut0_5_z_7s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut3_0_z_us r 0 1 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut3_5_z_7s r 0 h6)
    (cut3_1_z_5s r 0 h12)
    (cut7_0_z_us r 3 1 h23)
    (cut7_3_z_us r 3 0 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_1_z_us r 3 5 h22)
    (cut5_0_7_us r 1 h9)
    (cut5_3_7_us r 0 h5)
    (cut5_7_z_us r 7 3 h16)
    (cut5_1_7_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_3_5_us r 0 h13)
    (cut1_7_5_us r 3 h10)
    (cut1_5_z_7s r 5 h8)

theorem seed23421 (r : Model) : Yes (asgn r) (seeds 23421) :=
  moveClause r 23421 (sparseMask 0xdd018f02f303bd042304c5060f06af07cb0807082d09d10ac10b033071307730d130d530e930ef30f1316331673259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h21)
    (cut0_7_z_us r 2 3 h18)
    (cut0_5_z_7s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut3_0_z_us r 0 2 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut3_5_z_7s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut7_0_z_us r 3 2 h23)
    (cut7_3_z_us r 3 0 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_2_z_us r 3 5 h22)
    (cut5_0_7_us r 2 h9)
    (cut5_3_7_us r 0 h5)
    (cut5_7_z_us r 7 3 h16)
    (cut5_2_7_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_7_5_us r 3 h10)
    (cut2_5_z_7s r 5 h8)

theorem seed23422 (r : Model) : Yes (asgn r) (seeds 23422) :=
  moveClause r 23422 (sparseMask 0xdd018f042304c5050905c7060f06af07cb0807082d09fd0ac10b0330b730b930e930f1322f32313259325b32b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_7_z_us r 4 3 h18)
    (cut0_5_z_7s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut3_5_z_7s r 0 h9)
    (cut3_4_z_5s r 0 h11)
    (cut7_0_z_us r 3 4 h23)
    (cut7_3_z_us r 3 0 h21)
    (cut7_5_z_us r 3 7 h19)
    (cut7_4_z_us r 3 5 h20)
    (cut5_0_7_us r 4 h12)
    (cut5_3_7_us r 0 h8)
    (cut5_7_z_us r 7 3 h16)
    (cut5_4_7_us r 5 h5)
    (cut4_0_5_us r 4 h14)
    (cut4_3_5_us r 0 h10)
    (cut4_7_5_us r 3 h7)
    (cut4_5_z_7s r 5 h6)

theorem seed23423 (r : Model) : Yes (asgn r) (seeds 23423) :=
  moveClause r 23423 (sparseMask 0x3d016d018f04af04c5060f06af06e707810807082d083d0ac10b03307f308530e1312b32333259325b3351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_7_6_us r 3 h12)
    (cut0_5_6_7s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut3_0_z_6s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut3_5_z_7s r 0 h10)
    (cut3_6_z_5s r 0 h11)
    (cut7_0_z_us r 3 6 h23)
    (cut7_3_z_us r 3 0 h21)
    (cut7_5_z_us r 3 7 h20)
    (cut7_6_z_us r 3 5 h19)
    (cut5_0_7_6s r h5)
    (cut5_3_7_us r 0 h9)
    (cut5_7_z_us r 7 3 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_3_z_us r 5 0 h22)
    (cut6_7_z_us r 5 3 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed23424 (r : Model) : Yes (asgn r) (seeds 23424) :=
  moveClause r 23424 (sparseMask 0x5101ab04c504d9060f06af06c10807082d084b086508ef0ac10b033097309d30f53171317932373259325b335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h15)
    (cut0_7_8_us r 3 h12)
    (cut0_5_8_7s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut3_0_z_8s r 0 h14)
    (cut3_7_z_us r 0 3 h19)
    (cut3_5_z_7s r 0 h9)
    (cut3_8_z_5s r 0 h10)
    (cut7_0_z_8s r 3 h11)
    (cut7_3_z_us r 3 0 h23)
    (cut7_5_z_us r 3 7 h21)
    (cut7_8_z_us r 3 5 h16)
    (cut5_0_7_8s r h5)
    (cut5_3_7_us r 0 h8)
    (cut5_7_z_us r 7 3 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_3_z_us r 5 0 h22)
    (cut8_7_z_us r 5 3 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed23425 (r : Model) : Yes (asgn r) (seeds 23425) :=
  moveClause r 23425 (sparseMask 0x5b01c004c504ea060f06af06d00807082d085608fd09690ac10b0330a330a930ff317b318332393259325b335b343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6528 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h15)
    (cut0_7_9_us r 3 h12)
    (cut0_5_9_7s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut3_0_z_9s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut3_5_z_7s r 0 h9)
    (cut3_9_z_5s r 0 h10)
    (cut7_0_z_9s r 3 h11)
    (cut7_3_z_us r 3 0 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_9_z_us r 3 5 h16)
    (cut5_0_7_9s r h5)
    (cut5_3_7_us r 0 h8)
    (cut5_7_z_us r 7 3 h17)
    (cut5_9_7_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_3_z_up r 5 0 h22)
    (cut9_7_z_up r 5 3 h24)
    (cut9_5_z_up r 5 7 h23)

theorem seed23426 (r : Model) : Yes (asgn r) (seeds 23426) :=
  moveClause r 23426 (sparseMask 0xdd018f01e502af042304c506ed078107cb0807083d0a4f0ac10b03307b3081311131153129312d31313169316d325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h21)
    (cut0_7_z_us r 1 3 h18)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut3_0_z_us r 0 1 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut3_6_z_7s r 0 h6)
    (cut3_1_z_6s r 0 h12)
    (cut7_0_z_us r 3 1 h23)
    (cut7_3_z_us r 3 0 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_1_z_us r 3 6 h22)
    (cut6_0_7_us r 1 h9)
    (cut6_3_7_us r 0 h5)
    (cut6_7_z_us r 7 3 h16)
    (cut6_1_7_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_3_6_us r 0 h13)
    (cut1_7_6_us r 3 h10)
    (cut1_6_z_7s r 6 h8)

theorem seed23427 (r : Model) : Yes (asgn r) (seeds 23427) :=
  moveClause r 23427 (sparseMask 0xdd018f042304c5050f05c706ed078107cb0807083d09fd0ac10b0330bb30bd3129313132413243325d325f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_7_z_us r 4 3 h18)
    (cut0_6_z_7s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut3_6_z_7s r 0 h9)
    (cut3_4_z_6s r 0 h11)
    (cut7_0_z_us r 3 4 h23)
    (cut7_3_z_us r 3 0 h21)
    (cut7_6_z_us r 3 7 h19)
    (cut7_4_z_us r 3 6 h20)
    (cut6_0_7_us r 4 h12)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h16)
    (cut6_4_7_us r 6 h5)
    (cut4_0_6_us r 4 h14)
    (cut4_3_6_us r 0 h10)
    (cut4_7_6_us r 3 h7)
    (cut4_6_z_7s r 6 h6)

theorem seed23428 (r : Model) : Yes (asgn r) (seeds 23428) :=
  moveClause r 23428 (sparseMask 0x33018f04c5060906af06ed07810807083d0ac10b033073307930df30e730eb313132453247325d325f333f334133513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6859 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h18)
    (cut0_7_5_us r 3 h14)
    (cut0_6_5_7s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut3_0_z_5s r 0 h17)
    (cut3_7_z_us r 0 3 h20)
    (cut3_6_z_7s r 0 h10)
    (cut3_5_z_6s r 0 h12)
    (cut7_0_z_us r 3 5 h24)
    (cut7_3_z_us r 3 0 h23)
    (cut7_6_z_us r 3 7 h21)
    (cut7_5_z_us r 3 6 h22)
    (cut6_0_7_us r 5 h13)
    (cut6_3_7_us r 0 h9)
    (cut6_7_z_us r 7 3 h19)
    (cut6_5_7_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_3_6_us r 0 h11)
    (cut5_7_6_us r 3 h7)
    (cut5_6_z_7s r 6 h6)

theorem seed23429 (r : Model) : Yes (asgn r) (seeds 23429) :=
  moveClause r 23429 (sparseMask 0x5101ab04c504d906ed078107910807083d084b086908ef0ac10b033097309d313531713179324b325d325f33df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h15)
    (cut0_7_8_us r 3 h12)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut3_0_z_8s r 0 h14)
    (cut3_7_z_us r 0 3 h19)
    (cut3_6_z_7s r 0 h9)
    (cut3_8_z_6s r 0 h10)
    (cut7_0_z_8s r 3 h11)
    (cut7_3_z_us r 3 0 h23)
    (cut7_6_z_us r 3 7 h21)
    (cut7_8_z_us r 3 6 h16)
    (cut6_0_7_8s r h5)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed23430 (r : Model) : Yes (asgn r) (seeds 23430) :=
  moveClause r 23430 (sparseMask 0x5b01c004c504ea06ed0781079e0807083d0856090109690ac10b0330a330a9313f317b3183324d325d325f33e334473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6528 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h15)
    (cut0_7_9_us r 3 h12)
    (cut0_6_9_7s r h6)
    (cut0_9_z_6s r 9 h13)
    (cut3_0_z_9s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut3_6_z_7s r 0 h9)
    (cut3_9_z_6s r 0 h10)
    (cut7_0_z_9s r 3 h11)
    (cut7_3_z_us r 3 0 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_9_z_us r 3 6 h16)
    (cut6_0_7_9s r h5)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut6_9_7_us r 6 h7)
    (cut9_0_z_up r 6 9 h21)
    (cut9_3_z_up r 6 0 h22)
    (cut9_7_z_up r 6 3 h24)
    (cut9_6_z_up r 6 7 h23)

theorem seed23431 (r : Model) : Yes (asgn r) (seeds 23431) :=
  moveClause r 23431 (sparseMask 0xdd018f01ab030503d1042304c504d907cb0807084b086d08ef09d10ac10b033095309b317331773191319531b131b53261) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6748 r) rfl
  let h6 := neg h (eq6662 r) rfl
  let h7 := neg h (eq6660 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_7_z_us r 2 3 h17)
    (cut0_8_z_7s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_7_z_us r 0 3 h16)
    (cut3_8_z_7s r 0 h5)
    (cut3_2_z_8s r 0 h8)
    (cut7_0_z_us r 3 2 h23)
    (cut7_3_z_us r 3 0 h19)
    (cut7_8_z_us r 3 7 h14)
    (cut7_2_z_8s r 3 h6)
    (cut8_0_z_us r 7 2 h22)
    (cut8_3_z_us r 7 0 h18)
    (cut8_7_z_us r 7 3 h15)
    (cut8_2_z_us r 7 8 h21)
    (cut2_0_8_us r 2 h12)
    (cut2_3_8_us r 0 h9)
    (cut2_7_8_us r 3 h7)
    (cut2_8_z_7s r 8 h10)

theorem seed23432 (r : Model) : Yes (asgn r) (seeds 23432) :=
  moveClause r 23432 (sparseMask 0x33018f01ab04c504d9061506c10807084b086d08ef0ac10b033073307930eb30f330fb3261326f3271335733673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_7_5_us r 3 h14)
    (cut0_8_5_7s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_7_z_us r 0 3 h19)
    (cut3_8_z_7s r 0 h11)
    (cut3_5_z_8s r 0 h10)
    (cut7_0_z_us r 3 5 h24)
    (cut7_3_z_us r 3 0 h22)
    (cut7_8_z_us r 3 7 h17)
    (cut7_5_z_8s r 3 h5)
    (cut8_0_z_us r 7 5 h23)
    (cut8_3_z_us r 7 0 h21)
    (cut8_7_z_us r 7 3 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_3_8_us r 0 h9)
    (cut5_7_8_us r 3 h6)
    (cut5_8_z_7s r 8 h8)

theorem seed23433 (r : Model) : Yes (asgn r) (seeds 23433) :=
  moveClause r 23433 (sparseMask 0x3d018f01ab04c504d906f307910807084b086d08ef0ac10b03307f3085312b3133313b32613273327533df33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_7_6_us r 3 h14)
    (cut0_8_6_7s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut3_0_z_6s r 0 h15)
    (cut3_7_z_us r 0 3 h19)
    (cut3_8_z_7s r 0 h11)
    (cut3_6_z_8s r 0 h10)
    (cut7_0_z_us r 3 6 h24)
    (cut7_3_z_us r 3 0 h22)
    (cut7_8_z_us r 3 7 h17)
    (cut7_6_z_8s r 3 h5)
    (cut8_0_z_us r 7 6 h23)
    (cut8_3_z_us r 7 0 h21)
    (cut8_7_z_us r 7 3 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_0_8_us r 6 h12)
    (cut6_3_8_us r 0 h9)
    (cut6_7_8_us r 3 h6)
    (cut6_8_z_7s r 8 h8)

theorem seed23434 (r : Model) : Yes (asgn r) (seeds 23434) :=
  moveClause r 23434 (sparseMask 0xdd018f01c0042304c504ea052105ec07cb080708560905096909fd0ac10b0330c730c9317d32633283328532cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h18)
    (cut0_7_z_us r 4 3 h16)
    (cut0_9_z_7s r 4 h11)
    (cut0_4_z_9s r 4 h13)
    (cut3_0_z_us r 0 4 h20)
    (cut3_7_z_us r 0 3 h15)
    (cut3_9_z_7s r 0 h10)
    (cut3_4_z_9s r 0 h9)
    (cut7_0_z_us r 3 4 h19)
    (cut7_3_z_us r 3 0 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut7_4_z_9s r 3 h5)
    (cut9_0_z_up r 7 4 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_7_z_up r 7 3 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut4_0_9_us r 4 h12)
    (cut4_3_9_us r 0 h8)
    (cut4_7_9_us r 3 h6)
    (cut4_9_z_7s r 9 h7)

theorem seed23435 (r : Model) : Yes (asgn r) (seeds 23435) :=
  moveClause r 23435 (sparseMask 0x33018f01c004c504ea061b06d008070856090509690ac10b033073307930eb30fd3105326332873289335b337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_7_5_us r 3 h14)
    (cut0_9_5_7s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_7_z_us r 0 3 h18)
    (cut3_9_z_7s r 0 h11)
    (cut3_5_z_9s r 0 h10)
    (cut7_0_z_us r 3 5 h20)
    (cut7_3_z_us r 3 0 h19)
    (cut7_9_z_us r 3 7 h17)
    (cut7_5_z_9s r 3 h5)
    (cut9_0_z_up r 7 5 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_7_z_up r 7 3 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut5_0_9_us r 5 h12)
    (cut5_3_9_us r 0 h9)
    (cut5_7_9_us r 3 h6)
    (cut5_9_z_7s r 9 h8)

theorem seed23436 (r : Model) : Yes (asgn r) (seeds 23436) :=
  moveClause r 23436 (sparseMask 0x3d018f01c004c504ea06f9079e08070856090509690ac10b03307f3085312b313d31453263328b328d33e333f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_7_6_us r 3 h14)
    (cut0_9_6_7s r h7)
    (cut0_6_z_9s r 6 h13)
    (cut3_0_z_6s r 0 h15)
    (cut3_7_z_us r 0 3 h18)
    (cut3_9_z_7s r 0 h11)
    (cut3_6_z_9s r 0 h10)
    (cut7_0_z_us r 3 6 h20)
    (cut7_3_z_us r 3 0 h19)
    (cut7_9_z_us r 3 7 h17)
    (cut7_6_z_9s r 3 h5)
    (cut9_0_z_up r 7 6 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_7_z_up r 7 3 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_0_9_us r 6 h12)
    (cut6_3_9_us r 0 h9)
    (cut6_7_9_us r 3 h6)
    (cut6_9_z_7s r 9 h8)

theorem seed23437 (r : Model) : Yes (asgn r) (seeds 23437) :=
  moveClause r 23437 (sparseMask 0x5101aa01c004c504d804ea0807084a0856087308ee08f609050969096e0ac10b033097309d3171317931b7326332933453) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_7_8_us r 3 h10)
    (cut0_9_8_7s r h5)
    (cut0_8_z_9s r 8 h8)
    (cut3_0_z_8s r 0 h11)
    (cut3_7_z_us r 0 3 h14)
    (cut3_9_z_7s r 0 h7)
    (cut3_8_z_9s r 0 h6)
    (cut7_0_z_8s r 3 h9)
    (cut7_3_z_us r 3 0 h15)
    (cut7_9_z_us r 3 7 h13)
    (cut7_8_z_9p r 3 h22)
    (cut9_0_z_up r 7 8 h17)
    (cut9_3_z_up r 7 0 h19)
    (cut9_7_z_up r 7 3 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_3_9_up r 0 h18)
    (cut8_7_9_up r 3 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed23438 (r : Model) : Yes (asgn r) (seeds 23438) :=
  moveClause r 23438 (sparseMask 0xdd018f042304c5052707cb0807097909cd09fd0ac10b0330cb30cd31873265329b329d32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h18)
    (cut0_7_z_us r 4 3 h16)
    (cut0_10_z_7s r 4 h11)
    (cut0_4_z_10s r 4 h13)
    (cut3_0_z_us r 0 4 h20)
    (cut3_7_z_us r 0 3 h15)
    (cut3_10_z_7s r 0 h10)
    (cut3_4_z_10s r 0 h9)
    (cut7_0_z_us r 3 4 h19)
    (cut7_3_z_us r 3 0 h17)
    (cut7_10_z_us r 3 7 h14)
    (cut7_4_z_10s r 3 h5)
    (cut10_0_z_up r 7 4)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut4_0_10_us r 4 h12)
    (cut4_3_10_us r 0 h8)
    (cut4_7_10_us r 3 h6)
    (cut4_10_z_7s r 10 h7)

theorem seed23439 (r : Model) : Yes (asgn r) (seeds 23439) :=
  moveClause r 23439 (sparseMask 0x33018f04c506210807097909cd0ac10b033073307930eb3107310f3265329f32a1335f338f33913393) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6901 r) rfl
  let h6 := neg h (eq6900 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h16)
    (cut0_7_5_us r 3 h14)
    (cut0_10_5_7s r h7)
    (cut0_5_z_10s r 5 h13)
    (cut3_0_z_5s r 0 h15)
    (cut3_7_z_us r 0 3 h18)
    (cut3_10_z_7s r 0 h11)
    (cut3_5_z_10s r 0 h10)
    (cut7_0_z_us r 3 5 h20)
    (cut7_3_z_us r 3 0 h19)
    (cut7_10_z_us r 3 7 h17)
    (cut7_5_z_10s r 3 h5)
    (cut10_0_z_up r 7 5)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut5_0_10_us r 5 h12)
    (cut5_3_10_us r 0 h9)
    (cut5_7_10_us r 3 h6)
    (cut5_10_z_7s r 10 h8)

theorem seed23440 (r : Model) : Yes (asgn r) (seeds 23440) :=
  moveClause r 23440 (sparseMask 0x3d018f04c506ff0807097909cd0ac10b03307f3085312b3147314f326532a332a533e7340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h16)
    (cut0_7_6_us r 3 h14)
    (cut0_10_6_7s r h7)
    (cut0_6_z_10s r 6 h13)
    (cut3_0_z_6s r 0 h15)
    (cut3_7_z_us r 0 3 h18)
    (cut3_10_z_7s r 0 h11)
    (cut3_6_z_10s r 0 h10)
    (cut7_0_z_us r 3 6 h20)
    (cut7_3_z_us r 3 0 h19)
    (cut7_10_z_us r 3 7 h17)
    (cut7_6_z_10s r 3 h5)
    (cut10_0_z_up r 7 6)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h12)
    (cut6_3_10_us r 0 h9)
    (cut6_7_10_us r 3 h6)
    (cut6_10_z_7s r 10 h8)

theorem seed23441 (r : Model) : Yes (asgn r) (seeds 23441) :=
  moveClause r 23441 (sparseMask 0x5101a604c504d608070848087908ec097909cd09d00ac10b033097309d3171317931bf326532ab3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_7_8_us r 3 h10)
    (cut0_10_8_7s r h5)
    (cut0_8_z_10s r 8 h8)
    (cut3_0_z_8s r 0 h11)
    (cut3_7_z_us r 0 3 h14)
    (cut3_10_z_7s r 0 h7)
    (cut3_8_z_10s r 0 h6)
    (cut7_0_z_8s r 3 h9)
    (cut7_3_z_us r 3 0 h15)
    (cut7_10_z_us r 3 7 h13)
    (cut7_8_z_10p r 3 h19)
    (cut10_0_z_up r 7 8)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h16)
    (cut8_3_10_up r 0 h17)
    (cut8_7_10_up r 3 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed23442 (r : Model) : Yes (asgn r) (seeds 23442) :=
  moveClause r 23442 (sparseMask 0xdd011701ab01f102c30423047d04d9052b057f05db087d088f08b308c509fd0a0d0ac10b0b30933099318f31933197319b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6649 r) rfl
  let h6 := neg h (eq6647 r) rfl
  let h7 := neg h (eq6645 r) rfl
  let h8 := neg h (eq6643 r) rfl
  let h9 := neg h (eq6520 r) rfl
  let h10 := neg h (eq6517 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_z_us r 4 0 h20)
    (cut0_8_z_us r 4 3 h14)
    (cut0_1_z_8s r 4 h10)
    (cut0_4_z_us r 4 1 h17)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h12)
    (cut3_1_z_8s r 0 h7)
    (cut3_4_z_us r 0 1 h16)
    (cut8_0_z_us r 3 4 h22)
    (cut8_3_z_us r 3 0 h18)
    (cut8_1_z_us r 3 8 h21)
    (cut8_4_z_us r 3 1 h15)
    (cut1_0_8_us r 4 h9)
    (cut1_3_8_us r 0 h8)
    (cut1_8_z_us r 8 3 h13)
    (cut1_4_8_us r 1 h6)
    (cut4_0_z_us r 1 4 h23)
    (cut4_3_z_us r 1 0 h19)
    (cut4_8_z_us r 1 3 h11)
    (cut4_1_z_8s r 1 h5)

theorem seed23443 (r : Model) : Yes (asgn r) (seeds 23443) :=
  moveClause r 23443 (sparseMask 0xdd011701ab030503d10423047d04d9052b057f05db087d08a108b308c509fd0a7d0ac10b0b3095309b319131953199319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6650 r) rfl
  let h6 := neg h (eq6648 r) rfl
  let h7 := neg h (eq6646 r) rfl
  let h8 := neg h (eq6644 r) rfl
  let h9 := neg h (eq6521 r) rfl
  let h10 := neg h (eq6518 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_z_us r 4 0 h20)
    (cut0_8_z_us r 4 3 h14)
    (cut0_2_z_8s r 4 h10)
    (cut0_4_z_us r 4 2 h17)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h12)
    (cut3_2_z_8s r 0 h7)
    (cut3_4_z_us r 0 2 h16)
    (cut8_0_z_us r 3 4 h22)
    (cut8_3_z_us r 3 0 h18)
    (cut8_2_z_us r 3 8 h21)
    (cut8_4_z_us r 3 2 h15)
    (cut2_0_8_us r 4 h9)
    (cut2_3_8_us r 0 h8)
    (cut2_8_z_us r 8 3 h13)
    (cut2_4_8_us r 2 h6)
    (cut4_0_z_us r 2 4 h23)
    (cut4_3_z_us r 2 0 h19)
    (cut4_8_z_us r 2 3 h11)
    (cut4_2_z_8s r 2 h5)

theorem seed23444 (r : Model) : Yes (asgn r) (seeds 23444) :=
  moveClause r 23444 (sparseMask 0xa300dd01ab0315035303d10423045b04d9051b05db087d08a108b308c509d10ac10b0b0b3330c330c53199319d326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6650 r) rfl
  let h8 := neg h (eq6648 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 3 8 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_8_z_us r 2 3 h14)
    (cut0_4_z_8s r 2 h10)
    (cut0_2_z_us r 2 4 h21)
    (cut3_0_z_us r 0 2 h23)
    (cut3_8_z_us r 0 3 h12)
    (cut3_4_z_8s r 0 h6)
    (cut3_2_z_us r 0 4 h20)
    (cut8_0_z_us r 3 2 h22)
    (cut8_3_z_us r 3 0 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut8_2_z_us r 3 4 h19)
    (cut4_0_8_us r 2 h9)
    (cut4_3_8_us r 0 h5)
    (cut4_8_z_us r 8 3 h11)
    (cut4_2_8_us r 4 h7)
    (cut2_0_z_us r 4 2 h24)
    (cut2_3_z_us r 4 0 h17)
    (cut2_8_z_us r 4 3 h13)
    (cut2_4_z_8s r 4 h8)

theorem seed23445 (r : Model) : Yes (asgn r) (seeds 23445) :=
  moveClause r 23445 (sparseMask 0x33014501ab049704d9051b05db0625066d06c108b308c508d50ac10b0b0b4d3073307930f5326b326d32d332d533333335) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6854 r) rfl
  let h6 := neg h (eq6853 r) rfl
  let h7 := neg h (eq6806 r) rfl
  let h8 := neg h (eq6805 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 3 8 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_5_us r 0 h13)
    (cut0_8_5_us r 3 h11)
    (cut0_4_5_8s r h6)
    (cut0_5_z_us r 5 4 h19)
    (cut3_0_z_5s r 0 h12)
    (cut3_8_z_us r 0 3 h16)
    (cut3_4_z_8s r 0 h10)
    (cut3_5_z_us r 0 4 h18)
    (cut8_0_z_us r 3 5 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_5_z_us r 3 4 h17)
    (cut4_0_8_5s r h5)
    (cut4_3_8_us r 0 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_5_8_us r 4 h8)
    (cut5_0_z_us r 4 5 h24)
    (cut5_3_z_us r 4 0 h22)
    (cut5_8_z_us r 4 3 h14)
    (cut5_4_z_8s r 4 h7)

theorem seed23446 (r : Model) : Yes (asgn r) (seeds 23446) :=
  moveClause r 23446 (sparseMask 0x47018f01ab04c504d9051b05db07cb0807084b08b308c508ef0ac10b0b0b63308b30913173326b326d32db32dd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h13)
    (cut0_8_7_us r 3 h11)
    (cut0_4_7_8s r h6)
    (cut0_7_z_us r 7 4 h19)
    (cut3_0_z_7s r 0 h12)
    (cut3_8_z_us r 0 3 h16)
    (cut3_4_z_8s r 0 h10)
    (cut3_7_z_us r 0 4 h18)
    (cut8_0_z_us r 3 7 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_7_z_us r 3 4 h17)
    (cut4_0_8_7s r h5)
    (cut4_3_8_us r 0 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_7_8_us r 4 h8)
    (cut7_0_z_us r 4 7 h24)
    (cut7_3_z_us r 4 0 h22)
    (cut7_8_z_us r 4 3 h14)
    (cut7_4_z_8s r 4 h7)

theorem seed23447 (r : Model) : Yes (asgn r) (seeds 23447) :=
  moveClause r 23447 (sparseMask 0xdd01ab02f303d1042304d9061506c1087d08b308d509d10ac10b0b3071307730d130d530f330f930fb31a131a5326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h21)
    (cut0_8_z_us r 2 3 h18)
    (cut0_5_z_8s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut3_0_z_us r 0 2 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_5_z_8s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut8_0_z_us r 3 2 h23)
    (cut8_3_z_us r 3 0 h20)
    (cut8_5_z_us r 3 8 h19)
    (cut8_2_z_us r 3 5 h22)
    (cut5_0_8_us r 2 h9)
    (cut5_3_8_us r 0 h5)
    (cut5_8_z_us r 8 3 h16)
    (cut5_2_8_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_8_5_us r 3 h10)
    (cut2_5_z_8s r 5 h8)

theorem seed23448 (r : Model) : Yes (asgn r) (seeds 23448) :=
  moveClause r 23448 (sparseMask 0xdd01ab042304d9050905db061506c1087d08b308d509fd0ac10b0b30b730b930f330fb322f3231326f327132b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_8_z_us r 4 3 h18)
    (cut0_5_z_8s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_5_z_8s r 0 h9)
    (cut3_4_z_5s r 0 h11)
    (cut8_0_z_us r 3 4 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_5_z_us r 3 8 h19)
    (cut8_4_z_us r 3 5 h20)
    (cut5_0_8_us r 4 h12)
    (cut5_3_8_us r 0 h8)
    (cut5_8_z_us r 8 3 h16)
    (cut5_4_8_us r 5 h5)
    (cut4_0_5_us r 4 h14)
    (cut4_3_5_us r 0 h10)
    (cut4_8_5_us r 3 h7)
    (cut4_5_z_8s r 5 h6)

theorem seed23449 (r : Model) : Yes (asgn r) (seeds 23449) :=
  moveClause r 23449 (sparseMask 0x3d016d01ab04af04d9061506c106e7079108b308d508e30ac10b0b307f308530e131353233326f32713363336533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_8_6_us r 3 h12)
    (cut0_5_6_8s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut3_0_z_6s r 0 h14)
    (cut3_8_z_us r 0 3 h18)
    (cut3_5_z_8s r 0 h10)
    (cut3_6_z_5s r 0 h11)
    (cut8_0_z_us r 3 6 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_5_z_us r 3 8 h20)
    (cut8_6_z_us r 3 5 h19)
    (cut5_0_8_6s r h5)
    (cut5_3_8_us r 0 h9)
    (cut5_8_z_us r 8 3 h17)
    (cut5_6_8_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_3_z_us r 5 0 h22)
    (cut6_8_z_us r 5 3 h16)
    (cut6_5_z_8s r 5 h7)

theorem seed23450 (r : Model) : Yes (asgn r) (seeds 23450) :=
  moveClause r 23450 (sparseMask 0x47018f01ab04c504d9061506c107b1084b08b308d508ef0ac10b0b308b309130eb31733235326f32713369336b34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_8_7_us r 3 h12)
    (cut0_5_7_8s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_8_z_us r 0 3 h18)
    (cut3_5_z_8s r 0 h10)
    (cut3_7_z_5s r 0 h11)
    (cut8_0_z_us r 3 7 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_5_z_us r 3 8 h20)
    (cut8_7_z_us r 3 5 h19)
    (cut5_0_8_7s r h5)
    (cut5_3_8_us r 0 h9)
    (cut5_8_z_us r 8 3 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_0_z_us r 5 7 h24)
    (cut7_3_z_us r 5 0 h22)
    (cut7_8_z_us r 5 3 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed23451 (r : Model) : Yes (asgn r) (seeds 23451) :=
  moveClause r 23451 (sparseMask 0x5b01aa01c004d904ea061506c106d008b308d508f608fd096e0ac10b0b30a330a930ff31b73239326f3271336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_8_9_us r 3 h11)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut3_0_z_9s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut3_5_z_8s r 0 h9)
    (cut3_9_z_5s r 0 h10)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut5_0_8_9s r h5)
    (cut5_3_8_us r 0 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_0_z_up r 5 9 h20)
    (cut9_3_z_up r 5 0 h21)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed23452 (r : Model) : Yes (asgn r) (seeds 23452) :=
  moveClause r 23452 (sparseMask 0x6501a604d9061506c108b308d5097109d00ac10b0b30af30b5310931bf323b326f3271337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h14)
    (cut0_8_10_us r 3 h11)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut3_0_z_10s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut3_5_z_8s r 0 h9)
    (cut3_10_z_5s r 0 h10)
    (cut8_0_z_10p r 3 h19)
    (cut8_3_z_us r 3 0 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut5_0_8_10s r h5)
    (cut5_3_8_us r 0 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed23453 (r : Model) : Yes (asgn r) (seeds 23453) :=
  moveClause r 23453 (sparseMask 0xdd01ab01e502c3042304d906f30791087d08b308e30a4f0ac10b0b307b30813111311531333137313b31a731ab32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h21)
    (cut0_8_z_us r 1 3 h18)
    (cut0_6_z_8s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut3_0_z_us r 0 1 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_6_z_8s r 0 h6)
    (cut3_1_z_6s r 0 h12)
    (cut8_0_z_us r 3 1 h23)
    (cut8_3_z_us r 3 0 h20)
    (cut8_6_z_us r 3 8 h19)
    (cut8_1_z_us r 3 6 h22)
    (cut6_0_8_us r 1 h9)
    (cut6_3_8_us r 0 h5)
    (cut6_8_z_us r 8 3 h16)
    (cut6_1_8_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_3_6_us r 0 h13)
    (cut1_8_6_us r 3 h10)
    (cut1_6_z_8s r 6 h8)

theorem seed23454 (r : Model) : Yes (asgn r) (seeds 23454) :=
  moveClause r 23454 (sparseMask 0xdd01ab02f903d1042304d906f30791087d08b308e309d10ac10b0b307d30833113311731333139313b31a931ad32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6656 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h21)
    (cut0_8_z_us r 2 3 h18)
    (cut0_6_z_8s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut3_0_z_us r 0 2 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_6_z_8s r 0 h6)
    (cut3_2_z_6s r 0 h12)
    (cut8_0_z_us r 3 2 h23)
    (cut8_3_z_us r 3 0 h20)
    (cut8_6_z_us r 3 8 h19)
    (cut8_2_z_us r 3 6 h22)
    (cut6_0_8_us r 2 h9)
    (cut6_3_8_us r 0 h5)
    (cut6_8_z_us r 8 3 h16)
    (cut6_2_8_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_3_6_us r 0 h13)
    (cut2_8_6_us r 3 h10)
    (cut2_6_z_8s r 6 h8)

theorem seed23455 (r : Model) : Yes (asgn r) (seeds 23455) :=
  moveClause r 23455 (sparseMask 0xdd01ab042304d9050f05db06f30791087d08b308e309fd0ac10b0b30bb30bd3133313b324132433273327532bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_8_z_us r 4 3 h18)
    (cut0_6_z_8s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_6_z_8s r 0 h9)
    (cut3_4_z_6s r 0 h11)
    (cut8_0_z_us r 3 4 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_6_z_us r 3 8 h19)
    (cut8_4_z_us r 3 6 h20)
    (cut6_0_8_us r 4 h12)
    (cut6_3_8_us r 0 h8)
    (cut6_8_z_us r 8 3 h16)
    (cut6_4_8_us r 6 h5)
    (cut4_0_6_us r 4 h14)
    (cut4_3_6_us r 0 h10)
    (cut4_8_6_us r 3 h7)
    (cut4_6_z_8s r 6 h6)

theorem seed23456 (r : Model) : Yes (asgn r) (seeds 23456) :=
  moveClause r 23456 (sparseMask 0x3301ab04d9060906c106f3079108b308e30ac10b0b3073307930df30e730f5313b32453247327332753343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h18)
    (cut0_8_5_us r 3 h14)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut3_0_z_5s r 0 h17)
    (cut3_8_z_us r 0 3 h20)
    (cut3_6_z_8s r 0 h10)
    (cut3_5_z_6s r 0 h12)
    (cut8_0_z_us r 3 5 h24)
    (cut8_3_z_us r 3 0 h23)
    (cut8_6_z_us r 3 8 h21)
    (cut8_5_z_us r 3 6 h22)
    (cut6_0_8_us r 5 h13)
    (cut6_3_8_us r 0 h9)
    (cut6_8_z_us r 8 3 h19)
    (cut6_5_8_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_3_6_us r 0 h11)
    (cut5_8_6_us r 3 h7)
    (cut5_6_z_8s r 6 h6)

theorem seed23457 (r : Model) : Yes (asgn r) (seeds 23457) :=
  moveClause r 23457 (sparseMask 0x47018f01ab04c504d906f3079107b5084b08b308e308ef0ac10b0b308b3091312b317332493273327533eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_8_7_us r 3 h12)
    (cut0_6_7_8s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_8_z_us r 0 3 h18)
    (cut3_6_z_8s r 0 h10)
    (cut3_7_z_6s r 0 h11)
    (cut8_0_z_us r 3 7 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_6_z_us r 3 8 h20)
    (cut8_7_z_us r 3 6 h19)
    (cut6_0_8_7s r h5)
    (cut6_3_8_us r 0 h9)
    (cut6_8_z_us r 8 3 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_0_z_us r 6 7 h24)
    (cut7_3_z_us r 6 0 h22)
    (cut7_8_z_us r 6 3 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed23458 (r : Model) : Yes (asgn r) (seeds 23458) :=
  moveClause r 23458 (sparseMask 0x5b01aa01c004d904ea06f30791079e08b308e308f60901096e0ac10b0b30a330a9313f31b7324d3273327533f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_8_9_us r 3 h11)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut3_0_z_9s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut3_6_z_8s r 0 h9)
    (cut3_9_z_6s r 0 h10)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_3_8_us r 0 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_0_z_up r 6 9 h20)
    (cut9_3_z_up r 6 0 h21)
    (cut9_8_z_up r 6 3 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed23459 (r : Model) : Yes (asgn r) (seeds 23459) :=
  moveClause r 23459 (sparseMask 0xdd01ab01eb02c3042304d907bb084b087d08b308ef0a4f0ac10b0b3087308d3151315531713175317931af31b332773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 8 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h21)
    (cut0_8_z_us r 1 3 h18)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut3_0_z_us r 0 1 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_7_z_8s r 0 h6)
    (cut3_1_z_7s r 0 h12)
    (cut8_0_z_us r 3 1 h23)
    (cut8_3_z_us r 3 0 h20)
    (cut8_7_z_us r 3 8 h19)
    (cut8_1_z_us r 3 7 h22)
    (cut7_0_8_us r 1 h9)
    (cut7_3_8_us r 0 h5)
    (cut7_8_z_us r 8 3 h16)
    (cut7_1_8_us r 7 h7)
    (cut1_0_7_us r 1 h14)
    (cut1_3_7_us r 0 h13)
    (cut1_8_7_us r 3 h10)
    (cut1_7_z_8s r 7 h8)

theorem seed23460 (r : Model) : Yes (asgn r) (seeds 23460) :=
  moveClause r 23460 (sparseMask 0xdd01ab042304d9051505db07bb084b087d08b308ef09fd0ac10b0b30bf30c131713179325532573277327932cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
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
  fiveTest r.q 0 3 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h22)
    (cut0_8_z_us r 4 3 h18)
    (cut0_7_z_8s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut3_0_z_us r 0 4 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut3_7_z_8s r 0 h9)
    (cut3_4_z_7s r 0 h11)
    (cut8_0_z_us r 3 4 h23)
    (cut8_3_z_us r 3 0 h21)
    (cut8_7_z_us r 3 8 h19)
    (cut8_4_z_us r 3 7 h20)
    (cut7_0_8_us r 4 h12)
    (cut7_3_8_us r 0 h8)
    (cut7_8_z_us r 8 3 h16)
    (cut7_4_8_us r 7 h5)
    (cut4_0_7_us r 4 h14)
    (cut4_3_7_us r 0 h10)
    (cut4_8_7_us r 3 h7)
    (cut4_7_z_8s r 7 h6)

theorem seed23461 (r : Model) : Yes (asgn r) (seeds 23461) :=
  moveClause r 23461 (sparseMask 0x3301ab04d9060f06c107bb084b08b308ef0ac10b0b3073307930e930f130f531793259325b32773279335533573369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h18)
    (cut0_8_5_us r 3 h14)
    (cut0_7_5_8s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut3_0_z_5s r 0 h17)
    (cut3_8_z_us r 0 3 h20)
    (cut3_7_z_8s r 0 h10)
    (cut3_5_z_7s r 0 h12)
    (cut8_0_z_us r 3 5 h24)
    (cut8_3_z_us r 3 0 h23)
    (cut8_7_z_us r 3 8 h21)
    (cut8_5_z_us r 3 7 h22)
    (cut7_0_8_us r 5 h13)
    (cut7_3_8_us r 0 h9)
    (cut7_8_z_us r 8 3 h19)
    (cut7_5_8_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_3_7_us r 0 h11)
    (cut5_8_7_us r 3 h7)
    (cut5_7_z_8s r 7 h6)

theorem seed23462 (r : Model) : Yes (asgn r) (seeds 23462) :=
  moveClause r 23462 (sparseMask 0x3d01ab04d906ed079107bb084b08b308ef0ac10b0b307f30853129313131353179325d325f3277327933dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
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
  fiveTest r.q 0 3 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h18)
    (cut0_8_6_us r 3 h14)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut3_0_z_6s r 0 h17)
    (cut3_8_z_us r 0 3 h20)
    (cut3_7_z_8s r 0 h10)
    (cut3_6_z_7s r 0 h12)
    (cut8_0_z_us r 3 6 h24)
    (cut8_3_z_us r 3 0 h23)
    (cut8_7_z_us r 3 8 h21)
    (cut8_6_z_us r 3 7 h22)
    (cut7_0_8_us r 6 h13)
    (cut7_3_8_us r 0 h9)
    (cut7_8_z_us r 8 3 h19)
    (cut7_6_8_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_3_7_us r 0 h11)
    (cut6_8_7_us r 3 h7)
    (cut6_7_z_8s r 7 h6)

theorem seed23463 (r : Model) : Yes (asgn r) (seeds 23463) :=
  moveClause r 23463 (sparseMask 0x5b018e01aa01c004d904ea07bb084b085608b308ef08f609050968096e0ac10b0b30a330a9317d31b73263327732793483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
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
  fiveTest r.q 0 3 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_8_9_us r 3 h9)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut3_0_z_9s r 0 h11)
    (cut3_8_z_us r 0 3 h14)
    (cut3_7_z_8s r 0 h7)
    (cut3_9_z_7s r 0 h8)
    (cut8_0_z_9p r 3 h18)
    (cut8_3_z_us r 3 0 h16)
    (cut8_7_z_us r 3 8 h15)
    (cut8_9_z_up r 3 7 h24)
    (cut7_0_8_9p r h17)
    (cut7_3_8_us r 0 h6)
    (cut7_8_z_us r 8 3 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_0_z_up r 7 9 h19)
    (cut9_3_z_up r 7 0 h20)
    (cut9_8_z_up r 7 3 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed23464 (r : Model) : Yes (asgn r) (seeds 23464) :=
  moveClause r 23464 (sparseMask 0x65018a01a604d907bb084b08b308ef097909cc09d00ac10b0b30af30b5318731bf3265327732793485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTest r.q 0 3 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_8_10_us r 3 h9)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut3_0_z_10s r 0 h11)
    (cut3_8_z_us r 0 3 h14)
    (cut3_7_z_8s r 0 h7)
    (cut3_10_z_7s r 0 h8)
    (cut8_0_z_10p r 3 h18)
    (cut8_3_z_us r 3 0 h16)
    (cut8_7_z_us r 3 8 h15)
    (cut8_10_z_up r 3 7 h20)
    (cut7_0_8_10p r h17)
    (cut7_3_8_us r 0 h6)
    (cut7_8_z_us r 8 3 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)

theorem seed23465 (r : Model) : Yes (asgn r) (seeds 23465) :=
  moveClause r 23465 (sparseMask 0xdd01ab01c0042304d904ea052105da05ec087d08b308f60909096e09fd0ac10b0b30c730c931b9327b3283328532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h16)
    (cut0_8_z_us r 4 3 h14)
    (cut0_9_z_8s r 4 h10)
    (cut0_4_z_9s r 4 h12)
    (cut3_0_z_us r 0 4 h18)
    (cut3_8_z_us r 0 3 h13)
    (cut3_9_z_8s r 0 h9)
    (cut3_4_z_9s r 0 h8)
    (cut8_0_z_us r 3 4 h17)
    (cut8_3_z_us r 3 0 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut8_4_z_9p r 3 h21)
    (cut9_0_z_up r 8 4 h19)
    (cut9_3_z_up r 8 0 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut4_0_9_us r 4 h11)
    (cut4_3_9_us r 0 h7)
    (cut4_8_9_us r 3 h5)
    (cut4_9_z_8s r 9 h6)

theorem seed23466 (r : Model) : Yes (asgn r) (seeds 23466) :=
  moveClause r 23466 (sparseMask 0x3301ab01c004d904ea061b06c006d008b308f60909096e0ac10b0b3073307930f530fd3105327b32873289336f33813383) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6893 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_8_5_us r 3 h13)
    (cut0_9_5_8s r h6)
    (cut0_5_z_9s r 5 h12)
    (cut3_0_z_5s r 0 h14)
    (cut3_8_z_us r 0 3 h16)
    (cut3_9_z_8s r 0 h10)
    (cut3_5_z_9s r 0 h9)
    (cut8_0_z_us r 3 5 h18)
    (cut8_3_z_us r 3 0 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut8_5_z_9p r 3 h21)
    (cut9_0_z_up r 8 5 h19)
    (cut9_3_z_up r 8 0 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_5_z_up r 8 9 h22)
    (cut5_0_9_us r 5 h11)
    (cut5_3_9_us r 0 h8)
    (cut5_8_9_us r 3 h5)
    (cut5_9_z_8s r 9 h7)

theorem seed23467 (r : Model) : Yes (asgn r) (seeds 23467) :=
  moveClause r 23467 (sparseMask 0x3d01ab01c004d904ea06f90790079e08b308f60909096e0ac10b0b307f30853135313d3145327b328b328d33f133fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_8_6_us r 3 h13)
    (cut0_9_6_8s r h6)
    (cut0_6_z_9s r 6 h12)
    (cut3_0_z_6s r 0 h14)
    (cut3_8_z_us r 0 3 h16)
    (cut3_9_z_8s r 0 h10)
    (cut3_6_z_9s r 0 h9)
    (cut8_0_z_us r 3 6 h18)
    (cut8_3_z_us r 3 0 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut8_6_z_9p r 3 h21)
    (cut9_0_z_up r 8 6 h19)
    (cut9_3_z_up r 8 0 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_6_z_up r 8 9 h22)
    (cut6_0_9_us r 6 h11)
    (cut6_3_9_us r 0 h8)
    (cut6_8_9_us r 3 h5)
    (cut6_9_z_8s r 9 h7)

theorem seed23468 (r : Model) : Yes (asgn r) (seeds 23468) :=
  moveClause r 23468 (sparseMask 0xdd01ab042304d9052705d8087d08b3097d09d009fd0ac10b0b30cb30cd31c1327d329b329d32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h16)
    (cut0_8_z_us r 4 3 h14)
    (cut0_10_z_8s r 4 h10)
    (cut0_4_z_10s r 4 h12)
    (cut3_0_z_us r 0 4 h18)
    (cut3_8_z_us r 0 3 h13)
    (cut3_10_z_8s r 0 h9)
    (cut3_4_z_10s r 0 h8)
    (cut8_0_z_us r 3 4 h17)
    (cut8_3_z_us r 3 0 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h19)
    (cut10_0_z_up r 8 4)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut4_0_10_us r 4 h11)
    (cut4_3_10_us r 0 h7)
    (cut4_8_10_us r 3 h5)
    (cut4_10_z_8s r 10 h6)

theorem seed23469 (r : Model) : Yes (asgn r) (seeds 23469) :=
  moveClause r 23469 (sparseMask 0x3d01ab04d906ff078e08b3097d09d00ac10b0b307f308531353147314f327d32a332a533f5340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_8_6_us r 3 h13)
    (cut0_10_6_8s r h6)
    (cut0_6_z_10s r 6 h12)
    (cut3_0_z_6s r 0 h14)
    (cut3_8_z_us r 0 3 h16)
    (cut3_10_z_8s r 0 h10)
    (cut3_6_z_10s r 0 h9)
    (cut8_0_z_us r 3 6 h18)
    (cut8_3_z_us r 3 0 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_6_z_10p r 3 h19)
    (cut10_0_z_up r 8 6)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)
    (cut10_6_z_up r 8 10)
    (cut6_0_10_us r 6 h11)
    (cut6_3_10_us r 0 h8)
    (cut6_8_10_us r 3 h5)
    (cut6_10_z_8s r 10 h7)

theorem seed23470 (r : Model) : Yes (asgn r) (seeds 23470) :=
  moveClause r 23470 (sparseMask 0x4701ab04d907c7084808b308ec097d09cc09d00ac10b0b308b309131733185318d327d32a732a93457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h13)
    (cut0_8_7_us r 3 h11)
    (cut0_10_7_8s r h5)
    (cut0_7_z_10s r 7 h10)
    (cut3_0_z_7s r 0 h12)
    (cut3_8_z_us r 0 3 h14)
    (cut3_10_z_8s r 0 h8)
    (cut3_7_z_10s r 0 h7)
    (cut8_0_z_us r 3 7 h16)
    (cut8_3_z_us r 3 0 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_7_z_10p r 3 h17)
    (cut10_0_z_up r 8 7)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut7_0_10_us r 7 h9)
    (cut7_3_10_us r 0 h6)
    (cut7_8_10_up r 3 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed23471 (r : Model) : Yes (asgn r) (seeds 23471) :=
  moveClause r 23471 (sparseMask 0x5b01aa04d908b3090f097d09d00ac10b0b30a330a931b731f3327d32ad3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_9_us r 0 h11)
    (cut0_8_9_us r 3 h9)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h8)
    (cut3_0_z_9s r 0 h10)
    (cut3_8_z_us r 0 3 h12)
    (cut3_10_z_8s r 0 h7)
    (cut3_9_z_10s r 0 h6)
    (cut8_0_z_9p r 3 h14)
    (cut8_3_z_us r 3 0 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut8_9_z_10p r 3)
    (cut10_0_z_up r 8 9)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed23472 (r : Model) : Yes (asgn r) (seeds 23472) :=
  moveClause r 23472 (sparseMask 0xa300dd01c00315035303e20423045b04ea052105ec0913092f093d094b09d10ac10b110b3330c730c931d131d532833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 3 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h16)
    (cut0_9_z_us r 2 3 h14)
    (cut0_4_z_9s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut3_0_z_us r 0 2 h19)
    (cut3_9_z_us r 0 3 h12)
    (cut3_4_z_9s r 0 h6)
    (cut3_2_z_us r 0 4 h17)
    (cut9_0_z_up r 3 2 h21)
    (cut9_3_z_up r 3 0 h23)
    (cut9_4_z_up r 3 9 h24)
    (cut9_2_z_up r 3 4 h22)
    (cut4_0_9_us r 2 h9)
    (cut4_3_9_us r 0 h5)
    (cut4_9_z_us r 9 3 h11)
    (cut4_2_9_us r 4 h7)
    (cut2_0_z_us r 4 2 h20)
    (cut2_3_z_us r 4 0 h15)
    (cut2_9_z_us r 4 3 h13)
    (cut2_4_z_9s r 4 h8)

theorem seed23473 (r : Model) : Yes (asgn r) (seeds 23473) :=
  moveClause r 23473 (sparseMask 0x5101ab01c004d904ea052105da05ec087d08b308f6093d094b096e0ac10b110b6b3097309d31b93283328532ef346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_9_8_us r 3 h10)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut3_0_z_8s r 0 h11)
    (cut3_9_z_us r 0 3 h14)
    (cut3_4_z_9s r 0 h9)
    (cut3_8_z_us r 0 4 h15)
    (cut9_0_z_up r 3 8 h19)
    (cut9_3_z_up r 3 0 h20)
    (cut9_4_z_up r 3 9 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_3_9_us r 0 h8)
    (cut4_9_z_us r 9 3 h13)
    (cut4_8_9_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_3_z_us r 4 0 h17)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h21)

theorem seed23474 (r : Model) : Yes (asgn r) (seeds 23474) :=
  moveClause r 23474 (sparseMask 0xdd01c001df02d4042304ea061b06d00913093d09570a4f0ac10b11306f307530cf30d330fd3101310531d731db32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 9 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h19)
    (cut0_9_z_us r 1 3 h18)
    (cut0_5_z_9s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut3_0_z_us r 0 1 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_5_z_9s r 0 h6)
    (cut3_1_z_5s r 0 h12)
    (cut9_0_z_up r 3 1 h21)
    (cut9_3_z_up r 3 0 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut9_1_z_up r 3 5 h22)
    (cut5_0_9_us r 1 h9)
    (cut5_3_9_us r 0 h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_1_9_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_3_5_us r 0 h13)
    (cut1_9_5_us r 3 h10)
    (cut1_5_z_9s r 5 h8)

theorem seed23475 (r : Model) : Yes (asgn r) (seeds 23475) :=
  moveClause r 23475 (sparseMask 0xdd01c002f303e2042304ea061b06d00913093d095709d10ac10b113071307730d130d530fd3103310531d931dd32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h19)
    (cut0_9_z_us r 2 3 h18)
    (cut0_5_z_9s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut3_0_z_us r 0 2 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_5_z_9s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut9_0_z_up r 3 2 h21)
    (cut9_3_z_up r 3 0 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut9_2_z_up r 3 5 h22)
    (cut5_0_9_us r 2 h9)
    (cut5_3_9_us r 0 h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_2_9_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_9_5_us r 3 h10)
    (cut2_5_z_9s r 5 h8)

theorem seed23476 (r : Model) : Yes (asgn r) (seeds 23476) :=
  moveClause r 23476 (sparseMask 0x47018f01c004c504ea061b06d007b10856093d095709690ac10b11308b309130eb317d323532873289337d337f343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_9_7_us r 3 h12)
    (cut0_5_7_9s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_9_z_us r 0 3 h18)
    (cut3_5_z_9s r 0 h10)
    (cut3_7_z_5s r 0 h11)
    (cut9_0_z_up r 3 7 h21)
    (cut9_3_z_up r 3 0 h22)
    (cut9_5_z_up r 3 9 h23)
    (cut9_7_z_up r 3 5 h24)
    (cut5_0_9_7s r h5)
    (cut5_3_9_us r 0 h9)
    (cut5_9_z_us r 9 3 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_3_z_us r 5 0 h19)
    (cut7_9_z_us r 5 3 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed23477 (r : Model) : Yes (asgn r) (seeds 23477) :=
  moveClause r 23477 (sparseMask 0x5101ab01c004d904ea061b06c006d0086508f6093d0957096e0ac10b113097309d30f531b9323732873289338334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_9_8_us r 3 h11)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h12)
    (cut3_0_z_8s r 0 h13)
    (cut3_9_z_us r 0 3 h16)
    (cut3_5_z_9s r 0 h9)
    (cut3_8_z_5s r 0 h10)
    (cut9_0_z_up r 3 8 h19)
    (cut9_3_z_up r 3 0 h20)
    (cut9_5_z_up r 3 9 h22)
    (cut9_8_z_up r 3 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_3_9_us r 0 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_0_z_us r 5 8 h18)
    (cut8_3_z_us r 5 0 h17)
    (cut8_9_z_up r 5 3 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed23478 (r : Model) : Yes (asgn r) (seeds 23478) :=
  moveClause r 23478 (sparseMask 0x6504ea061b06d0093d095709710ac10b1130af30b5310931f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h14)
    (cut0_9_10_us r 3 h11)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut3_0_z_10s r 0 h13)
    (cut3_9_z_us r 0 3 h16)
    (cut3_5_z_9s r 0 h9)
    (cut3_10_z_5s r 0 h10)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut5_0_9_10s r h5)
    (cut5_3_9_us r 0 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed23479 (r : Model) : Yes (asgn r) (seeds 23479) :=
  moveClause r 23479 (sparseMask 0xdd01c001e502d4042304ea06f9079e0913093d09610a4f0ac10b11307b308131113115313d3141314531df31e3328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 9 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h19)
    (cut0_9_z_us r 1 3 h18)
    (cut0_6_z_9s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut3_0_z_us r 0 1 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_6_z_9s r 0 h6)
    (cut3_1_z_6s r 0 h12)
    (cut9_0_z_up r 3 1 h21)
    (cut9_3_z_up r 3 0 h23)
    (cut9_6_z_up r 3 9 h24)
    (cut9_1_z_up r 3 6 h22)
    (cut6_0_9_us r 1 h9)
    (cut6_3_9_us r 0 h5)
    (cut6_9_z_us r 9 3 h16)
    (cut6_1_9_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_3_6_us r 0 h13)
    (cut1_9_6_us r 3 h10)
    (cut1_6_z_9s r 6 h8)

theorem seed23480 (r : Model) : Yes (asgn r) (seeds 23480) :=
  moveClause r 23480 (sparseMask 0x3301c004ea060906d006f9079e093d09610ac10b113073307930df30e730ff314532453247328b328d3347334933773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6863 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h18)
    (cut0_9_5_us r 3 h14)
    (cut0_6_5_9s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut3_0_z_5s r 0 h17)
    (cut3_9_z_us r 0 3 h20)
    (cut3_6_z_9s r 0 h10)
    (cut3_5_z_6s r 0 h12)
    (cut9_0_z_up r 3 5 h21)
    (cut9_3_z_up r 3 0 h22)
    (cut9_6_z_up r 3 9 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut6_0_9_us r 5 h13)
    (cut6_3_9_us r 0 h9)
    (cut6_9_z_us r 9 3 h19)
    (cut6_5_9_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_3_6_us r 0 h11)
    (cut5_9_6_us r 3 h7)
    (cut5_6_z_9s r 6 h6)

theorem seed23481 (r : Model) : Yes (asgn r) (seeds 23481) :=
  moveClause r 23481 (sparseMask 0x47018f01c004c504ea06f9079e07b50856093d096109690ac10b11308b3091312b317d3249328b328d33f933fb34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_9_7_us r 3 h12)
    (cut0_6_7_9s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_9_z_us r 0 3 h18)
    (cut3_6_z_9s r 0 h10)
    (cut3_7_z_6s r 0 h11)
    (cut9_0_z_up r 3 7 h21)
    (cut9_3_z_up r 3 0 h22)
    (cut9_6_z_up r 3 9 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut6_0_9_7s r h5)
    (cut6_3_9_us r 0 h9)
    (cut6_9_z_us r 9 3 h17)
    (cut6_7_9_us r 6 h8)
    (cut7_0_z_us r 6 7 h20)
    (cut7_3_z_us r 6 0 h19)
    (cut7_9_z_us r 6 3 h16)
    (cut7_6_z_9s r 6 h7)

theorem seed23482 (r : Model) : Yes (asgn r) (seeds 23482) :=
  moveClause r 23482 (sparseMask 0x5101ab01c004d904ea06f90790079e086908f6093d0961096e0ac10b113097309d313531b9324b328b328d33ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_9_8_us r 3 h11)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut3_0_z_8s r 0 h13)
    (cut3_9_z_us r 0 3 h16)
    (cut3_6_z_9s r 0 h9)
    (cut3_8_z_6s r 0 h10)
    (cut9_0_z_up r 3 8 h19)
    (cut9_3_z_up r 3 0 h20)
    (cut9_6_z_up r 3 9 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_3_9_us r 0 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_3_z_us r 6 0 h17)
    (cut8_9_z_up r 6 3 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed23483 (r : Model) : Yes (asgn r) (seeds 23483) :=
  moveClause r 23483 (sparseMask 0xdd01c0042304ea051505ec07c108560913093d096909fd0ac10b1130bf30c1317b318332553257328f329132cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h19)
    (cut0_9_z_us r 4 3 h18)
    (cut0_7_z_9s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut3_0_z_us r 0 4 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_7_z_9s r 0 h9)
    (cut3_4_z_7s r 0 h11)
    (cut9_0_z_up r 3 4 h21)
    (cut9_3_z_up r 3 0 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut9_4_z_up r 3 7 h23)
    (cut7_0_9_us r 4 h12)
    (cut7_3_9_us r 0 h8)
    (cut7_9_z_us r 9 3 h16)
    (cut7_4_9_us r 7 h5)
    (cut4_0_7_us r 4 h14)
    (cut4_3_7_us r 0 h10)
    (cut4_9_7_us r 3 h7)
    (cut4_7_z_9s r 7 h6)

theorem seed23484 (r : Model) : Yes (asgn r) (seeds 23484) :=
  moveClause r 23484 (sparseMask 0x51018e01ab01c004d904ea07c1084a0856086d08ee08f6093d0969096e0ac10b113097309d317331b93261328f32913483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1184 r) rfl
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
  fiveTest r.q 0 3 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_9_8_us r 3 h9)
    (cut0_7_8_9s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut3_0_z_8s r 0 h11)
    (cut3_9_z_us r 0 3 h14)
    (cut3_7_z_9s r 0 h7)
    (cut3_8_z_7s r 0 h8)
    (cut9_0_z_up r 3 8 h18)
    (cut9_3_z_up r 3 0 h19)
    (cut9_7_z_up r 3 9 h21)
    (cut9_8_z_up r 3 7 h23)
    (cut7_0_9_8p r h17)
    (cut7_3_9_us r 0 h6)
    (cut7_9_z_us r 9 3 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_0_z_us r 7 8 h16)
    (cut8_3_z_us r 7 0 h15)
    (cut8_9_z_up r 7 3 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed23485 (r : Model) : Yes (asgn r) (seeds 23485) :=
  moveClause r 23485 (sparseMask 0x65018604ea07c10856093d0969097909ca0ac10b1130af30b5318731f33265328f3291349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 3 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_9_10_us r 3 h9)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut3_0_z_10s r 0 h11)
    (cut3_9_z_us r 0 3 h14)
    (cut3_7_z_9s r 0 h7)
    (cut3_10_z_7s r 0 h8)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h16)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut7_0_9_10p r h15)
    (cut7_3_9_us r 0 h6)
    (cut7_9_z_us r 9 3 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)

theorem seed23486 (r : Model) : Yes (asgn r) (seeds 23486) :=
  moveClause r 23486 (sparseMask 0xdd01aa01c0030503d003e2042304d804ea087308f60913093d096e09d10ac10b113095309b3191319531b731bd31f13293) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 3 9 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h15)
    (cut0_9_z_us r 2 3 h14)
    (cut0_8_z_9s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut3_0_z_us r 0 2 h16)
    (cut3_9_z_us r 0 3 h13)
    (cut3_8_z_9s r 0 h5)
    (cut3_2_z_8s r 0 h9)
    (cut9_0_z_up r 3 2 h18)
    (cut9_3_z_up r 3 0 h22)
    (cut9_8_z_up r 3 9 h23)
    (cut9_2_z_up r 3 8 h20)
    (cut8_0_9_up r 2 h17)
    (cut8_3_9_up r 0 h21)
    (cut8_9_z_up r 9 3 h24)
    (cut8_2_9_up r 8 h19)
    (cut2_0_8_us r 2 h11)
    (cut2_3_8_us r 0 h10)
    (cut2_9_8_us r 3 h7)
    (cut2_8_z_9s r 8 h6)

theorem seed23487 (r : Model) : Yes (asgn r) (seeds 23487) :=
  moveClause r 23487 (sparseMask 0xdd01aa01c0042304d804ea051b05da05ec087308f60913093d096e09fd0ac10b1130c330c531b7326b326d329332df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h15)
    (cut0_9_z_us r 4 3 h14)
    (cut0_8_z_9s r 4 h10)
    (cut0_4_z_8s r 4 h12)
    (cut3_0_z_us r 0 4 h16)
    (cut3_9_z_us r 0 3 h13)
    (cut3_8_z_9s r 0 h7)
    (cut3_4_z_8s r 0 h9)
    (cut9_0_z_up r 3 4 h18)
    (cut9_3_z_up r 3 0 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut9_4_z_up r 3 8 h22)
    (cut8_0_9_up r 4 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_9_z_up r 9 3 h24)
    (cut8_4_9_up r 8 h21)
    (cut4_0_8_us r 4 h11)
    (cut4_3_8_us r 0 h8)
    (cut4_9_8_us r 3 h6)
    (cut4_8_z_9s r 8 h5)

theorem seed23488 (r : Model) : Yes (asgn r) (seeds 23488) :=
  moveClause r 23488 (sparseMask 0x3d01aa01c004d804ea06f30790079e087308f6093d096e0ac10b11307f30853133313b313f32733275329333ef33f133ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_9_6_us r 3 h11)
    (cut0_8_6_9s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut3_0_z_6s r 0 h14)
    (cut3_9_z_us r 0 3 h16)
    (cut3_8_z_9s r 0 h8)
    (cut3_6_z_8s r 0 h10)
    (cut9_0_z_up r 3 6 h18)
    (cut9_3_z_up r 3 0 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut9_6_z_up r 3 8 h22)
    (cut8_0_9_up r 6 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_9_z_up r 9 3 h24)
    (cut8_6_9_up r 8 h21)
    (cut6_0_8_us r 6 h12)
    (cut6_3_8_us r 0 h9)
    (cut6_9_8_us r 3 h6)
    (cut6_8_z_9s r 8 h5)

theorem seed23489 (r : Model) : Yes (asgn r) (seeds 23489) :=
  moveClause r 23489 (sparseMask 0x6504d804ea087308f6093d096e097d0ac10b1130af30b531c131f3327d329334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h11)
    (cut0_9_10_us r 3 h8)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut3_0_z_10s r 0 h10)
    (cut3_9_z_us r 0 3 h12)
    (cut3_8_z_9s r 0 h6)
    (cut3_10_z_8s r 0 h7)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h14)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut8_0_9_10p r )
    (cut8_3_9_up r 0 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed23490 (r : Model) : Yes (asgn r) (seeds 23490) :=
  moveClause r 23490 (sparseMask 0x3301c004ea0621093d09810ac10b113073307930ff3107310f3295329f32a133873399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 3 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_9_5_us r 3 h13)
    (cut0_10_5_9s r h6)
    (cut0_5_z_10s r 5 h12)
    (cut3_0_z_5s r 0 h14)
    (cut3_9_z_us r 0 3 h16)
    (cut3_10_z_9s r 0 h10)
    (cut3_5_z_10s r 0 h9)
    (cut9_0_z_up r 3 5 h17)
    (cut9_3_z_up r 3 0 h18)
    (cut9_10_z_up r 3 9)
    (cut9_5_z_10p r 3)
    (cut10_0_z_up r 9 5)
    (cut10_3_z_up r 9 0)
    (cut10_9_z_up r 9 3)
    (cut10_5_z_up r 9 10)
    (cut5_0_10_us r 5 h11)
    (cut5_3_10_us r 0 h8)
    (cut5_9_10_us r 3 h5)
    (cut5_10_z_9s r 10 h7)

theorem seed23491 (r : Model) : Yes (asgn r) (seeds 23491) :=
  moveClause r 23491 (sparseMask 0x5101a601c004d604ea0879093d09810ac10b113097309d31b931bf329532ab3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq630 r) rfl
  fiveTest r.q 0 3 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h11)
    (cut0_9_8_us r 3 h9)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_9_z_us r 0 3 h12)
    (cut3_10_z_9s r 0 h7)
    (cut3_8_z_10s r 0 h6)
    (cut9_0_z_up r 3 8 h14)
    (cut9_3_z_up r 3 0 h16)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_0_z_up r 9 8)
    (cut10_3_z_up r 9 0)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h13)
    (cut8_3_10_up r 0 h15)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed23492 (r : Model) : Yes (asgn r) (seeds 23492) :=
  moveClause r 23492 (sparseMask 0xa300dd01fd031503530423045b09850991099d09a909d109e30ac10b1530ab30b131fb31ff32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6699 r) rfl
  let h8 := neg h (eq6697 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1238 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 3 10 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_z_us r 2 0 h16)
    (cut0_10_z_us r 2 3 h14)
    (cut0_1_z_10s r 2 h10)
    (cut0_2_z_us r 2 1 h18)
    (cut3_0_z_us r 0 2 h19)
    (cut3_10_z_us r 0 3 h11)
    (cut3_1_z_10s r 0 h7)
    (cut3_2_z_us r 0 1 h17)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_1_z_up r 3 10)
    (cut10_2_z_up r 3 1)
    (cut1_0_10_us r 2 h9)
    (cut1_3_10_us r 0 h8)
    (cut1_10_z_us r 10 3 h13)
    (cut1_2_10_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_3_z_us r 1 0 h15)
    (cut2_10_z_us r 1 3 h12)
    (cut2_1_z_10s r 1 h5)

theorem seed23493 (r : Model) : Yes (asgn r) (seeds 23493) :=
  moveClause r 23493 (sparseMask 0x6900dd0201024503110423043f09850991099d09a90a4f0a5f0ac10b1530ad30b331fd320132973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1238 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq292 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 3 10 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h16)
    (cut0_10_z_us r 1 3 h14)
    (cut0_2_z_10s r 1 h10)
    (cut0_1_z_us r 1 2 h18)
    (cut3_0_z_us r 0 1 h19)
    (cut3_10_z_us r 0 3 h11)
    (cut3_2_z_10s r 0 h7)
    (cut3_1_z_us r 0 2 h17)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut2_0_10_us r 1 h9)
    (cut2_3_10_us r 0 h8)
    (cut2_10_z_us r 10 3 h12)
    (cut2_1_10_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_3_z_us r 2 0 h15)
    (cut1_10_z_us r 2 3 h13)
    (cut1_2_z_10s r 2 h6)

theorem seed23494 (r : Model) : Yes (asgn r) (seeds 23494) :=
  moveClause r 23494 (sparseMask 0x5b01c0031104ea0913093d099d09a90aaf0ac10b1530a330a931f531fd32013229348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 3 10 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_10_9_us r 3 h10)
    (cut0_2_9_10s r h6)
    (cut0_9_z_us r 9 2 h16)
    (cut3_0_z_9s r 0 h11)
    (cut3_10_z_us r 0 3 h13)
    (cut3_2_z_10s r 0 h8)
    (cut3_9_z_us r 0 2 h15)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut2_0_10_9s r h5)
    (cut2_3_10_us r 0 h9)
    (cut2_10_z_us r 10 3 h14)
    (cut2_9_10_us r 2 h7)
    (cut9_0_z_up r 2 9 h17)
    (cut9_3_z_up r 2 0 h18)
    (cut9_10_z_up r 2 3)
    (cut9_2_z_10p r 2)

theorem seed23495 (r : Model) : Yes (asgn r) (seeds 23495) :=
  moveClause r 23495 (sparseMask 0x6900dd020102450423043f05270985099109a909b50a4f0ac10b150b2530cb30cd32033207329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1428 r) rfl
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
  fiveTest r.q 0 3 10 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h16)
    (cut0_10_z_us r 1 3 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_1_z_us r 1 4 h18)
    (cut3_0_z_us r 0 1 h19)
    (cut3_10_z_us r 0 3 h12)
    (cut3_4_z_10s r 0 h6)
    (cut3_1_z_us r 0 4 h17)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_1_z_up r 3 4)
    (cut4_0_10_us r 1 h9)
    (cut4_3_10_us r 0 h5)
    (cut4_10_z_us r 10 3 h11)
    (cut4_1_10_us r 4 h7)
    (cut1_0_z_us r 4 1 h20)
    (cut1_3_z_us r 4 0 h15)
    (cut1_10_z_us r 4 3 h13)
    (cut1_4_z_10s r 4 h8)

theorem seed23496 (r : Model) : Yes (asgn r) (seeds 23496) :=
  moveClause r 23496 (sparseMask 0xa300dd031503530423045b05270985099d09a909b509d10ac10b150b3330cb30cd32053209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 3 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h16)
    (cut0_10_z_us r 2 3 h14)
    (cut0_4_z_10s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut3_0_z_us r 0 2 h19)
    (cut3_10_z_us r 0 3 h12)
    (cut3_4_z_10s r 0 h6)
    (cut3_2_z_us r 0 4 h17)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_2_z_up r 3 4)
    (cut4_0_10_us r 2 h9)
    (cut4_3_10_us r 0 h5)
    (cut4_10_z_us r 10 3 h11)
    (cut4_2_10_us r 4 h7)
    (cut2_0_z_us r 4 2 h20)
    (cut2_3_z_us r 4 0 h15)
    (cut2_10_z_us r 4 3 h13)
    (cut2_4_z_10s r 4 h8)

theorem seed23497 (r : Model) : Yes (asgn r) (seeds 23497) :=
  moveClause r 23497 (sparseMask 0x330145049705270625066d09a909b509bf0ac10b150b4d307330793109329b329d32f332f5333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6822 r) rfl
  let h8 := neg h (eq6821 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 3 10 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_5_us r 0 h13)
    (cut0_10_5_us r 3 h11)
    (cut0_4_5_10s r h6)
    (cut0_5_z_us r 5 4 h18)
    (cut3_0_z_5s r 0 h12)
    (cut3_10_z_us r 0 3 h16)
    (cut3_4_z_10s r 0 h10)
    (cut3_5_z_us r 0 4 h17)
    (cut10_0_z_up r 3 5)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut4_0_10_5s r h5)
    (cut4_3_10_us r 0 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_5_10_us r 4 h8)
    (cut5_0_z_us r 4 5 h20)
    (cut5_3_z_us r 4 0 h19)
    (cut5_10_z_us r 4 3 h14)
    (cut5_4_z_10s r 4 h7)

theorem seed23498 (r : Model) : Yes (asgn r) (seeds 23498) :=
  moveClause r 23498 (sparseMask 0x47018f04c5052707cb080709a909b509cd0ac10b150b63308b30913187329b329d32fb32fd34333435) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6982 r) rfl
  let h6 := neg h (eq6981 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h13)
    (cut0_10_7_us r 3 h11)
    (cut0_4_7_10s r h6)
    (cut0_7_z_us r 7 4 h18)
    (cut3_0_z_7s r 0 h12)
    (cut3_10_z_us r 0 3 h16)
    (cut3_4_z_10s r 0 h10)
    (cut3_7_z_us r 0 4 h17)
    (cut10_0_z_up r 3 7)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut4_0_10_7s r h5)
    (cut4_3_10_us r 0 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_7_10_us r 4 h8)
    (cut7_0_z_us r 4 7 h20)
    (cut7_3_z_us r 4 0 h19)
    (cut7_10_z_us r 4 3 h14)
    (cut7_4_z_10s r 4 h7)

theorem seed23499 (r : Model) : Yes (asgn r) (seeds 23499) :=
  moveClause r 23499 (sparseMask 0x5101ab04d9052705d8087d08b309a909b509d00ac10b150b6b3097309d31c1329b329d32ff346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 3 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_10_8_us r 3 h10)
    (cut0_4_8_10s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut3_0_z_8s r 0 h11)
    (cut3_10_z_us r 0 3 h14)
    (cut3_4_z_10s r 0 h9)
    (cut3_8_z_us r 0 4 h15)
    (cut10_0_z_up r 3 8)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_0_10_8s r h5)
    (cut4_3_10_us r 0 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut4_8_10_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_3_z_us r 4 0 h17)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed23500 (r : Model) : Yes (asgn r) (seeds 23500) :=
  moveClause r 23500 (sparseMask 0xdd01df04230621098509a909bf0a4f0ac10b15306f307530cf30d33107310b310f320b320f329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h19)
    (cut0_10_z_us r 1 3 h18)
    (cut0_5_z_10s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut3_0_z_us r 0 1 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_5_z_10s r 0 h6)
    (cut3_1_z_5s r 0 h12)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_1_z_up r 3 5)
    (cut5_0_10_us r 1 h9)
    (cut5_3_10_us r 0 h5)
    (cut5_10_z_us r 10 3 h16)
    (cut5_1_10_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_3_5_us r 0 h13)
    (cut1_10_5_us r 3 h10)
    (cut1_5_z_10s r 5 h8)

theorem seed23501 (r : Model) : Yes (asgn r) (seeds 23501) :=
  moveClause r 23501 (sparseMask 0xdd02f304230621098509a909bf09d10ac10b153071307730d130d53107310d310f320d3211329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h19)
    (cut0_10_z_us r 2 3 h18)
    (cut0_5_z_10s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut3_0_z_us r 0 2 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_5_z_10s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_2_z_up r 3 5)
    (cut5_0_10_us r 2 h9)
    (cut5_3_10_us r 0 h5)
    (cut5_10_z_us r 10 3 h16)
    (cut5_2_10_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_10_5_us r 3 h10)
    (cut2_5_z_10s r 5 h8)

theorem seed23502 (r : Model) : Yes (asgn r) (seeds 23502) :=
  moveClause r 23502 (sparseMask 0x47018f04c5062107b109a909bf09cd0ac10b15308b309130eb31873235329f32a133913393343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_10_7_us r 3 h12)
    (cut0_5_7_10s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut3_0_z_7s r 0 h14)
    (cut3_10_z_us r 0 3 h18)
    (cut3_5_z_10s r 0 h10)
    (cut3_7_z_5s r 0 h11)
    (cut10_0_z_up r 3 7)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut5_0_10_7s r h5)
    (cut5_3_10_us r 0 h9)
    (cut5_10_z_us r 10 3 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_3_z_us r 5 0 h19)
    (cut7_10_z_us r 5 3 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed23503 (r : Model) : Yes (asgn r) (seeds 23503) :=
  moveClause r 23503 (sparseMask 0x5101ab04d9062106be086509a909bf09d00ac10b153097309d30f531c13237329f32a1339734773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h14)
    (cut0_10_8_us r 3 h11)
    (cut0_5_8_10s r h6)
    (cut0_8_z_5s r 8 h12)
    (cut3_0_z_8s r 0 h13)
    (cut3_10_z_us r 0 3 h16)
    (cut3_5_z_10s r 0 h9)
    (cut3_8_z_5s r 0 h10)
    (cut10_0_z_up r 3 8)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_0_10_8s r h5)
    (cut5_3_10_us r 0 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_8_10_us r 5 h7)
    (cut8_0_z_us r 5 8 h18)
    (cut8_3_z_us r 5 0 h17)
    (cut8_10_z_up r 5 3 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed23504 (r : Model) : Yes (asgn r) (seeds 23504) :=
  moveClause r 23504 (sparseMask 0x5b01c004ea062108fd09a909bf0ac10b1530a330a930ff31f53239329f32a1339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 3 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h14)
    (cut0_10_9_us r 3 h11)
    (cut0_5_9_10s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut3_0_z_9s r 0 h13)
    (cut3_10_z_us r 0 3 h16)
    (cut3_5_z_10s r 0 h9)
    (cut3_9_z_5s r 0 h10)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_0_10_9s r h5)
    (cut5_3_10_us r 0 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_0_z_up r 5 9 h17)
    (cut9_3_z_up r 5 0 h18)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed23505 (r : Model) : Yes (asgn r) (seeds 23505) :=
  moveClause r 23505 (sparseMask 0xdd01e5042306ff098509a909c70a4f0ac10b15307b3081311131153147314b314f3213321732a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h19)
    (cut0_10_z_us r 1 3 h18)
    (cut0_6_z_10s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut3_0_z_us r 0 1 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_6_z_10s r 0 h6)
    (cut3_1_z_6s r 0 h12)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_6_z_up r 3 10)
    (cut10_1_z_up r 3 6)
    (cut6_0_10_us r 1 h9)
    (cut6_3_10_us r 0 h5)
    (cut6_10_z_us r 10 3 h16)
    (cut6_1_10_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_3_6_us r 0 h13)
    (cut1_10_6_us r 3 h10)
    (cut1_6_z_10s r 6 h8)

theorem seed23506 (r : Model) : Yes (asgn r) (seeds 23506) :=
  moveClause r 23506 (sparseMask 0xdd02f9042306ff098509a909c709d10ac10b15307d3083311331173147314d314f3215321932a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h19)
    (cut0_10_z_us r 2 3 h18)
    (cut0_6_z_10s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut3_0_z_us r 0 2 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_6_z_10s r 0 h6)
    (cut3_2_z_6s r 0 h12)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_6_z_up r 3 10)
    (cut10_2_z_up r 3 6)
    (cut6_0_10_us r 2 h9)
    (cut6_3_10_us r 0 h5)
    (cut6_10_z_us r 10 3 h16)
    (cut6_2_10_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_3_6_us r 0 h13)
    (cut2_10_6_us r 3 h10)
    (cut2_6_z_10s r 6 h8)

theorem seed23507 (r : Model) : Yes (asgn r) (seeds 23507) :=
  moveClause r 23507 (sparseMask 0xdd01eb042307c7098509a909cd0a4f0ac10b153087308d3151315531853189318d321b321f32a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h19)
    (cut0_10_z_us r 1 3 h18)
    (cut0_7_z_10s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut3_0_z_us r 0 1 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_7_z_10s r 0 h6)
    (cut3_1_z_7s r 0 h12)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_7_z_up r 3 10)
    (cut10_1_z_up r 3 7)
    (cut7_0_10_us r 1 h9)
    (cut7_3_10_us r 0 h5)
    (cut7_10_z_us r 10 3 h16)
    (cut7_1_10_us r 7 h7)
    (cut1_0_7_us r 1 h14)
    (cut1_3_7_us r 0 h13)
    (cut1_10_7_us r 3 h10)
    (cut1_7_z_10s r 7 h8)

theorem seed23508 (r : Model) : Yes (asgn r) (seeds 23508) :=
  moveClause r 23508 (sparseMask 0xdd0423051507c7098509a909cd09fd0ac10b1530bf30c13185318d3255325732a732a932d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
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
  fiveTest r.q 0 3 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h19)
    (cut0_10_z_us r 4 3 h18)
    (cut0_7_z_10s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut3_0_z_us r 0 4 h20)
    (cut3_10_z_us r 0 3 h17)
    (cut3_7_z_10s r 0 h9)
    (cut3_4_z_7s r 0 h11)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut7_0_10_us r 4 h12)
    (cut7_3_10_us r 0 h8)
    (cut7_10_z_us r 10 3 h16)
    (cut7_4_10_us r 7 h5)
    (cut4_0_7_us r 4 h14)
    (cut4_3_7_us r 0 h10)
    (cut4_10_7_us r 3 h7)
    (cut4_7_z_10s r 7 h6)

theorem seed23509 (r : Model) : Yes (asgn r) (seeds 23509) :=
  moveClause r 23509 (sparseMask 0xdd01a601f102c0042304d60879098509a909d00a4f0ac10b1530933099318f319331bf31c3322332ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h15)
    (cut0_10_z_us r 1 3 h14)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h12)
    (cut3_0_z_us r 0 1 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_8_z_10s r 0 h5)
    (cut3_1_z_8s r 0 h9)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_1_z_up r 3 8)
    (cut8_0_10_up r 1 h17)
    (cut8_3_10_up r 0 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut8_1_10_up r 8 h18)
    (cut1_0_8_us r 1 h11)
    (cut1_3_8_us r 0 h10)
    (cut1_10_8_us r 3 h7)
    (cut1_8_z_10s r 8 h6)

theorem seed23510 (r : Model) : Yes (asgn r) (seeds 23510) :=
  moveClause r 23510 (sparseMask 0xdd01a6030503ce042304d60879098509a909d009d10ac10b153095309b3191319531bf31c5322532ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 3 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h15)
    (cut0_10_z_us r 2 3 h14)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut3_0_z_us r 0 2 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_8_z_10s r 0 h5)
    (cut3_2_z_8s r 0 h9)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut8_0_10_up r 2 h17)
    (cut8_3_10_up r 0 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut8_2_10_up r 8 h18)
    (cut2_0_8_us r 2 h11)
    (cut2_3_8_us r 0 h10)
    (cut2_10_8_us r 3 h7)
    (cut2_8_z_10s r 8 h6)

theorem seed23511 (r : Model) : Yes (asgn r) (seeds 23511) :=
  moveClause r 23511 (sparseMask 0xdd01a6042304d6051b05d80879098509a909d009fd0ac10b1530c330c531bf326b326d32ab32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h15)
    (cut0_10_z_us r 4 3 h14)
    (cut0_8_z_10s r 4 h10)
    (cut0_4_z_8s r 4 h12)
    (cut3_0_z_us r 0 4 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_8_z_10s r 0 h7)
    (cut3_4_z_8s r 0 h9)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_4_z_up r 3 8)
    (cut8_0_10_up r 4 h17)
    (cut8_3_10_up r 0 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut8_4_10_up r 8 h19)
    (cut4_0_8_us r 4 h11)
    (cut4_3_8_us r 0 h8)
    (cut4_10_8_us r 3 h6)
    (cut4_8_z_10s r 8 h5)

theorem seed23512 (r : Model) : Yes (asgn r) (seeds 23512) :=
  moveClause r 23512 (sparseMask 0x5b01c004d604ea0879090909a909d00ac10b1530a330a931b931f5327b32ab34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h11)
    (cut0_10_9_us r 3 h8)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut3_0_z_9s r 0 h10)
    (cut3_10_z_us r 0 3 h12)
    (cut3_8_z_10s r 0 h6)
    (cut3_9_z_8s r 0 h7)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut8_0_10_9p r )
    (cut8_3_10_up r 0 h14)
    (cut8_10_z_up r 10 3 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_3_z_up r 8 0 h15)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)

theorem seed23513 (r : Model) : Yes (asgn r) (seeds 23513) :=
  moveClause r 23513 (sparseMask 0xdd01f70423090f098509a90a4f0ac10b15309f30a531c731cb31f331f7322732ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h15)
    (cut0_10_z_us r 1 3 h14)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h12)
    (cut3_0_z_us r 0 1 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_9_z_10s r 0 h5)
    (cut3_1_z_9s r 0 h9)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut9_0_10_up r 1)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_1_10_up r 9)
    (cut1_0_9_us r 1 h11)
    (cut1_3_9_us r 0 h10)
    (cut1_10_9_us r 3 h7)
    (cut1_9_z_10s r 9 h6)

theorem seed23514 (r : Model) : Yes (asgn r) (seeds 23514) :=
  moveClause r 23514 (sparseMask 0xdd030b0423090f098509a909d10ac10b1530a130a731c931cd31f331f9322932ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h15)
    (cut0_10_z_us r 2 3 h14)
    (cut0_9_z_10s r 2 h8)
    (cut0_2_z_9s r 2 h12)
    (cut3_0_z_us r 0 2 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_9_z_10s r 0 h5)
    (cut3_2_z_9s r 0 h9)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_2_z_up r 3 9)
    (cut9_0_10_up r 2)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_2_10_up r 9)
    (cut2_0_9_us r 2 h11)
    (cut2_3_9_us r 0 h10)
    (cut2_10_9_us r 3 h7)
    (cut2_9_z_10s r 9 h6)

theorem seed23515 (r : Model) : Yes (asgn r) (seeds 23515) :=
  moveClause r 23515 (sparseMask 0xdd04230521090f098509a909fd0ac10b1530c730c931f33283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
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
  fiveTest r.q 0 3 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h15)
    (cut0_10_z_us r 4 3 h14)
    (cut0_9_z_10s r 4 h10)
    (cut0_4_z_9s r 4 h12)
    (cut3_0_z_us r 0 4 h16)
    (cut3_10_z_us r 0 3 h13)
    (cut3_9_z_10s r 0 h7)
    (cut3_4_z_9s r 0 h9)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut9_0_10_up r 4)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h11)
    (cut4_3_9_us r 0 h8)
    (cut4_10_9_us r 3 h6)
    (cut4_9_z_10s r 9 h5)

theorem seed23516 (r : Model) : Yes (asgn r) (seeds 23516) :=
  moveClause r 23516 (sparseMask 0x33061b090f09a90ac10b153073307930fd310531093287328932ad33853387339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6894 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1238 r) rfl
  fiveTest r.q 0 3 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_10_5_us r 3 h11)
    (cut0_9_5_10s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut3_0_z_5s r 0 h14)
    (cut3_10_z_us r 0 3 h16)
    (cut3_9_z_10s r 0 h8)
    (cut3_5_z_9s r 0 h10)
    (cut10_0_z_up r 3 5)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut9_0_10_up r 5)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_5_10_up r 9)
    (cut5_0_9_us r 5 h12)
    (cut5_3_9_us r 0 h9)
    (cut5_10_9_us r 3 h6)
    (cut5_9_z_10s r 9 h5)

theorem seed23517 (r : Model) : Yes (asgn r) (seeds 23517) :=
  moveClause r 23517 (sparseMask 0x5b01c00245026702d4043f047d04ea0547057f05ec09130921093d094b09f90b110b230b25309f30a330a530a930c730c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6544 r) rfl
  let h6 := neg h (eq6543 r) rfl
  let h7 := neg h (eq6528 r) rfl
  let h8 := neg h (eq6526 r) rfl
  let h9 := neg h (eq6525 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 1 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h6)
    (cut0_1_9_us r 4 h10)
    (cut0_3_9_us r 1 h9)
    (cut0_9_z_us r 9 3 h14)
    (cut4_0_z_9s r 0 h5)
    (cut4_1_z_us r 0 4 h19)
    (cut4_3_z_us r 0 1 h17)
    (cut4_9_z_us r 0 3 h11)
    (cut1_0_z_9s r 4 h8)
    (cut1_4_z_us r 4 0 h16)
    (cut1_3_z_us r 4 1 h18)
    (cut1_9_z_us r 4 3 h13)
    (cut3_0_z_9s r 1 h7)
    (cut3_4_z_us r 1 0 h15)
    (cut3_1_z_us r 1 4 h20)
    (cut3_9_z_us r 1 3 h12)
    (cut9_0_z_up r 3 9 h21)
    (cut9_4_z_up r 3 0 h24)
    (cut9_1_z_up r 3 4 h22)
    (cut9_3_z_up r 3 1 h23)

theorem seed23518 (r : Model) : Yes (asgn r) (seeds 23518) :=
  moveClause r 23518 (sparseMask 0x3d016d0267028102990547059905b1063d0685069b06e7076f0a1d0b230b25307b308130bb30bd30df30e130e330e732af) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6559 r) rfl
  let h7 := neg h (eq6557 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 1 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h11)
    (cut0_1_6_us r 4 h13)
    (cut0_5_6_us r 1 h9)
    (cut0_6_z_5s r 6 h8)
    (cut4_0_z_6s r 0 h10)
    (cut4_1_z_us r 0 4 h23)
    (cut4_5_z_us r 0 1 h16)
    (cut4_6_z_5s r 0 h5)
    (cut1_0_z_6s r 4 h12)
    (cut1_4_z_us r 4 0 h20)
    (cut1_5_z_us r 4 1 h17)
    (cut1_6_z_5s r 4 h7)
    (cut5_0_z_6s r 1 h6)
    (cut5_4_z_us r 1 0 h19)
    (cut5_1_z_us r 1 4 h22)
    (cut5_6_z_us r 1 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_4_z_us r 5 0 h18)
    (cut6_1_z_us r 5 4 h21)
    (cut6_5_z_us r 5 1 h15)

theorem seed23519 (r : Model) : Yes (asgn r) (seeds 23519) :=
  moveClause r 23519 (sparseMask 0x47018f0267028102af0547059905c7063d068506af07b1082d0a1d0b230b253087308d30bf30c130e930eb30ed30f132b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6564 r) rfl
  let h7 := neg h (eq6562 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 1 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h11)
    (cut0_1_7_us r 4 h13)
    (cut0_5_7_us r 1 h9)
    (cut0_7_z_5s r 7 h8)
    (cut4_0_z_7s r 0 h10)
    (cut4_1_z_us r 0 4 h23)
    (cut4_5_z_us r 0 1 h16)
    (cut4_7_z_5s r 0 h5)
    (cut1_0_z_7s r 4 h12)
    (cut1_4_z_us r 4 0 h20)
    (cut1_5_z_us r 4 1 h17)
    (cut1_7_z_5s r 4 h7)
    (cut5_0_z_7s r 1 h6)
    (cut5_4_z_us r 1 0 h19)
    (cut5_1_z_us r 1 4 h22)
    (cut5_7_z_us r 1 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_4_z_us r 5 0 h18)
    (cut7_1_z_us r 5 4 h21)
    (cut7_5_z_us r 5 1 h15)

end ElevenFiveSAT
