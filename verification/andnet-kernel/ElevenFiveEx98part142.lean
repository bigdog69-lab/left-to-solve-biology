import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22725 (r : Model) : Yes (asgn r) (seeds 22725) :=
  moveClause r 22725 (sparseMask 0x690145016d02010281029902f903a70625063d069b06e7076f09d109e10a1d307d308330e130e330e531233127323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_5_z_us r 2 1 h17)
    (cut0_6_z_5s r 2 h11)
    (cut0_2_z_6s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_6_z_5s r 0 h10)
    (cut1_2_z_6s r 0 h6)
    (cut5_0_z_us r 1 2 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_6_z_us r 1 5 h14)
    (cut5_2_z_6s r 1 h7)
    (cut6_0_z_us r 5 2 h22)
    (cut6_1_z_us r 5 0 h19)
    (cut6_5_z_us r 5 1 h15)
    (cut6_2_z_us r 5 6 h18)
    (cut2_0_6_us r 2 h12)
    (cut2_1_6_us r 0 h5)
    (cut2_5_6_us r 1 h8)
    (cut2_6_z_5s r 6 h9)

theorem seed22726 (r : Model) : Yes (asgn r) (seeds 22726) :=
  moveClause r 22726 (sparseMask 0x690145016d020102810299040704af0625063d069b06e7076f09e109e90a1d307f308530e130e331113115323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6582 r) rfl
  let h9 := neg h (eq6580 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_5_z_us r 3 1 h17)
    (cut0_6_z_5s r 3 h11)
    (cut0_3_z_6s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_6_z_5s r 0 h10)
    (cut1_3_z_6s r 0 h9)
    (cut5_0_z_us r 1 3 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_6_z_us r 1 5 h14)
    (cut5_3_z_6s r 1 h5)
    (cut6_0_z_us r 5 3 h22)
    (cut6_1_z_us r 5 0 h19)
    (cut6_5_z_us r 5 1 h15)
    (cut6_3_z_us r 5 6 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_1_6_us r 0 h8)
    (cut3_5_6_us r 1 h6)
    (cut3_6_z_5s r 6 h7)

theorem seed22731 (r : Model) : Yes (asgn r) (seeds 22731) :=
  moveClause r 22731 (sparseMask 0x47018f0281029902af063d069b06af06e7076f078107b5083d09e10a1d3087308d30e330e930f1312b312d3131333f3341) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6860 r) rfl
  let h6 := neg h (eq6859 r) rfl
  let h7 := neg h (eq6596 r) rfl
  let h8 := neg h (eq6594 r) rfl
  let h9 := neg h (eq6593 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6514 r) rfl
  let h14 := neg h (eq6511 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq800 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h14)
    (cut0_5_7_us r 1 h11)
    (cut0_6_7_5s r h6)
    (cut0_7_z_6s r 7 h9)
    (cut1_0_z_7s r 0 h13)
    (cut1_5_z_us r 0 1 h20)
    (cut1_6_z_5s r 0 h12)
    (cut1_7_z_6s r 0 h8)
    (cut5_0_z_7s r 1 h10)
    (cut5_1_z_us r 1 0 h23)
    (cut5_6_z_us r 1 5 h17)
    (cut5_7_z_6s r 1 h5)
    (cut6_0_z_7s r 5 h7)
    (cut6_1_z_us r 5 0 h22)
    (cut6_5_z_us r 5 1 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut7_0_z_us r 6 7 h24)
    (cut7_1_z_us r 6 0 h21)
    (cut7_5_z_us r 6 1 h18)
    (cut7_6_z_us r 6 5 h16)

theorem seed22734 (r : Model) : Yes (asgn r) (seeds 22734) :=
  moveClause r 22734 (sparseMask 0x5101ab0281029902c3063d069b06c106e7076f0791086908e309e10a1d3093309930e330f330fb31353137313b33433345) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6862 r) rfl
  let h6 := neg h (eq6861 r) rfl
  let h7 := neg h (eq6601 r) rfl
  let h8 := neg h (eq6599 r) rfl
  let h9 := neg h (eq6598 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq800 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h14)
    (cut0_5_8_us r 1 h11)
    (cut0_6_8_5s r h6)
    (cut0_8_z_6s r 8 h9)
    (cut1_0_z_8s r 0 h13)
    (cut1_5_z_us r 0 1 h20)
    (cut1_6_z_5s r 0 h12)
    (cut1_8_z_6s r 0 h8)
    (cut5_0_z_8s r 1 h10)
    (cut5_1_z_us r 1 0 h23)
    (cut5_6_z_us r 1 5 h17)
    (cut5_8_z_6s r 1 h5)
    (cut6_0_z_8s r 5 h7)
    (cut6_1_z_us r 5 0 h22)
    (cut6_5_z_us r 5 1 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut8_0_z_us r 6 8 h24)
    (cut8_1_z_us r 6 0 h21)
    (cut8_5_z_us r 6 1 h18)
    (cut8_6_z_us r 6 5 h16)

theorem seed22739 (r : Model) : Yes (asgn r) (seeds 22739) :=
  moveClause r 22739 (sparseMask 0x6502810299063d069b06e7076f097509c709e10a1d30ab30b130e33107310f3149314b314f334b334d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6866 r) rfl
  let h6 := neg h (eq6865 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6609 r) rfl
  let h9 := neg h (eq6608 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 0 1 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h14)
    (cut0_5_10_us r 1 h11)
    (cut0_6_10_5s r h6)
    (cut0_10_z_6s r 10 h9)
    (cut1_0_z_10s r 0 h13)
    (cut1_5_z_us r 0 1 h18)
    (cut1_6_z_5s r 0 h12)
    (cut1_10_z_6s r 0 h8)
    (cut5_0_z_10s r 1 h10)
    (cut5_1_z_us r 1 0 h20)
    (cut5_6_z_us r 1 5 h16)
    (cut5_10_z_6s r 1 h5)
    (cut6_0_z_10s r 5 h7)
    (cut6_1_z_us r 5 0 h19)
    (cut6_5_z_us r 5 1 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)

theorem seed22740 (r : Model) : Yes (asgn r) (seeds 22740) :=
  moveClause r 22740 (sparseMask 0x690145018f0201028102af02ff03bd0625063d06af07b1082d09d109e10a1d3089308f30eb30ed30ef3163316732513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_5_z_us r 2 1 h17)
    (cut0_7_z_5s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_7_z_5s r 0 h10)
    (cut1_2_z_7s r 0 h6)
    (cut5_0_z_us r 1 2 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_7_z_us r 1 5 h14)
    (cut5_2_z_7s r 1 h7)
    (cut7_0_z_us r 5 2 h22)
    (cut7_1_z_us r 5 0 h19)
    (cut7_5_z_us r 5 1 h15)
    (cut7_2_z_us r 5 7 h18)
    (cut2_0_7_us r 2 h12)
    (cut2_1_7_us r 0 h5)
    (cut2_5_7_us r 1 h8)
    (cut2_7_z_5s r 7 h9)

theorem seed22741 (r : Model) : Yes (asgn r) (seeds 22741) :=
  moveClause r 22741 (sparseMask 0x690145018f0201028102af040d04c50625063d06af07b1082d09e109e90a1d308b309130eb30ed3151315532353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_5_z_us r 3 1 h17)
    (cut0_7_z_5s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_7_z_5s r 0 h10)
    (cut1_3_z_7s r 0 h9)
    (cut5_0_z_us r 1 3 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_7_z_us r 1 5 h14)
    (cut5_3_z_7s r 1 h5)
    (cut7_0_z_us r 5 3 h22)
    (cut7_1_z_us r 5 0 h19)
    (cut7_5_z_us r 5 1 h15)
    (cut7_3_z_us r 5 7 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_1_7_us r 0 h8)
    (cut3_5_7_us r 1 h6)
    (cut3_7_z_5s r 7 h7)

theorem seed22742 (r : Model) : Yes (asgn r) (seeds 22742) :=
  moveClause r 22742 (sparseMask 0x690145018f0201028102af051505c70625063d06af07b1082d09e109fd0a1d30bf30c130eb30ed3159315d32b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6618 r) rfl
  let h9 := neg h (eq6616 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h21)
    (cut0_5_z_us r 4 1 h17)
    (cut0_7_z_5s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_7_z_5s r 0 h10)
    (cut1_4_z_7s r 0 h9)
    (cut5_0_z_us r 1 4 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_7_z_us r 1 5 h14)
    (cut5_4_z_7s r 1 h5)
    (cut7_0_z_us r 5 4 h22)
    (cut7_1_z_us r 5 0 h19)
    (cut7_5_z_us r 5 1 h15)
    (cut7_4_z_us r 5 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_1_7_us r 0 h8)
    (cut4_5_7_us r 1 h6)
    (cut4_7_z_5s r 7 h7)

theorem seed22746 (r : Model) : Yes (asgn r) (seeds 22746) :=
  moveClause r 22746 (sparseMask 0x3d018f028102af063d06af06ed078107b1082d083d09e10a1d307b308130df30e730ed312931313169316d334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_5_6_us r 1 h14)
    (cut0_7_6_5s r h7)
    (cut0_6_z_7s r 6 h11)
    (cut1_0_z_6s r 0 h15)
    (cut1_5_z_us r 0 1 h21)
    (cut1_7_z_5s r 0 h12)
    (cut1_6_z_7s r 0 h9)
    (cut5_0_z_6s r 1 h13)
    (cut5_1_z_us r 1 0 h23)
    (cut5_7_z_us r 1 5 h18)
    (cut5_6_z_7s r 1 h6)
    (cut7_0_z_us r 5 6 h24)
    (cut7_1_z_us r 5 0 h22)
    (cut7_5_z_us r 5 1 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut6_0_7_us r 6 h10)
    (cut6_1_7_us r 0 h8)
    (cut6_5_7_us r 1 h5)
    (cut6_7_z_us r 7 5 h17)

theorem seed22749 (r : Model) : Yes (asgn r) (seeds 22749) :=
  moveClause r 22749 (sparseMask 0x5101ab028102af02c3063d06af06c107b1082d084b086d08ef09e10a1d3093309930ed30f330fb31733175317933553357) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6871 r) rfl
  let h6 := neg h (eq6870 r) rfl
  let h7 := neg h (eq6632 r) rfl
  let h8 := neg h (eq6630 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq800 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h14)
    (cut0_5_8_us r 1 h11)
    (cut0_7_8_5s r h6)
    (cut0_8_z_7s r 8 h9)
    (cut1_0_z_8s r 0 h13)
    (cut1_5_z_us r 0 1 h20)
    (cut1_7_z_5s r 0 h12)
    (cut1_8_z_7s r 0 h8)
    (cut5_0_z_8s r 1 h10)
    (cut5_1_z_us r 1 0 h23)
    (cut5_7_z_us r 1 5 h17)
    (cut5_8_z_7s r 1 h5)
    (cut7_0_z_8s r 5 h7)
    (cut7_1_z_us r 5 0 h22)
    (cut7_5_z_us r 5 1 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_1_z_us r 7 0 h21)
    (cut8_5_z_us r 7 1 h18)
    (cut8_7_z_us r 7 5 h16)

theorem seed22754 (r : Model) : Yes (asgn r) (seeds 22754) :=
  moveClause r 22754 (sparseMask 0x69014501ab0201028102c3030503d10625063d06c1086508d509d109e10a1d3095309b30f530f730f931a131a532673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_5_z_us r 2 1 h17)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_8_z_5s r 0 h10)
    (cut1_2_z_8s r 0 h6)
    (cut5_0_z_us r 1 2 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_8_z_us r 1 5 h14)
    (cut5_2_z_8s r 1 h7)
    (cut8_0_z_us r 5 2 h22)
    (cut8_1_z_us r 5 0 h19)
    (cut8_5_z_us r 5 1 h15)
    (cut8_2_z_us r 5 8 h18)
    (cut2_0_8_us r 2 h12)
    (cut2_1_8_us r 0 h5)
    (cut2_5_8_us r 1 h8)
    (cut2_8_z_5s r 8 h9)

theorem seed22755 (r : Model) : Yes (asgn r) (seeds 22755) :=
  moveClause r 22755 (sparseMask 0x69014501ab0201028102c3041304d90625063d06c1086508d509e109e90a1d3097309d30f530f7318f31933237326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_5_z_us r 3 1 h17)
    (cut0_8_z_5s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_8_z_5s r 0 h10)
    (cut1_3_z_8s r 0 h9)
    (cut5_0_z_us r 1 3 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_8_z_us r 1 5 h14)
    (cut5_3_z_8s r 1 h5)
    (cut8_0_z_us r 5 3 h22)
    (cut8_1_z_us r 5 0 h19)
    (cut8_5_z_us r 5 1 h15)
    (cut8_3_z_us r 5 8 h18)
    (cut3_0_8_us r 3 h12)
    (cut3_1_8_us r 0 h8)
    (cut3_5_8_us r 1 h6)
    (cut3_8_z_5s r 8 h7)

theorem seed22756 (r : Model) : Yes (asgn r) (seeds 22756) :=
  moveClause r 22756 (sparseMask 0x69014501ab0201028102c3051b05db0625063d06c1086508d509e109fd0a1d30c330c530f530f73197319b32b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h21)
    (cut0_5_z_us r 4 1 h17)
    (cut0_8_z_5s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_5_z_us r 0 1 h16)
    (cut1_8_z_5s r 0 h10)
    (cut1_4_z_8s r 0 h9)
    (cut5_0_z_us r 1 4 h23)
    (cut5_1_z_us r 1 0 h20)
    (cut5_8_z_us r 1 5 h14)
    (cut5_4_z_8s r 1 h5)
    (cut8_0_z_us r 5 4 h22)
    (cut8_1_z_us r 5 0 h19)
    (cut8_5_z_us r 5 1 h15)
    (cut8_4_z_us r 5 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_1_8_us r 0 h8)
    (cut4_5_8_us r 1 h6)
    (cut4_8_z_5s r 8 h7)

theorem seed22760 (r : Model) : Yes (asgn r) (seeds 22760) :=
  moveClause r 22760 (sparseMask 0x3d01ab028102c3063d06c106f30791086508d508e309e10a1d307b308130df30e730f73133313b31a731ab336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6567 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_5_6_us r 1 h14)
    (cut0_8_6_5s r h7)
    (cut0_6_z_8s r 6 h11)
    (cut1_0_z_6s r 0 h15)
    (cut1_5_z_us r 0 1 h21)
    (cut1_8_z_5s r 0 h12)
    (cut1_6_z_8s r 0 h9)
    (cut5_0_z_6s r 1 h13)
    (cut5_1_z_us r 1 0 h23)
    (cut5_8_z_us r 1 5 h18)
    (cut5_6_z_8s r 1 h6)
    (cut8_0_z_us r 5 6 h24)
    (cut8_1_z_us r 5 0 h22)
    (cut8_5_z_us r 5 1 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_0_8_us r 6 h10)
    (cut6_1_8_us r 0 h8)
    (cut6_5_8_us r 1 h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed22765 (r : Model) : Yes (asgn r) (seeds 22765) :=
  moveClause r 22765 (sparseMask 0x4701ab028102c3063d06c107bb084b086508d508ef09e10a1d3087308d30e930f130f73171317931af31b333673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6567 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h16)
    (cut0_5_7_us r 1 h14)
    (cut0_8_7_5s r h7)
    (cut0_7_z_8s r 7 h11)
    (cut1_0_z_7s r 0 h15)
    (cut1_5_z_us r 0 1 h21)
    (cut1_8_z_5s r 0 h12)
    (cut1_7_z_8s r 0 h9)
    (cut5_0_z_7s r 1 h13)
    (cut5_1_z_us r 1 0 h23)
    (cut5_8_z_us r 1 5 h18)
    (cut5_7_z_8s r 1 h6)
    (cut8_0_z_us r 5 7 h24)
    (cut8_1_z_us r 5 0 h22)
    (cut8_5_z_us r 5 1 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_1_8_us r 0 h8)
    (cut7_5_8_us r 1 h5)
    (cut7_8_z_us r 8 5 h17)

theorem seed22774 (r : Model) : Yes (asgn r) (seeds 22774) :=
  moveClause r 22774 (sparseMask 0x3d01c0028102d4063d06d006f9079e08fd0957096109e10a1d307b308130df30e73101313d314531df31e3337533773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6886 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 1 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_5_6_us r 1 h14)
    (cut0_9_6_5s r h7)
    (cut0_6_z_9s r 6 h11)
    (cut1_0_z_6s r 0 h15)
    (cut1_5_z_us r 0 1 h19)
    (cut1_9_z_5s r 0 h12)
    (cut1_6_z_9s r 0 h9)
    (cut5_0_z_6s r 1 h13)
    (cut5_1_z_us r 1 0 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_6_z_9s r 1 h6)
    (cut9_0_z_up r 5 6 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_5_z_up r 5 1 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_0_9_us r 6 h10)
    (cut6_1_9_us r 0 h8)
    (cut6_5_9_us r 1 h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed22778 (r : Model) : Yes (asgn r) (seeds 22778) :=
  moveClause r 22778 (sparseMask 0x4701c0028102d4063d06d007c1085608fd0957096909e10a1d3087308d30e930f13101317b318331e731eb337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h16)
    (cut0_5_7_us r 1 h14)
    (cut0_9_7_5s r h7)
    (cut0_7_z_9s r 7 h11)
    (cut1_0_z_7s r 0 h15)
    (cut1_5_z_us r 0 1 h19)
    (cut1_9_z_5s r 0 h12)
    (cut1_7_z_9s r 0 h9)
    (cut5_0_z_7s r 1 h13)
    (cut5_1_z_us r 1 0 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_7_z_9s r 1 h6)
    (cut9_0_z_up r 5 7 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_5_z_up r 5 1 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut7_0_9_us r 7 h10)
    (cut7_1_9_us r 0 h8)
    (cut7_5_9_us r 1 h5)
    (cut7_9_z_us r 9 5 h17)

theorem seed22781 (r : Model) : Yes (asgn r) (seeds 22781) :=
  moveClause r 22781 (sparseMask 0x5101aa01c0028102c202d4063d06c006d0087308f608fd0957096e09e10a1d3093309930f330fb310131b731ef33813383) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6893 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6572 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_5_8_us r 1 h11)
    (cut0_9_8_5s r h6)
    (cut0_8_z_9s r 8 h8)
    (cut1_0_z_8s r 0 h12)
    (cut1_5_z_us r 0 1 h15)
    (cut1_9_z_5s r 0 h9)
    (cut1_8_z_9s r 0 h7)
    (cut5_0_z_8s r 1 h10)
    (cut5_1_z_us r 1 0 h16)
    (cut5_9_z_us r 1 5 h14)
    (cut5_8_z_9s r 1 h5)
    (cut9_0_z_up r 5 8 h18)
    (cut9_1_z_up r 5 0 h20)
    (cut9_5_z_up r 5 1 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_5_9_up r 1 h21)
    (cut8_9_z_up r 9 5 h24)

theorem seed22787 (r : Model) : Yes (asgn r) (seeds 22787) :=
  moveClause r 22787 (sparseMask 0x3d0281063d06ff097109bf09c709e10a1d307b308130df30e7310b3147314f321332173389338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 0 1 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_5_6_us r 1 h14)
    (cut0_10_6_5s r h7)
    (cut0_6_z_10s r 6 h11)
    (cut1_0_z_6s r 0 h15)
    (cut1_5_z_us r 0 1 h19)
    (cut1_10_z_5s r 0 h12)
    (cut1_6_z_10s r 0 h9)
    (cut5_0_z_6s r 1 h13)
    (cut5_1_z_us r 1 0 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_6_z_10s r 1 h6)
    (cut10_0_z_up r 5 6)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h10)
    (cut6_1_10_us r 0 h8)
    (cut6_5_10_us r 1 h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed22791 (r : Model) : Yes (asgn r) (seeds 22791) :=
  moveClause r 22791 (sparseMask 0x470281063d07c7097109bf09cd09e10a1d3087308d30e930f1310b3185318d321b321f338f33913393) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6901 r) rfl
  let h6 := neg h (eq6900 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 0 1 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h16)
    (cut0_5_7_us r 1 h14)
    (cut0_10_7_5s r h7)
    (cut0_7_z_10s r 7 h11)
    (cut1_0_z_7s r 0 h15)
    (cut1_5_z_us r 0 1 h19)
    (cut1_10_z_5s r 0 h12)
    (cut1_7_z_10s r 0 h9)
    (cut5_0_z_7s r 1 h13)
    (cut5_1_z_us r 1 0 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_7_z_10s r 1 h6)
    (cut10_0_z_up r 5 7)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut7_0_10_us r 7 h10)
    (cut7_1_10_us r 0 h8)
    (cut7_5_10_us r 1 h5)
    (cut7_10_z_us r 10 5 h17)

theorem seed22794 (r : Model) : Yes (asgn r) (seeds 22794) :=
  moveClause r 22794 (sparseMask 0x5101a6028102c0063d06be0879097109bf09d009e10a1d3093309930f330fb310b31bf322333953397) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6903 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6577 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_5_8_us r 1 h11)
    (cut0_10_8_5s r h6)
    (cut0_8_z_10s r 8 h8)
    (cut1_0_z_8s r 0 h12)
    (cut1_5_z_us r 0 1 h15)
    (cut1_10_z_5s r 0 h9)
    (cut1_8_z_10s r 0 h7)
    (cut5_0_z_8s r 1 h10)
    (cut5_1_z_us r 1 0 h16)
    (cut5_10_z_us r 1 5 h14)
    (cut5_8_z_10s r 1 h5)
    (cut10_0_z_up r 5 8)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_5_10_up r 1 h19)
    (cut8_10_z_up r 10 5 h20)

theorem seed22800 (r : Model) : Yes (asgn r) (seeds 22800) :=
  moveClause r 22800 (sparseMask 0x5b0281063d090f097109bf09e10a1d309f30a530fd3105310b31f332273399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6577 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  fiveTest r.q 0 1 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_5_9_us r 1 h11)
    (cut0_10_9_5s r h6)
    (cut0_9_z_10s r 9 h8)
    (cut1_0_z_9s r 0 h12)
    (cut1_5_z_us r 0 1 h15)
    (cut1_10_z_5s r 0 h9)
    (cut1_9_z_10s r 0 h7)
    (cut5_0_z_9s r 1 h10)
    (cut5_1_z_us r 1 0 h16)
    (cut5_10_z_us r 1 5 h14)
    (cut5_9_z_10s r 1 h5)
    (cut10_0_z_up r 5 9)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)

theorem seed22818 (r : Model) : Yes (asgn r) (seeds 22818) :=
  moveClause r 22818 (sparseMask 0x6900a3016d0201022302990315033103a7050f05b107030719072f075b09d109e10a2b0b3330bb30bd3119311b311d311f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 6 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_6_z_us r 2 1 h14)
    (cut0_4_z_6s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut1_0_z_us r 0 2 h24)
    (cut1_6_z_us r 0 1 h13)
    (cut1_4_z_6s r 0 h8)
    (cut1_2_z_us r 0 4 h17)
    (cut6_0_z_us r 1 2 h22)
    (cut6_1_z_us r 1 0 h19)
    (cut6_4_z_us r 1 6 h15)
    (cut6_2_z_us r 1 4 h16)
    (cut4_0_6_us r 2 h9)
    (cut4_1_6_us r 0 h6)
    (cut4_6_z_us r 6 1 h11)
    (cut4_2_6_us r 4 h5)
    (cut2_0_z_us r 4 2 h23)
    (cut2_1_z_us r 4 0 h20)
    (cut2_6_z_us r 4 1 h12)
    (cut2_4_z_6s r 4 h7)

theorem seed22819 (r : Model) : Yes (asgn r) (seeds 22819) :=
  moveClause r 22819 (sparseMask 0x330145016d02810299050f05b10625063d069b0719075b076f09e10a2b0b4d306f307530e13119311d32b932bb332b332d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6850 r) rfl
  let h6 := neg h (eq6849 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6586 r) rfl
  let h10 := neg h (eq6584 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 1 6 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_5_us r 0 h13)
    (cut0_6_5_us r 1 h11)
    (cut0_4_5_6s r h6)
    (cut0_5_z_us r 5 4 h19)
    (cut1_0_z_5s r 0 h12)
    (cut1_6_z_us r 0 1 h16)
    (cut1_4_z_6s r 0 h10)
    (cut1_5_z_us r 0 4 h18)
    (cut6_0_z_us r 1 5 h23)
    (cut6_1_z_us r 1 0 h21)
    (cut6_4_z_us r 1 6 h20)
    (cut6_5_z_us r 1 4 h17)
    (cut4_0_6_5s r h5)
    (cut4_1_6_us r 0 h9)
    (cut4_6_z_us r 6 1 h15)
    (cut4_5_6_us r 4 h8)
    (cut5_0_z_us r 4 5 h24)
    (cut5_1_z_us r 4 0 h22)
    (cut5_6_z_us r 4 1 h14)
    (cut5_4_z_6s r 4 h7)

theorem seed22822 (r : Model) : Yes (asgn r) (seeds 22822) :=
  moveClause r 22822 (sparseMask 0x47018f029902af050f05b105c70719075b078107cb07df083d09e10a2b0b633087308d3119311d3129313132bd33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 6 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_6_7_us r 1 h9)
    (cut0_4_7_6s r h6)
    (cut0_7_z_us r 7 4 h16)
    (cut1_0_z_7s r 0 h12)
    (cut1_6_z_us r 0 1 h19)
    (cut1_4_z_6s r 0 h11)
    (cut1_7_z_us r 0 4 h15)
    (cut6_0_z_7s r 1 h8)
    (cut6_1_z_us r 1 0 h23)
    (cut6_4_z_us r 1 6 h21)
    (cut6_7_z_us r 1 4 h14)
    (cut4_0_6_7s r h5)
    (cut4_1_6_us r 0 h10)
    (cut4_6_z_us r 6 1 h18)
    (cut4_7_6_us r 4 h7)
    (cut7_0_z_us r 4 7 h24)
    (cut7_1_z_us r 4 0 h22)
    (cut7_6_z_us r 4 1 h17)
    (cut7_4_z_us r 4 6 h20)

theorem seed22827 (r : Model) : Yes (asgn r) (seeds 22827) :=
  moveClause r 22827 (sparseMask 0x5b01c0029902d4050f05b105ec0719075b079e09130921096109e10a2b0b71309f30a53119311d313d314532c133c533c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6927 r) rfl
  let h6 := neg h (eq6926 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 1 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_6_9_us r 1 h9)
    (cut0_4_9_6s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut1_0_z_9s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut1_4_z_6s r 0 h11)
    (cut1_9_z_us r 0 4 h15)
    (cut6_0_z_9s r 1 h8)
    (cut6_1_z_us r 1 0 h20)
    (cut6_4_z_us r 1 6 h19)
    (cut6_9_z_us r 1 4 h14)
    (cut4_0_6_9s r h5)
    (cut4_1_6_us r 0 h10)
    (cut4_6_z_us r 6 1 h17)
    (cut4_9_6_us r 4 h7)
    (cut9_0_z_up r 4 9 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_6_z_up r 4 1 h24)
    (cut9_4_z_up r 4 6 h23)

theorem seed22830 (r : Model) : Yes (asgn r) (seeds 22830) :=
  moveClause r 22830 (sparseMask 0x69016d0201029902f303a70609069b07030719076f09d109e10a2b3071307730df30e530e73121312331253127322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6588 r) rfl
  let h11 := neg h (eq6559 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h22)
    (cut0_6_z_us r 2 1 h18)
    (cut0_5_z_6s r 2 h13)
    (cut0_2_z_5s r 2 h15)
    (cut1_0_z_us r 0 2 h24)
    (cut1_6_z_us r 0 1 h17)
    (cut1_5_z_6s r 0 h10)
    (cut1_2_z_5s r 0 h6)
    (cut6_0_z_us r 1 2 h23)
    (cut6_1_z_us r 1 0 h21)
    (cut6_5_z_us r 1 6 h19)
    (cut6_2_z_us r 1 5 h20)
    (cut5_0_6_us r 2 h11)
    (cut5_1_6_us r 0 h8)
    (cut5_6_z_us r 6 1 h16)
    (cut5_2_6_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_1_5_us r 0 h5)
    (cut2_6_5_us r 1 h12)
    (cut2_5_z_6s r 5 h9)

theorem seed22833 (r : Model) : Yes (asgn r) (seeds 22833) :=
  moveClause r 22833 (sparseMask 0x47018f029902af0609069b06af0719076f078107b1083d09e10a2b3087308d30eb30ed3121312531293131334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_6_7_us r 1 h9)
    (cut0_5_7_6s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut1_0_z_7s r 0 h14)
    (cut1_6_z_us r 0 1 h19)
    (cut1_5_z_6s r 0 h11)
    (cut1_7_z_5s r 0 h12)
    (cut6_0_z_7s r 1 h8)
    (cut6_1_z_us r 1 0 h23)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut5_0_6_7s r h5)
    (cut5_1_6_us r 0 h10)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_0_z_us r 5 7 h24)
    (cut7_1_z_us r 5 0 h22)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed22836 (r : Model) : Yes (asgn r) (seeds 22836) :=
  moveClause r 22836 (sparseMask 0x5101ab029902c30609069b06c10719076f0791086508e309e10a2b3093309930f530f7312131253133313b334533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6567 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h15)
    (cut0_6_8_us r 1 h9)
    (cut0_5_8_6s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut1_0_z_8s r 0 h14)
    (cut1_6_z_us r 0 1 h19)
    (cut1_5_z_6s r 0 h11)
    (cut1_8_z_5s r 0 h12)
    (cut6_0_z_8s r 1 h8)
    (cut6_1_z_us r 1 0 h23)
    (cut6_5_z_us r 1 6 h21)
    (cut6_8_z_us r 1 5 h16)
    (cut5_0_6_8s r h5)
    (cut5_1_6_us r 0 h10)
    (cut5_6_z_us r 6 1 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_1_z_us r 5 0 h22)
    (cut8_6_z_us r 5 1 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed22839 (r : Model) : Yes (asgn r) (seeds 22839) :=
  moveClause r 22839 (sparseMask 0x5b01c0029902d40609069b06d00719076f079e08fd096109e10a2b309f30a530ff310131213125313d3145334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 1 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h15)
    (cut0_6_9_us r 1 h9)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut1_0_z_9s r 0 h14)
    (cut1_6_z_us r 0 1 h18)
    (cut1_5_z_6s r 0 h11)
    (cut1_9_z_5s r 0 h12)
    (cut6_0_z_9s r 1 h8)
    (cut6_1_z_us r 1 0 h20)
    (cut6_5_z_us r 1 6 h19)
    (cut6_9_z_us r 1 5 h16)
    (cut5_0_6_9s r h5)
    (cut5_1_6_us r 0 h10)
    (cut5_6_z_us r 6 1 h17)
    (cut5_9_6_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_6_z_up r 5 1 h24)
    (cut9_5_z_up r 5 6 h23)

theorem seed22842 (r : Model) : Yes (asgn r) (seeds 22842) :=
  moveClause r 22842 (sparseMask 0x69016d018f0201029902af02ff03bd07030719078107b5083d09d109e10a2b3089308f312b312d312f316b316f32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_6_z_us r 2 1 h17)
    (cut0_7_z_6s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_7_z_6s r 0 h10)
    (cut1_2_z_7s r 0 h6)
    (cut6_0_z_us r 1 2 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_7_z_us r 1 6 h14)
    (cut6_2_z_7s r 1 h7)
    (cut7_0_z_us r 6 2 h22)
    (cut7_1_z_us r 6 0 h19)
    (cut7_6_z_us r 6 1 h15)
    (cut7_2_z_us r 6 7 h18)
    (cut2_0_7_us r 2 h12)
    (cut2_1_7_us r 0 h5)
    (cut2_6_7_us r 1 h8)
    (cut2_7_z_6s r 7 h9)

theorem seed22843 (r : Model) : Yes (asgn r) (seeds 22843) :=
  moveClause r 22843 (sparseMask 0x69016d018f0201029902af040d04c507030719078107b5083d09e109e90a2b308b3091312b312d315131553249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_6_z_us r 3 1 h17)
    (cut0_7_z_6s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_7_z_6s r 0 h10)
    (cut1_3_z_7s r 0 h9)
    (cut6_0_z_us r 1 3 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_7_z_us r 1 6 h14)
    (cut6_3_z_7s r 1 h5)
    (cut7_0_z_us r 6 3 h22)
    (cut7_1_z_us r 6 0 h19)
    (cut7_6_z_us r 6 1 h15)
    (cut7_3_z_us r 6 7 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_1_7_us r 0 h8)
    (cut3_6_7_us r 1 h6)
    (cut3_7_z_6s r 7 h7)

theorem seed22844 (r : Model) : Yes (asgn r) (seeds 22844) :=
  moveClause r 22844 (sparseMask 0x69016d018f0201029902af051505c707030719078107b5083d09e109fd0a2b30bf30c1312b312d3159315d32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6618 r) rfl
  let h9 := neg h (eq6616 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h21)
    (cut0_6_z_us r 4 1 h17)
    (cut0_7_z_6s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_7_z_6s r 0 h10)
    (cut1_4_z_7s r 0 h9)
    (cut6_0_z_us r 1 4 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_7_z_us r 1 6 h14)
    (cut6_4_z_7s r 1 h5)
    (cut7_0_z_us r 6 4 h22)
    (cut7_1_z_us r 6 0 h19)
    (cut7_6_z_us r 6 1 h15)
    (cut7_4_z_us r 6 7 h18)
    (cut4_0_7_us r 4 h12)
    (cut4_1_7_us r 0 h8)
    (cut4_6_7_us r 1 h6)
    (cut4_7_z_6s r 7 h7)

theorem seed22845 (r : Model) : Yes (asgn r) (seeds 22845) :=
  moveClause r 22845 (sparseMask 0x33016d018f029902af060f06af0719078107b5083d09e10a2b306f307530e130e930f1312d316131653341334f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6622 r) rfl
  let h10 := neg h (eq6620 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h16)
    (cut0_6_5_us r 1 h14)
    (cut0_7_5_6s r h7)
    (cut0_5_z_7s r 5 h13)
    (cut1_0_z_5s r 0 h15)
    (cut1_6_z_us r 0 1 h19)
    (cut1_7_z_6s r 0 h11)
    (cut1_5_z_7s r 0 h10)
    (cut6_0_z_us r 1 5 h24)
    (cut6_1_z_us r 1 0 h22)
    (cut6_7_z_us r 1 6 h17)
    (cut6_5_z_7s r 1 h5)
    (cut7_0_z_us r 6 5 h23)
    (cut7_1_z_us r 6 0 h21)
    (cut7_6_z_us r 6 1 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_1_7_us r 0 h9)
    (cut5_6_7_us r 1 h6)
    (cut5_7_z_6s r 7 h8)

theorem seed22848 (r : Model) : Yes (asgn r) (seeds 22848) :=
  moveClause r 22848 (sparseMask 0x5101ab029902af02c307190781079107b5083d084b086d08ef09e10a2b30933099312d3133313b31733175317933dd33df) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6939 r) rfl
  let h6 := neg h (eq6938 r) rfl
  let h7 := neg h (eq6632 r) rfl
  let h8 := neg h (eq6630 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq910 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h14)
    (cut0_6_8_us r 1 h11)
    (cut0_7_8_6s r h6)
    (cut0_8_z_7s r 8 h9)
    (cut1_0_z_8s r 0 h13)
    (cut1_6_z_us r 0 1 h20)
    (cut1_7_z_6s r 0 h12)
    (cut1_8_z_7s r 0 h8)
    (cut6_0_z_8s r 1 h10)
    (cut6_1_z_us r 1 0 h23)
    (cut6_7_z_us r 1 6 h17)
    (cut6_8_z_7s r 1 h5)
    (cut7_0_z_8s r 6 h7)
    (cut7_1_z_us r 6 0 h22)
    (cut7_6_z_us r 6 1 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_1_z_us r 7 0 h21)
    (cut8_6_z_us r 7 1 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed22851 (r : Model) : Yes (asgn r) (seeds 22851) :=
  moveClause r 22851 (sparseMask 0x5b01c0029902af02d407190781079e07b5083d08560905096909e10a2b309f30a5312d313d3145317d317f318333e133e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6941 r) rfl
  let h6 := neg h (eq6940 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6526 r) rfl
  let h14 := neg h (eq6523 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h14)
    (cut0_6_9_us r 1 h11)
    (cut0_7_9_6s r h6)
    (cut0_9_z_7s r 9 h9)
    (cut1_0_z_9s r 0 h13)
    (cut1_6_z_us r 0 1 h18)
    (cut1_7_z_6s r 0 h12)
    (cut1_9_z_7s r 0 h8)
    (cut6_0_z_9s r 1 h10)
    (cut6_1_z_us r 1 0 h20)
    (cut6_7_z_us r 1 6 h16)
    (cut6_9_z_7s r 1 h5)
    (cut7_0_z_9s r 6 h7)
    (cut7_1_z_us r 6 0 h19)
    (cut7_6_z_us r 6 1 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_6_z_up r 7 1 h23)
    (cut9_7_z_up r 7 6 h24)

theorem seed22854 (r : Model) : Yes (asgn r) (seeds 22854) :=
  moveClause r 22854 (sparseMask 0x65029902af0719078107b5083d097909cd09e10a2b30ab30b1312d3147314f31873189318d33e533e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6943 r) rfl
  let h6 := neg h (eq6942 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 0 1 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h14)
    (cut0_6_10_us r 1 h11)
    (cut0_7_10_6s r h6)
    (cut0_10_z_7s r 10 h9)
    (cut1_0_z_10s r 0 h13)
    (cut1_6_z_us r 0 1 h18)
    (cut1_7_z_6s r 0 h12)
    (cut1_10_z_7s r 0 h8)
    (cut6_0_z_10s r 1 h10)
    (cut6_1_z_us r 1 0 h20)
    (cut6_7_z_us r 1 6 h16)
    (cut6_10_z_7s r 1 h5)
    (cut7_0_z_10s r 6 h7)
    (cut7_1_z_us r 6 0 h19)
    (cut7_6_z_us r 6 1 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)

theorem seed22855 (r : Model) : Yes (asgn r) (seeds 22855) :=
  moveClause r 22855 (sparseMask 0x69016d01ab0201029902c3030503d1070307190791086908e309d109e10a2b3095309b31353137313931a931ad32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6656 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_6_z_us r 2 1 h17)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_8_z_6s r 0 h10)
    (cut1_2_z_8s r 0 h6)
    (cut6_0_z_us r 1 2 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_8_z_us r 1 6 h14)
    (cut6_2_z_8s r 1 h7)
    (cut8_0_z_us r 6 2 h22)
    (cut8_1_z_us r 6 0 h19)
    (cut8_6_z_us r 6 1 h15)
    (cut8_2_z_us r 6 8 h18)
    (cut2_0_8_us r 2 h12)
    (cut2_1_8_us r 0 h5)
    (cut2_6_8_us r 1 h8)
    (cut2_8_z_6s r 8 h9)

theorem seed22856 (r : Model) : Yes (asgn r) (seeds 22856) :=
  moveClause r 22856 (sparseMask 0x69016d01ab0201029902c3041304d9070307190791086908e309e109e90a2b3097309d31353137318f3193324b32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_6_z_us r 3 1 h17)
    (cut0_8_z_6s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_8_z_6s r 0 h10)
    (cut1_3_z_8s r 0 h9)
    (cut6_0_z_us r 1 3 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_8_z_us r 1 6 h14)
    (cut6_3_z_8s r 1 h5)
    (cut8_0_z_us r 6 3 h22)
    (cut8_1_z_us r 6 0 h19)
    (cut8_6_z_us r 6 1 h15)
    (cut8_3_z_us r 6 8 h18)
    (cut3_0_8_us r 3 h12)
    (cut3_1_8_us r 0 h8)
    (cut3_6_8_us r 1 h6)
    (cut3_8_z_6s r 8 h7)

theorem seed22857 (r : Model) : Yes (asgn r) (seeds 22857) :=
  moveClause r 22857 (sparseMask 0x69016d01ab0201029902c3051b05db070307190791086908e309e109fd0a2b30c330c5313531373197319b32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h21)
    (cut0_6_z_us r 4 1 h17)
    (cut0_8_z_6s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_6_z_us r 0 1 h16)
    (cut1_8_z_6s r 0 h10)
    (cut1_4_z_8s r 0 h9)
    (cut6_0_z_us r 1 4 h23)
    (cut6_1_z_us r 1 0 h20)
    (cut6_8_z_us r 1 6 h14)
    (cut6_4_z_8s r 1 h5)
    (cut8_0_z_us r 6 4 h22)
    (cut8_1_z_us r 6 0 h19)
    (cut8_6_z_us r 6 1 h15)
    (cut8_4_z_us r 6 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_1_8_us r 0 h8)
    (cut4_6_8_us r 1 h6)
    (cut4_8_z_6s r 8 h7)

theorem seed22858 (r : Model) : Yes (asgn r) (seeds 22858) :=
  moveClause r 22858 (sparseMask 0x33016d01ab029902c3061506c107190791086908e309e10a2b306f307530e130f330fb3137319f31a33345336133633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h16)
    (cut0_6_5_us r 1 h14)
    (cut0_8_5_6s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut1_0_z_5s r 0 h15)
    (cut1_6_z_us r 0 1 h19)
    (cut1_8_z_6s r 0 h11)
    (cut1_5_z_8s r 0 h10)
    (cut6_0_z_us r 1 5 h24)
    (cut6_1_z_us r 1 0 h22)
    (cut6_8_z_us r 1 6 h17)
    (cut6_5_z_8s r 1 h5)
    (cut8_0_z_us r 6 5 h23)
    (cut8_1_z_us r 6 0 h21)
    (cut8_6_z_us r 6 1 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_1_8_us r 0 h9)
    (cut5_6_8_us r 1 h6)
    (cut5_8_z_6s r 8 h8)

theorem seed22862 (r : Model) : Yes (asgn r) (seeds 22862) :=
  moveClause r 22862 (sparseMask 0x4701ab029902c30719079107bb084b086908e308ef09e10a2b3087308d3129313131373171317931af31b333e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6599 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq910 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h16)
    (cut0_6_7_us r 1 h14)
    (cut0_8_7_6s r h7)
    (cut0_7_z_8s r 7 h11)
    (cut1_0_z_7s r 0 h15)
    (cut1_6_z_us r 0 1 h21)
    (cut1_8_z_6s r 0 h12)
    (cut1_7_z_8s r 0 h9)
    (cut6_0_z_7s r 1 h13)
    (cut6_1_z_us r 1 0 h23)
    (cut6_8_z_us r 1 6 h18)
    (cut6_7_z_8s r 1 h6)
    (cut8_0_z_us r 6 7 h24)
    (cut8_1_z_us r 6 0 h22)
    (cut8_6_z_us r 6 1 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_1_8_us r 0 h8)
    (cut7_6_8_us r 1 h5)
    (cut7_8_z_us r 8 6 h17)

theorem seed22867 (r : Model) : Yes (asgn r) (seeds 22867) :=
  moveClause r 22867 (sparseMask 0x69016d01c00201029902d4052105ec07030719079e0901096109e109fd0a2b30c730c9313f314131cf31d332c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 1 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_6_z_us r 4 1 h16)
    (cut0_9_z_6s r 4 h11)
    (cut0_4_z_9s r 4 h13)
    (cut1_0_z_us r 0 4 h20)
    (cut1_6_z_us r 0 1 h15)
    (cut1_9_z_6s r 0 h10)
    (cut1_4_z_9s r 0 h9)
    (cut6_0_z_us r 1 4 h19)
    (cut6_1_z_us r 1 0 h17)
    (cut6_9_z_us r 1 6 h14)
    (cut6_4_z_9s r 1 h5)
    (cut9_0_z_up r 6 4 h21)
    (cut9_1_z_up r 6 0 h22)
    (cut9_6_z_up r 6 1 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut4_0_9_us r 4 h12)
    (cut4_1_9_us r 0 h8)
    (cut4_6_9_us r 1 h6)
    (cut4_9_z_6s r 9 h7)

theorem seed22873 (r : Model) : Yes (asgn r) (seeds 22873) :=
  moveClause r 22873 (sparseMask 0x5101aa01c0029902c202d407190790079e087308f609010961096e09e10a2b309330993133313b314131b731ef33fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6604 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_6_8_us r 1 h11)
    (cut0_9_8_6s r h6)
    (cut0_8_z_9s r 8 h8)
    (cut1_0_z_8s r 0 h12)
    (cut1_6_z_us r 0 1 h15)
    (cut1_9_z_6s r 0 h9)
    (cut1_8_z_9s r 0 h7)
    (cut6_0_z_8s r 1 h10)
    (cut6_1_z_us r 1 0 h16)
    (cut6_9_z_us r 1 6 h14)
    (cut6_8_z_9s r 1 h5)
    (cut9_0_z_up r 6 8 h18)
    (cut9_1_z_up r 6 0 h20)
    (cut9_6_z_up r 6 1 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_6_9_up r 1 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed22879 (r : Model) : Yes (asgn r) (seeds 22879) :=
  moveClause r 22879 (sparseMask 0x470299071907c7097509c709cd09e10a2b3087308d31293131314b3185318d321b321f340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 0 1 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h16)
    (cut0_6_7_us r 1 h14)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h11)
    (cut1_0_z_7s r 0 h15)
    (cut1_6_z_us r 0 1 h19)
    (cut1_10_z_6s r 0 h12)
    (cut1_7_z_10s r 0 h9)
    (cut6_0_z_7s r 1 h13)
    (cut6_1_z_us r 1 0 h20)
    (cut6_10_z_us r 1 6 h18)
    (cut6_7_z_10s r 1 h6)
    (cut10_0_z_up r 6 7)
    (cut10_1_z_up r 6 0)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h10)
    (cut7_1_10_us r 0 h8)
    (cut7_6_10_us r 1 h5)
    (cut7_10_z_us r 10 6 h17)

end ElevenFiveSAT
