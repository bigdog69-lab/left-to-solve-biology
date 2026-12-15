import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23200 (r : Model) : Yes (asgn r) (seeds 23200) :=
  moveClause r 23200 (sparseMask 0x4703a7072f07c7097509c709cd0a5d0a973089308f31293131314d3185318d321d3221340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 0 2 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h16)
    (cut0_6_7_us r 2 h14)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h11)
    (cut2_0_z_7s r 0 h15)
    (cut2_6_z_us r 0 2 h19)
    (cut2_10_z_6s r 0 h12)
    (cut2_7_z_10s r 0 h9)
    (cut6_0_z_7s r 2 h13)
    (cut6_2_z_us r 2 0 h20)
    (cut6_10_z_us r 2 6 h18)
    (cut6_7_z_10s r 2 h6)
    (cut10_0_z_up r 6 7)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h10)
    (cut7_2_10_us r 0 h8)
    (cut7_6_10_us r 2 h5)
    (cut7_10_z_us r 10 6 h17)

theorem seed23201 (r : Model) : Yes (asgn r) (seeds 23201) :=
  moveClause r 23201 (sparseMask 0x5101a603a703ce072f078e0879097509c709d00a5d0a973095309b3133313b314d31bf3225340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_6_8_us r 2 h11)
    (cut0_10_8_6s r h6)
    (cut0_8_z_10s r 8 h8)
    (cut2_0_z_8s r 0 h12)
    (cut2_6_z_us r 0 2 h15)
    (cut2_10_z_6s r 0 h9)
    (cut2_8_z_10s r 0 h7)
    (cut6_0_z_8s r 2 h10)
    (cut6_2_z_us r 2 0 h16)
    (cut6_10_z_us r 2 6 h14)
    (cut6_8_z_10s r 2 h5)
    (cut10_0_z_up r 6 8)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)
    (cut10_8_z_up r 6 10)
    (cut8_0_10_up r 8 h17)
    (cut8_2_10_up r 0 h18)
    (cut8_6_10_up r 2 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed23202 (r : Model) : Yes (asgn r) (seeds 23202) :=
  moveClause r 23202 (sparseMask 0x5b03a7072f090f097509c70a5d0a9730a130a7313d3145314d31f33229340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTest r.q 0 2 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h11)
    (cut0_10_9_6s r h6)
    (cut0_9_z_10s r 9 h8)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h15)
    (cut2_10_z_6s r 0 h9)
    (cut2_9_z_10s r 0 h7)
    (cut6_0_z_9s r 2 h10)
    (cut6_2_z_us r 2 0 h16)
    (cut6_10_z_us r 2 6 h14)
    (cut6_9_z_10s r 2 h5)
    (cut10_0_z_up r 6 9)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)

theorem seed23209 (r : Model) : Yes (asgn r) (seeds 23209) :=
  moveClause r 23209 (sparseMask 0x6900a3018f0201022302af0315033103bd051505c707cb07df07f3081b0a4f0a5d0aa10b2530bf30c13159315b315d315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6619 r) rfl
  let h6 := neg h (eq6618 r) rfl
  let h7 := neg h (eq6617 r) rfl
  let h8 := neg h (eq6616 r) rfl
  let h9 := neg h (eq6540 r) rfl
  let h10 := neg h (eq6539 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1019 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq480 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 7 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_7_z_us r 1 2 h14)
    (cut0_4_z_7s r 1 h10)
    (cut0_1_z_us r 1 4 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_7_z_us r 0 2 h12)
    (cut2_4_z_7s r 0 h7)
    (cut2_1_z_us r 0 4 h20)
    (cut7_0_z_us r 2 1 h22)
    (cut7_2_z_us r 2 0 h16)
    (cut7_4_z_us r 2 7 h15)
    (cut7_1_z_us r 2 4 h19)
    (cut4_0_7_us r 1 h9)
    (cut4_2_7_us r 0 h5)
    (cut4_7_z_us r 7 2 h11)
    (cut4_1_7_us r 4 h6)
    (cut1_0_z_us r 4 1 h24)
    (cut1_2_z_us r 4 0 h17)
    (cut1_7_z_us r 4 2 h13)
    (cut1_4_z_7s r 4 h8)

theorem seed23210 (r : Model) : Yes (asgn r) (seeds 23210) :=
  moveClause r 23210 (sparseMask 0xa300dd018f0315035303bd0423045b04c5051505c707cb07f30807081b09e90a5d0aa10b4130bf30c1315b315f32553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6619 r) rfl
  let h8 := neg h (eq6617 r) rfl
  let h9 := neg h (eq6540 r) rfl
  let h10 := neg h (eq6539 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_7_z_us r 3 2 h14)
    (cut0_4_z_7s r 3 h10)
    (cut0_3_z_us r 3 4 h18)
    (cut2_0_z_us r 0 3 h24)
    (cut2_7_z_us r 0 2 h13)
    (cut2_4_z_7s r 0 h8)
    (cut2_3_z_us r 0 4 h17)
    (cut7_0_z_us r 2 3 h22)
    (cut7_2_z_us r 2 0 h19)
    (cut7_4_z_us r 2 7 h15)
    (cut7_3_z_us r 2 4 h16)
    (cut4_0_7_us r 3 h9)
    (cut4_2_7_us r 0 h7)
    (cut4_7_z_us r 7 2 h11)
    (cut4_3_7_us r 4 h5)
    (cut3_0_z_us r 4 3 h23)
    (cut3_2_z_us r 4 0 h20)
    (cut3_7_z_us r 4 2 h12)
    (cut3_4_z_7s r 4 h6)

theorem seed23211 (r : Model) : Yes (asgn r) (seeds 23211) :=
  moveClause r 23211 (sparseMask 0x330145018f038f03bd051505c70625065506af07f3081b082d0a5d0aa10b4d3071307730eb315b315f32c532c7332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6619 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 2 7 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_5_us r 0 h13)
    (cut0_7_5_us r 2 h11)
    (cut0_4_5_7s r h6)
    (cut0_5_z_us r 5 4 h19)
    (cut2_0_z_5s r 0 h12)
    (cut2_7_z_us r 0 2 h16)
    (cut2_4_z_7s r 0 h10)
    (cut2_5_z_us r 0 4 h18)
    (cut7_0_z_us r 2 5 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_4_z_us r 2 7 h20)
    (cut7_5_z_us r 2 4 h17)
    (cut4_0_7_5s r h5)
    (cut4_2_7_us r 0 h9)
    (cut4_7_z_us r 7 2 h15)
    (cut4_5_7_us r 4 h8)
    (cut5_0_z_us r 4 5 h24)
    (cut5_2_z_us r 4 0 h22)
    (cut5_7_z_us r 4 2 h14)
    (cut5_4_z_7s r 4 h7)

theorem seed23212 (r : Model) : Yes (asgn r) (seeds 23212) :=
  moveClause r 23212 (sparseMask 0x3d016d018f03a703bd051505c70703072f078107f3081b083d0a5d0aa10b59307d3083312b315b315f32c932cb33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6619 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h13)
    (cut0_7_6_us r 2 h11)
    (cut0_4_6_7s r h6)
    (cut0_6_z_us r 6 4 h19)
    (cut2_0_z_6s r 0 h12)
    (cut2_7_z_us r 0 2 h16)
    (cut2_4_z_7s r 0 h10)
    (cut2_6_z_us r 0 4 h18)
    (cut7_0_z_us r 2 6 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_4_z_us r 2 7 h20)
    (cut7_6_z_us r 2 4 h17)
    (cut4_0_7_6s r h5)
    (cut4_2_7_us r 0 h9)
    (cut4_7_z_us r 7 2 h15)
    (cut4_6_7_us r 4 h8)
    (cut6_0_z_us r 4 6 h24)
    (cut6_2_z_us r 4 0 h22)
    (cut6_7_z_us r 4 2 h14)
    (cut6_4_z_7s r 4 h7)

theorem seed23213 (r : Model) : Yes (asgn r) (seeds 23213) :=
  moveClause r 23213 (sparseMask 0x5101ab03bd03d1051505c705db07f3081b084b087d08a108ef0a5d0aa10b6b3095309b315b315f3171317932cd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h13)
    (cut0_7_8_us r 2 h9)
    (cut0_4_8_7s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut2_0_z_8s r 0 h12)
    (cut2_7_z_us r 0 2 h19)
    (cut2_4_z_7s r 0 h11)
    (cut2_8_z_us r 0 4 h15)
    (cut7_0_z_8s r 2 h8)
    (cut7_2_z_us r 2 0 h23)
    (cut7_4_z_us r 2 7 h21)
    (cut7_8_z_us r 2 4 h14)
    (cut4_0_7_8s r h5)
    (cut4_2_7_us r 0 h10)
    (cut4_7_z_us r 7 2 h18)
    (cut4_8_7_us r 4 h7)
    (cut8_0_z_us r 4 8 h24)
    (cut8_2_z_us r 4 0 h22)
    (cut8_7_z_us r 4 2 h17)
    (cut8_4_z_us r 4 7 h20)

theorem seed23214 (r : Model) : Yes (asgn r) (seeds 23214) :=
  moveClause r 23214 (sparseMask 0x5b01c003bd03e2051505c705ec07f3081b08560913092f09690a5d0aa10b7130a130a7315b315f317b318332cf342f3431) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6980 r) rfl
  let h6 := neg h (eq6979 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h13)
    (cut0_7_9_us r 2 h9)
    (cut0_4_9_7s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut2_0_z_9s r 0 h12)
    (cut2_7_z_us r 0 2 h18)
    (cut2_4_z_7s r 0 h11)
    (cut2_9_z_us r 0 4 h15)
    (cut7_0_z_9s r 2 h8)
    (cut7_2_z_us r 2 0 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_9_z_us r 2 4 h14)
    (cut4_0_7_9s r h5)
    (cut4_2_7_us r 0 h10)
    (cut4_7_z_us r 7 2 h17)
    (cut4_9_7_us r 4 h7)
    (cut9_0_z_up r 4 9 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_7_z_up r 4 2 h24)
    (cut9_4_z_up r 4 7 h23)

theorem seed23215 (r : Model) : Yes (asgn r) (seeds 23215) :=
  moveClause r 23215 (sparseMask 0x6503bd051505c707f3081b0985099d09cd0a5d0aa10b7530ad30b3315b315f3185318d32d134333435) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6982 r) rfl
  let h6 := neg h (eq6981 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 0 2 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h13)
    (cut0_7_10_us r 2 h9)
    (cut0_4_10_7s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut2_0_z_10s r 0 h12)
    (cut2_7_z_us r 0 2 h18)
    (cut2_4_z_7s r 0 h11)
    (cut2_10_z_us r 0 4 h15)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_10_z_us r 2 4 h14)
    (cut4_0_7_10s r h5)
    (cut4_2_7_us r 0 h10)
    (cut4_7_z_us r 7 2 h17)
    (cut4_10_7_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)

theorem seed23216 (r : Model) : Yes (asgn r) (seeds 23216) :=
  moveClause r 23216 (sparseMask 0xa3018f01df02af031503bd060f06af07cb07f3082d0a4f0a5d0aa1306f307530e930ed30f13161316331653167322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6620 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h21)
    (cut0_7_z_us r 1 2 h18)
    (cut0_5_z_7s r 1 h13)
    (cut0_1_z_5s r 1 h15)
    (cut2_0_z_us r 0 1 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_5_z_7s r 0 h9)
    (cut2_1_z_5s r 0 h5)
    (cut7_0_z_us r 2 1 h23)
    (cut7_2_z_us r 2 0 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_1_z_us r 2 5 h22)
    (cut5_0_7_us r 1 h11)
    (cut5_2_7_us r 0 h7)
    (cut5_7_z_us r 7 2 h16)
    (cut5_1_7_us r 5 h8)
    (cut1_0_5_us r 1 h14)
    (cut1_2_5_us r 0 h6)
    (cut1_7_5_us r 2 h12)
    (cut1_5_z_7s r 5 h10)

theorem seed23217 (r : Model) : Yes (asgn r) (seeds 23217) :=
  moveClause r 23217 (sparseMask 0xa3018f031503bd040104c5060f06af07cb07f3082d09e90a5d0aa13073307930d130d530e930f13163316732353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_7_z_us r 3 2 h18)
    (cut0_5_z_7s r 3 h11)
    (cut0_3_z_5s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_5_z_7s r 0 h9)
    (cut2_3_z_5s r 0 h13)
    (cut7_0_z_us r 2 3 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_5_z_us r 2 7 h19)
    (cut7_3_z_us r 2 5 h20)
    (cut5_0_7_us r 3 h10)
    (cut5_2_7_us r 0 h8)
    (cut5_7_z_us r 7 2 h16)
    (cut5_3_7_us r 5 h5)
    (cut3_0_5_us r 3 h14)
    (cut3_2_5_us r 0 h12)
    (cut3_7_5_us r 2 h7)
    (cut3_5_z_7s r 5 h6)

theorem seed23218 (r : Model) : Yes (asgn r) (seeds 23218) :=
  moveClause r 23218 (sparseMask 0xa3018f031503bd050905c7060f06af07cb07f3082d09fd0a5d0aa130b730b930d930dd30e930f13163316732b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h22)
    (cut0_7_z_us r 4 2 h18)
    (cut0_5_z_7s r 4 h11)
    (cut0_4_z_5s r 4 h15)
    (cut2_0_z_us r 0 4 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_5_z_7s r 0 h9)
    (cut2_4_z_5s r 0 h13)
    (cut7_0_z_us r 2 4 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_5_z_us r 2 7 h19)
    (cut7_4_z_us r 2 5 h20)
    (cut5_0_7_us r 4 h10)
    (cut5_2_7_us r 0 h8)
    (cut5_7_z_us r 7 2 h16)
    (cut5_4_7_us r 5 h5)
    (cut4_0_5_us r 4 h14)
    (cut4_2_5_us r 0 h12)
    (cut4_7_5_us r 2 h7)
    (cut4_5_z_7s r 5 h6)

theorem seed23219 (r : Model) : Yes (asgn r) (seeds 23219) :=
  moveClause r 23219 (sparseMask 0x3d016d018f03a703bd060f06af06e7078107f3082d083d0a5d0aa1307d308330e130e5312b316331673351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6621 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_7_6_us r 2 h11)
    (cut0_5_6_7s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut2_0_z_6s r 0 h14)
    (cut2_7_z_us r 0 2 h18)
    (cut2_5_z_7s r 0 h10)
    (cut2_6_z_5s r 0 h12)
    (cut7_0_z_us r 2 6 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_5_z_us r 2 7 h20)
    (cut7_6_z_us r 2 5 h19)
    (cut5_0_7_6s r h5)
    (cut5_2_7_us r 0 h9)
    (cut5_7_z_us r 7 2 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_2_z_us r 5 0 h22)
    (cut6_7_z_us r 5 2 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed23220 (r : Model) : Yes (asgn r) (seeds 23220) :=
  moveClause r 23220 (sparseMask 0x5101ab03bd03d1060f06af06c107f3082d084b086508ef0a5d0aa13095309b30f530f93163316731713179335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h15)
    (cut0_7_8_us r 2 h9)
    (cut0_5_8_7s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut2_0_z_8s r 0 h14)
    (cut2_7_z_us r 0 2 h19)
    (cut2_5_z_7s r 0 h11)
    (cut2_8_z_5s r 0 h12)
    (cut7_0_z_8s r 2 h8)
    (cut7_2_z_us r 2 0 h23)
    (cut7_5_z_us r 2 7 h21)
    (cut7_8_z_us r 2 5 h16)
    (cut5_0_7_8s r h5)
    (cut5_2_7_us r 0 h10)
    (cut5_7_z_us r 7 2 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_2_z_us r 5 0 h22)
    (cut8_7_z_us r 5 2 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed23221 (r : Model) : Yes (asgn r) (seeds 23221) :=
  moveClause r 23221 (sparseMask 0x6503bd060f06af07f3082d097109cd0a5d0aa130ad30b33109310d316331673185318d335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 0 2 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h15)
    (cut0_7_10_us r 2 h9)
    (cut0_5_10_7s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut2_0_z_10s r 0 h14)
    (cut2_7_z_us r 0 2 h18)
    (cut2_5_z_7s r 0 h11)
    (cut2_10_z_5s r 0 h12)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_10_z_us r 2 5 h16)
    (cut5_0_7_10s r h5)
    (cut5_2_7_us r 0 h10)
    (cut5_7_z_us r 7 2 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)

theorem seed23222 (r : Model) : Yes (asgn r) (seeds 23222) :=
  moveClause r 23222 (sparseMask 0xa3018f01e502af031503bd06ed078107cb07f3083d0a4f0a5d0aa1307b30813129312d31313169316b316d316f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h21)
    (cut0_7_z_us r 1 2 h18)
    (cut0_6_z_7s r 1 h13)
    (cut0_1_z_6s r 1 h15)
    (cut2_0_z_us r 0 1 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_6_z_7s r 0 h9)
    (cut2_1_z_6s r 0 h5)
    (cut7_0_z_us r 2 1 h23)
    (cut7_2_z_us r 2 0 h20)
    (cut7_6_z_us r 2 7 h19)
    (cut7_1_z_us r 2 6 h22)
    (cut6_0_7_us r 1 h11)
    (cut6_2_7_us r 0 h7)
    (cut6_7_z_us r 7 2 h16)
    (cut6_1_7_us r 6 h8)
    (cut1_0_6_us r 1 h14)
    (cut1_2_6_us r 0 h6)
    (cut1_7_6_us r 2 h12)
    (cut1_6_z_7s r 6 h10)

theorem seed23223 (r : Model) : Yes (asgn r) (seeds 23223) :=
  moveClause r 23223 (sparseMask 0xa3018f031503bd040704c506ed078107cb07f3083d09e90a5d0aa1307f30853113311731293131316b316f3249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_7_z_us r 3 2 h18)
    (cut0_6_z_7s r 3 h11)
    (cut0_3_z_6s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_6_z_7s r 0 h9)
    (cut2_3_z_6s r 0 h13)
    (cut7_0_z_us r 2 3 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_6_z_us r 2 7 h19)
    (cut7_3_z_us r 2 6 h20)
    (cut6_0_7_us r 3 h10)
    (cut6_2_7_us r 0 h8)
    (cut6_7_z_us r 7 2 h16)
    (cut6_3_7_us r 6 h5)
    (cut3_0_6_us r 3 h14)
    (cut3_2_6_us r 0 h12)
    (cut3_7_6_us r 2 h7)
    (cut3_6_z_7s r 6 h6)

theorem seed23224 (r : Model) : Yes (asgn r) (seeds 23224) :=
  moveClause r 23224 (sparseMask 0xa3018f031503bd050f05c706ed078107cb07f3083d09fd0a5d0aa130bb30bd311b311f31293131316b316f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h22)
    (cut0_7_z_us r 4 2 h18)
    (cut0_6_z_7s r 4 h11)
    (cut0_4_z_6s r 4 h15)
    (cut2_0_z_us r 0 4 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut2_6_z_7s r 0 h9)
    (cut2_4_z_6s r 0 h13)
    (cut7_0_z_us r 2 4 h23)
    (cut7_2_z_us r 2 0 h21)
    (cut7_6_z_us r 2 7 h19)
    (cut7_4_z_us r 2 6 h20)
    (cut6_0_7_us r 4 h10)
    (cut6_2_7_us r 0 h8)
    (cut6_7_z_us r 7 2 h16)
    (cut6_4_7_us r 6 h5)
    (cut4_0_6_us r 4 h14)
    (cut4_2_6_us r 0 h12)
    (cut4_7_6_us r 2 h7)
    (cut4_6_z_7s r 6 h6)

theorem seed23225 (r : Model) : Yes (asgn r) (seeds 23225) :=
  moveClause r 23225 (sparseMask 0x33018f03bd060906af06ed078107f3083d0a5d0aa13071307730df30e730eb312331273131316b316f333f334133513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6859 r) rfl
  let h9 := neg h (eq6627 r) rfl
  let h10 := neg h (eq6625 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_7_5_us r 2 h14)
    (cut0_6_5_7s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_7_z_us r 0 2 h20)
    (cut2_6_z_7s r 0 h10)
    (cut2_5_z_6s r 0 h13)
    (cut7_0_z_us r 2 5 h24)
    (cut7_2_z_us r 2 0 h23)
    (cut7_6_z_us r 2 7 h21)
    (cut7_5_z_us r 2 6 h22)
    (cut6_0_7_us r 5 h11)
    (cut6_2_7_us r 0 h9)
    (cut6_7_z_us r 7 2 h19)
    (cut6_5_7_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_2_6_us r 0 h12)
    (cut5_7_6_us r 2 h7)
    (cut5_6_z_7s r 6 h6)

theorem seed23226 (r : Model) : Yes (asgn r) (seeds 23226) :=
  moveClause r 23226 (sparseMask 0x5101ab03bd03d106ed0781079107f3083d084b086908ef0a5d0aa13095309b31353139316b316f3171317933df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h15)
    (cut0_7_8_us r 2 h9)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut2_0_z_8s r 0 h14)
    (cut2_7_z_us r 0 2 h19)
    (cut2_6_z_7s r 0 h11)
    (cut2_8_z_6s r 0 h12)
    (cut7_0_z_8s r 2 h8)
    (cut7_2_z_us r 2 0 h23)
    (cut7_6_z_us r 2 7 h21)
    (cut7_8_z_us r 2 6 h16)
    (cut6_0_7_8s r h5)
    (cut6_2_7_us r 0 h10)
    (cut6_7_z_us r 7 2 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_0_z_us r 6 8 h24)
    (cut8_2_z_us r 6 0 h22)
    (cut8_7_z_us r 6 2 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed23227 (r : Model) : Yes (asgn r) (seeds 23227) :=
  moveClause r 23227 (sparseMask 0xa3018f01ab01f102c3031503bd03d107cb07f3084b086d08ef0a4f0a5d0aa13093309931733175317731af31b332673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 7 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h20)
    (cut0_7_z_us r 1 2 h17)
    (cut0_8_z_7s r 1 h11)
    (cut0_1_z_8s r 1 h13)
    (cut2_0_z_us r 0 1 h24)
    (cut2_7_z_us r 0 2 h16)
    (cut2_8_z_7s r 0 h9)
    (cut2_1_z_8s r 0 h5)
    (cut7_0_z_us r 2 1 h23)
    (cut7_2_z_us r 2 0 h19)
    (cut7_8_z_us r 2 7 h14)
    (cut7_1_z_8s r 2 h7)
    (cut8_0_z_us r 7 1 h22)
    (cut8_2_z_us r 7 0 h18)
    (cut8_7_z_us r 7 2 h15)
    (cut8_1_z_us r 7 8 h21)
    (cut1_0_8_us r 1 h12)
    (cut1_2_8_us r 0 h6)
    (cut1_7_8_us r 2 h8)
    (cut1_8_z_7s r 8 h10)

theorem seed23228 (r : Model) : Yes (asgn r) (seeds 23228) :=
  moveClause r 23228 (sparseMask 0x33018f01ab03bd03d1061506c107f3084b086d08ef0a5d0aa13071307730eb30f330fb317731a131a5335733673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h16)
    (cut0_7_5_us r 2 h14)
    (cut0_8_5_7s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut2_0_z_5s r 0 h15)
    (cut2_7_z_us r 0 2 h19)
    (cut2_8_z_7s r 0 h11)
    (cut2_5_z_8s r 0 h10)
    (cut7_0_z_us r 2 5 h24)
    (cut7_2_z_us r 2 0 h22)
    (cut7_8_z_us r 2 7 h17)
    (cut7_5_z_8s r 2 h5)
    (cut8_0_z_us r 7 5 h23)
    (cut8_2_z_us r 7 0 h21)
    (cut8_7_z_us r 7 2 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_2_8_us r 0 h9)
    (cut5_7_8_us r 2 h6)
    (cut5_8_z_7s r 8 h8)

theorem seed23229 (r : Model) : Yes (asgn r) (seeds 23229) :=
  moveClause r 23229 (sparseMask 0x3d018f01ab03bd03d106f3079107f3084b086d08ef0a5d0aa1307d3083312b3133313b317731a931ad33df33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_7_6_us r 2 h14)
    (cut0_8_6_7s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut2_0_z_6s r 0 h15)
    (cut2_7_z_us r 0 2 h19)
    (cut2_8_z_7s r 0 h11)
    (cut2_6_z_8s r 0 h10)
    (cut7_0_z_us r 2 6 h24)
    (cut7_2_z_us r 2 0 h22)
    (cut7_8_z_us r 2 7 h17)
    (cut7_6_z_8s r 2 h5)
    (cut8_0_z_us r 7 6 h23)
    (cut8_2_z_us r 7 0 h21)
    (cut8_7_z_us r 7 2 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_0_8_us r 6 h12)
    (cut6_2_8_us r 0 h9)
    (cut6_7_8_us r 2 h6)
    (cut6_8_z_7s r 8 h8)

theorem seed23230 (r : Model) : Yes (asgn r) (seeds 23230) :=
  moveClause r 23230 (sparseMask 0x6501a603bd03d107f3084b086d08ef097d09cc09d00a5d0aa130ad30b331773185318d31c131c53451) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6670 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_7_10_us r 2 h9)
    (cut0_8_10_7s r h5)
    (cut0_10_z_8s r 10 h7)
    (cut2_0_z_10s r 0 h11)
    (cut2_7_z_us r 0 2 h15)
    (cut2_8_z_7s r 0 h10)
    (cut2_10_z_8s r 0 h6)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h17)
    (cut7_8_z_us r 2 7 h13)
    (cut7_10_z_8p r 2 h19)
    (cut8_0_z_10p r 7 h18)
    (cut8_2_z_us r 7 0 h16)
    (cut8_7_z_us r 7 2 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_7_z_up r 8 2)
    (cut10_8_z_up r 8 7)

theorem seed23231 (r : Model) : Yes (asgn r) (seeds 23231) :=
  moveClause r 23231 (sparseMask 0xa3018f01c001f702d4031503bd03e207cb07f30856090509690a4f0a5d0aa1309f30a5317d317f318131e731eb327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 7 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_7_z_us r 1 2 h16)
    (cut0_9_z_7s r 1 h11)
    (cut0_1_z_9s r 1 h13)
    (cut2_0_z_us r 0 1 h20)
    (cut2_7_z_us r 0 2 h15)
    (cut2_9_z_7s r 0 h9)
    (cut2_1_z_9s r 0 h5)
    (cut7_0_z_us r 2 1 h19)
    (cut7_2_z_us r 2 0 h17)
    (cut7_9_z_us r 2 7 h14)
    (cut7_1_z_9s r 2 h7)
    (cut9_0_z_up r 7 1 h21)
    (cut9_2_z_up r 7 0 h23)
    (cut9_7_z_up r 7 2 h24)
    (cut9_1_z_up r 7 9 h22)
    (cut1_0_9_us r 1 h12)
    (cut1_2_9_us r 0 h6)
    (cut1_7_9_us r 2 h8)
    (cut1_9_z_7s r 9 h10)

theorem seed23232 (r : Model) : Yes (asgn r) (seeds 23232) :=
  moveClause r 23232 (sparseMask 0x33018f01c003bd03e2061b06d007f30856090509690a5d0aa13071307730eb30fd3105318131d931dd335b337b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h16)
    (cut0_7_5_us r 2 h14)
    (cut0_9_5_7s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut2_0_z_5s r 0 h15)
    (cut2_7_z_us r 0 2 h18)
    (cut2_9_z_7s r 0 h11)
    (cut2_5_z_9s r 0 h10)
    (cut7_0_z_us r 2 5 h20)
    (cut7_2_z_us r 2 0 h19)
    (cut7_9_z_us r 2 7 h17)
    (cut7_5_z_9s r 2 h5)
    (cut9_0_z_up r 7 5 h21)
    (cut9_2_z_up r 7 0 h22)
    (cut9_7_z_up r 7 2 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut5_0_9_us r 5 h12)
    (cut5_2_9_us r 0 h9)
    (cut5_7_9_us r 2 h6)
    (cut5_9_z_7s r 9 h8)

theorem seed23233 (r : Model) : Yes (asgn r) (seeds 23233) :=
  moveClause r 23233 (sparseMask 0x6503bd03e207f3085609050969098109ca0a5d0aa130ad30b331813185318d31f531f93455) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6696 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 2 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_7_10_us r 2 h9)
    (cut0_9_10_7s r h5)
    (cut0_10_z_9s r 10 h7)
    (cut2_0_z_10s r 0 h11)
    (cut2_7_z_us r 0 2 h14)
    (cut2_9_z_7s r 0 h10)
    (cut2_10_z_9s r 0 h6)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h15)
    (cut7_9_z_us r 2 7 h13)
    (cut7_10_z_9p r 2 h18)
    (cut9_0_z_10p r 7)
    (cut9_2_z_up r 7 0 h16)
    (cut9_7_z_up r 7 2 h17)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_7_z_up r 9 2)
    (cut10_9_z_up r 9 7)

theorem seed23234 (r : Model) : Yes (asgn r) (seeds 23234) :=
  moveClause r 23234 (sparseMask 0x3d018f03bd06ff07f3097909cd0a5d0aa1307d3083312b3147314f318b3215321933e7340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h16)
    (cut0_7_6_us r 2 h14)
    (cut0_10_6_7s r h7)
    (cut0_6_z_10s r 6 h13)
    (cut2_0_z_6s r 0 h15)
    (cut2_7_z_us r 0 2 h18)
    (cut2_10_z_7s r 0 h11)
    (cut2_6_z_10s r 0 h10)
    (cut7_0_z_us r 2 6 h20)
    (cut7_2_z_us r 2 0 h19)
    (cut7_10_z_us r 2 7 h17)
    (cut7_6_z_10s r 2 h5)
    (cut10_0_z_up r 7 6)
    (cut10_2_z_up r 7 0)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h12)
    (cut6_2_10_us r 0 h9)
    (cut6_7_10_us r 2 h6)
    (cut6_10_z_7s r 10 h8)

theorem seed23235 (r : Model) : Yes (asgn r) (seeds 23235) :=
  moveClause r 23235 (sparseMask 0x5b03bd07f3090f0966097909cd0a5d0aa130a130a7317b3183318b31f332293459) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 2 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_7_9_us r 2 h10)
    (cut0_10_9_7s r h5)
    (cut0_9_z_10s r 9 h7)
    (cut2_0_z_9s r 0 h11)
    (cut2_7_z_us r 0 2 h14)
    (cut2_10_z_7s r 0 h8)
    (cut2_9_z_10s r 0 h6)
    (cut7_0_z_9s r 2 h9)
    (cut7_2_z_us r 2 0 h15)
    (cut7_10_z_us r 2 7 h13)
    (cut7_9_z_10p r 2 h16)
    (cut10_0_z_up r 7 9)
    (cut10_2_z_up r 7 0)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)

theorem seed23240 (r : Model) : Yes (asgn r) (seeds 23240) :=
  moveClause r 23240 (sparseMask 0x6900a301ab0201022302c30315033103d1051b05db087d088f08a108c50a4f0a5d0aa90b2530c330c531973199319b319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6650 r) rfl
  let h6 := neg h (eq6649 r) rfl
  let h7 := neg h (eq6648 r) rfl
  let h8 := neg h (eq6647 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 2 8 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h18)
    (cut0_8_z_us r 1 2 h14)
    (cut0_4_z_8s r 1 h10)
    (cut0_1_z_us r 1 4 h21)
    (cut2_0_z_us r 0 1 h23)
    (cut2_8_z_us r 0 2 h12)
    (cut2_4_z_8s r 0 h7)
    (cut2_1_z_us r 0 4 h20)
    (cut8_0_z_us r 2 1 h22)
    (cut8_2_z_us r 2 0 h16)
    (cut8_4_z_us r 2 8 h15)
    (cut8_1_z_us r 2 4 h19)
    (cut4_0_8_us r 1 h9)
    (cut4_2_8_us r 0 h5)
    (cut4_8_z_us r 8 2 h11)
    (cut4_1_8_us r 4 h6)
    (cut1_0_z_us r 4 1 h24)
    (cut1_2_z_us r 4 0 h17)
    (cut1_8_z_us r 4 2 h13)
    (cut1_4_z_8s r 4 h8)

theorem seed23241 (r : Model) : Yes (asgn r) (seeds 23241) :=
  moveClause r 23241 (sparseMask 0xa300dd01ab0315035303d10423045b04d9051b05db087d08a108b308c509e90a5d0aa90b4130c330c53199319d326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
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
  fiveTest r.q 0 2 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h21)
    (cut0_8_z_us r 3 2 h14)
    (cut0_4_z_8s r 3 h10)
    (cut0_3_z_us r 3 4 h18)
    (cut2_0_z_us r 0 3 h24)
    (cut2_8_z_us r 0 2 h13)
    (cut2_4_z_8s r 0 h8)
    (cut2_3_z_us r 0 4 h17)
    (cut8_0_z_us r 2 3 h22)
    (cut8_2_z_us r 2 0 h19)
    (cut8_4_z_us r 2 8 h15)
    (cut8_3_z_us r 2 4 h16)
    (cut4_0_8_us r 3 h9)
    (cut4_2_8_us r 0 h7)
    (cut4_8_z_us r 8 2 h11)
    (cut4_3_8_us r 4 h5)
    (cut3_0_z_us r 4 3 h23)
    (cut3_2_z_us r 4 0 h20)
    (cut3_8_z_us r 4 2 h12)
    (cut3_4_z_8s r 4 h6)

theorem seed23242 (r : Model) : Yes (asgn r) (seeds 23242) :=
  moveClause r 23242 (sparseMask 0x3d016d01ab03a703d1051b05db0703072f079108a108c508e30a5d0aa90b59307d308331353199319d32d732d933c133c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6925 r) rfl
  let h6 := neg h (eq6924 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h13)
    (cut0_8_6_us r 2 h11)
    (cut0_4_6_8s r h6)
    (cut0_6_z_us r 6 4 h19)
    (cut2_0_z_6s r 0 h12)
    (cut2_8_z_us r 0 2 h16)
    (cut2_4_z_8s r 0 h10)
    (cut2_6_z_us r 0 4 h18)
    (cut8_0_z_us r 2 6 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_4_z_us r 2 8 h20)
    (cut8_6_z_us r 2 4 h17)
    (cut4_0_8_6s r h5)
    (cut4_2_8_us r 0 h9)
    (cut4_8_z_us r 8 2 h15)
    (cut4_6_8_us r 4 h8)
    (cut6_0_z_us r 4 6 h24)
    (cut6_2_z_us r 4 0 h22)
    (cut6_8_z_us r 4 2 h14)
    (cut6_4_z_8s r 4 h7)

theorem seed23243 (r : Model) : Yes (asgn r) (seeds 23243) :=
  moveClause r 23243 (sparseMask 0x5b01aa01c003d103e2051b05db05ec08a108c508f60913092f096e0a5d0aa90b7130a130a73199319d31b732df346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_8_9_us r 2 h8)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h14)
    (cut2_0_z_9s r 0 h11)
    (cut2_8_z_us r 0 2 h16)
    (cut2_4_z_8s r 0 h10)
    (cut2_9_z_us r 0 4 h13)
    (cut8_0_z_9p r 2 h19)
    (cut8_2_z_us r 2 0 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_9_z_up r 2 4 h24)
    (cut4_0_8_9s r h5)
    (cut4_2_8_us r 0 h9)
    (cut4_8_z_us r 8 2 h15)
    (cut4_9_8_us r 4 h7)
    (cut9_0_z_up r 4 9 h20)
    (cut9_2_z_up r 4 0 h21)
    (cut9_8_z_up r 4 2 h23)
    (cut9_4_z_up r 4 8 h22)

theorem seed23244 (r : Model) : Yes (asgn r) (seeds 23244) :=
  moveClause r 23244 (sparseMask 0x6501a603d1051b05db08a108c50985099d09d00a5d0aa90b7530ad30b33199319d31bf32e1346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_8_10_us r 2 h8)
    (cut0_4_10_8s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut2_0_z_10s r 0 h11)
    (cut2_8_z_us r 0 2 h16)
    (cut2_4_z_8s r 0 h10)
    (cut2_10_z_us r 0 4 h13)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut4_0_8_10s r h5)
    (cut4_2_8_us r 0 h9)
    (cut4_8_z_us r 8 2 h15)
    (cut4_10_8_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)

theorem seed23245 (r : Model) : Yes (asgn r) (seeds 23245) :=
  moveClause r 23245 (sparseMask 0xa301ab031503d1040104d9061506c1087d08a108d509e90a5d0aa93073307930d130d530f330fb31a131a53237326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_8_z_us r 3 2 h18)
    (cut0_5_z_8s r 3 h11)
    (cut0_3_z_5s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_5_z_8s r 0 h9)
    (cut2_3_z_5s r 0 h13)
    (cut8_0_z_us r 2 3 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_5_z_us r 2 8 h19)
    (cut8_3_z_us r 2 5 h20)
    (cut5_0_8_us r 3 h10)
    (cut5_2_8_us r 0 h8)
    (cut5_8_z_us r 8 2 h16)
    (cut5_3_8_us r 5 h5)
    (cut3_0_5_us r 3 h14)
    (cut3_2_5_us r 0 h12)
    (cut3_8_5_us r 2 h7)
    (cut3_5_z_8s r 5 h6)

theorem seed23246 (r : Model) : Yes (asgn r) (seeds 23246) :=
  moveClause r 23246 (sparseMask 0xa301ab031503d1050905db061506c1087d08a108d509fd0a5d0aa930b730b930d930dd30f330fb31a131a532b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h22)
    (cut0_8_z_us r 4 2 h18)
    (cut0_5_z_8s r 4 h11)
    (cut0_4_z_5s r 4 h15)
    (cut2_0_z_us r 0 4 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_5_z_8s r 0 h9)
    (cut2_4_z_5s r 0 h13)
    (cut8_0_z_us r 2 4 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_5_z_us r 2 8 h19)
    (cut8_4_z_us r 2 5 h20)
    (cut5_0_8_us r 4 h10)
    (cut5_2_8_us r 0 h8)
    (cut5_8_z_us r 8 2 h16)
    (cut5_4_8_us r 5 h5)
    (cut4_0_5_us r 4 h14)
    (cut4_2_5_us r 0 h12)
    (cut4_8_5_us r 2 h7)
    (cut4_5_z_8s r 5 h6)

theorem seed23247 (r : Model) : Yes (asgn r) (seeds 23247) :=
  moveClause r 23247 (sparseMask 0x47018f01ab03bd03d1061506c107b1084b08a108d508ef0a5d0aa93089308f30eb30ef317331a131a53369336b34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_8_7_us r 2 h11)
    (cut0_5_7_8s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut2_0_z_7s r 0 h14)
    (cut2_8_z_us r 0 2 h18)
    (cut2_5_z_8s r 0 h10)
    (cut2_7_z_5s r 0 h12)
    (cut8_0_z_us r 2 7 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_5_z_us r 2 8 h20)
    (cut8_7_z_us r 2 5 h19)
    (cut5_0_8_7s r h5)
    (cut5_2_8_us r 0 h9)
    (cut5_8_z_us r 8 2 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_0_z_us r 5 7 h24)
    (cut7_2_z_us r 5 0 h22)
    (cut7_8_z_us r 5 2 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed23248 (r : Model) : Yes (asgn r) (seeds 23248) :=
  moveClause r 23248 (sparseMask 0x5b01aa01c003d103e2061506c106d008a108d508f608fd096e0a5d0aa930a130a730ff310331a131a531b7336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_8_9_us r 2 h8)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut2_0_z_9s r 0 h13)
    (cut2_8_z_us r 0 2 h16)
    (cut2_5_z_8s r 0 h10)
    (cut2_9_z_5s r 0 h11)
    (cut8_0_z_9p r 2 h19)
    (cut8_2_z_us r 2 0 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut5_0_8_9s r h5)
    (cut5_2_8_us r 0 h9)
    (cut5_8_z_us r 8 2 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_0_z_up r 5 9 h20)
    (cut9_2_z_up r 5 0 h21)
    (cut9_8_z_up r 5 2 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed23249 (r : Model) : Yes (asgn r) (seeds 23249) :=
  moveClause r 23249 (sparseMask 0x6501a603d1061506c108a108d5097109d00a5d0aa930ad30b33109310d31a131a531bf337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h14)
    (cut0_8_10_us r 2 h8)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut2_0_z_10s r 0 h13)
    (cut2_8_z_us r 0 2 h16)
    (cut2_5_z_8s r 0 h10)
    (cut2_10_z_5s r 0 h11)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut5_0_8_10s r h5)
    (cut5_2_8_us r 0 h9)
    (cut5_8_z_us r 8 2 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)

theorem seed23250 (r : Model) : Yes (asgn r) (seeds 23250) :=
  moveClause r 23250 (sparseMask 0xa301ab031503d1040704d906f30791087d08a108e309e90a5d0aa9307f3085311331173133313b31a931ad324b32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_8_z_us r 3 2 h18)
    (cut0_6_z_8s r 3 h11)
    (cut0_3_z_6s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_6_z_8s r 0 h9)
    (cut2_3_z_6s r 0 h13)
    (cut8_0_z_us r 2 3 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_6_z_us r 2 8 h19)
    (cut8_3_z_us r 2 6 h20)
    (cut6_0_8_us r 3 h10)
    (cut6_2_8_us r 0 h8)
    (cut6_8_z_us r 8 2 h16)
    (cut6_3_8_us r 6 h5)
    (cut3_0_6_us r 3 h14)
    (cut3_2_6_us r 0 h12)
    (cut3_8_6_us r 2 h7)
    (cut3_6_z_8s r 6 h6)

theorem seed23251 (r : Model) : Yes (asgn r) (seeds 23251) :=
  moveClause r 23251 (sparseMask 0xa301ab031503d1050f05db06f30791087d08a108e309fd0a5d0aa930bb30bd311b311f3133313b31a931ad32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h22)
    (cut0_8_z_us r 4 2 h18)
    (cut0_6_z_8s r 4 h11)
    (cut0_4_z_6s r 4 h15)
    (cut2_0_z_us r 0 4 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_6_z_8s r 0 h9)
    (cut2_4_z_6s r 0 h13)
    (cut8_0_z_us r 2 4 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_6_z_us r 2 8 h19)
    (cut8_4_z_us r 2 6 h20)
    (cut6_0_8_us r 4 h10)
    (cut6_2_8_us r 0 h8)
    (cut6_8_z_us r 8 2 h16)
    (cut6_4_8_us r 6 h5)
    (cut4_0_6_us r 4 h14)
    (cut4_2_6_us r 0 h12)
    (cut4_8_6_us r 2 h7)
    (cut4_6_z_8s r 6 h6)

theorem seed23252 (r : Model) : Yes (asgn r) (seeds 23252) :=
  moveClause r 23252 (sparseMask 0x3301ab03d1060906c106f3079108a108e30a5d0aa93071307730df30e730f531233127313b31a931ad3343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_8_5_us r 2 h14)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_8_z_us r 0 2 h20)
    (cut2_6_z_8s r 0 h10)
    (cut2_5_z_6s r 0 h13)
    (cut8_0_z_us r 2 5 h24)
    (cut8_2_z_us r 2 0 h23)
    (cut8_6_z_us r 2 8 h21)
    (cut8_5_z_us r 2 6 h22)
    (cut6_0_8_us r 5 h11)
    (cut6_2_8_us r 0 h9)
    (cut6_8_z_us r 8 2 h19)
    (cut6_5_8_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_2_6_us r 0 h12)
    (cut5_8_6_us r 2 h7)
    (cut5_6_z_8s r 6 h6)

theorem seed23253 (r : Model) : Yes (asgn r) (seeds 23253) :=
  moveClause r 23253 (sparseMask 0x47018f01ab03bd03d106f3079107b5084b08a108e308ef0a5d0aa93089308f312b312f317331a931ad33eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_8_7_us r 2 h11)
    (cut0_6_7_8s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut2_0_z_7s r 0 h14)
    (cut2_8_z_us r 0 2 h18)
    (cut2_6_z_8s r 0 h10)
    (cut2_7_z_6s r 0 h12)
    (cut8_0_z_us r 2 7 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_6_z_us r 2 8 h20)
    (cut8_7_z_us r 2 6 h19)
    (cut6_0_8_7s r h5)
    (cut6_2_8_us r 0 h9)
    (cut6_8_z_us r 8 2 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_0_z_us r 6 7 h24)
    (cut7_2_z_us r 6 0 h22)
    (cut7_8_z_us r 6 2 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed23254 (r : Model) : Yes (asgn r) (seeds 23254) :=
  moveClause r 23254 (sparseMask 0x5b01aa01c003d103e206f30791079e08a108e308f60901096e0a5d0aa930a130a7313f314331a931ad31b733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_8_9_us r 2 h8)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut2_0_z_9s r 0 h13)
    (cut2_8_z_us r 0 2 h16)
    (cut2_6_z_8s r 0 h10)
    (cut2_9_z_6s r 0 h11)
    (cut8_0_z_9p r 2 h19)
    (cut8_2_z_us r 2 0 h18)
    (cut8_6_z_us r 2 8 h17)
    (cut8_9_z_up r 2 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_2_8_us r 0 h9)
    (cut6_8_z_us r 8 2 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_0_z_up r 6 9 h20)
    (cut9_2_z_up r 6 0 h21)
    (cut9_8_z_up r 6 2 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed23255 (r : Model) : Yes (asgn r) (seeds 23255) :=
  moveClause r 23255 (sparseMask 0xa301ab031503d1040d04d907bb084b087d08a108ef09e90a5d0aa9308b3091315331573171317931b131b5326132773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h22)
    (cut0_8_z_us r 3 2 h18)
    (cut0_7_z_8s r 3 h11)
    (cut0_3_z_7s r 3 h15)
    (cut2_0_z_us r 0 3 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_7_z_8s r 0 h9)
    (cut2_3_z_7s r 0 h13)
    (cut8_0_z_us r 2 3 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_7_z_us r 2 8 h19)
    (cut8_3_z_us r 2 7 h20)
    (cut7_0_8_us r 3 h10)
    (cut7_2_8_us r 0 h8)
    (cut7_8_z_us r 8 2 h16)
    (cut7_3_8_us r 7 h5)
    (cut3_0_7_us r 3 h14)
    (cut3_2_7_us r 0 h12)
    (cut3_8_7_us r 2 h7)
    (cut3_7_z_8s r 7 h6)

theorem seed23256 (r : Model) : Yes (asgn r) (seeds 23256) :=
  moveClause r 23256 (sparseMask 0xa301ab031503d1051505db07bb084b087d08a108ef09fd0a5d0aa930bf30c1315b315f3171317931b131b532cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h22)
    (cut0_8_z_us r 4 2 h18)
    (cut0_7_z_8s r 4 h11)
    (cut0_4_z_7s r 4 h15)
    (cut2_0_z_us r 0 4 h24)
    (cut2_8_z_us r 0 2 h17)
    (cut2_7_z_8s r 0 h9)
    (cut2_4_z_7s r 0 h13)
    (cut8_0_z_us r 2 4 h23)
    (cut8_2_z_us r 2 0 h21)
    (cut8_7_z_us r 2 8 h19)
    (cut8_4_z_us r 2 7 h20)
    (cut7_0_8_us r 4 h10)
    (cut7_2_8_us r 0 h8)
    (cut7_8_z_us r 8 2 h16)
    (cut7_4_8_us r 7 h5)
    (cut4_0_7_us r 4 h14)
    (cut4_2_7_us r 0 h12)
    (cut4_8_7_us r 2 h7)
    (cut4_7_z_8s r 7 h6)

theorem seed23257 (r : Model) : Yes (asgn r) (seeds 23257) :=
  moveClause r 23257 (sparseMask 0x3301ab03d1060f06c107bb084b08a108ef0a5d0aa93071307730e930f130f531633167317931b131b5335533573369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_8_5_us r 2 h14)
    (cut0_7_5_8s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_8_z_us r 0 2 h20)
    (cut2_7_z_8s r 0 h10)
    (cut2_5_z_7s r 0 h13)
    (cut8_0_z_us r 2 5 h24)
    (cut8_2_z_us r 2 0 h23)
    (cut8_7_z_us r 2 8 h21)
    (cut8_5_z_us r 2 7 h22)
    (cut7_0_8_us r 5 h11)
    (cut7_2_8_us r 0 h9)
    (cut7_8_z_us r 8 2 h19)
    (cut7_5_8_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_2_7_us r 0 h12)
    (cut5_8_7_us r 2 h7)
    (cut5_7_z_8s r 7 h6)

theorem seed23258 (r : Model) : Yes (asgn r) (seeds 23258) :=
  moveClause r 23258 (sparseMask 0x3d01ab03d106ed079107bb084b08a108ef0a5d0aa9307d3083312931313135316b316f317931b131b533dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6509 r) rfl
  let h18 := neg h (eq6506 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 2 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h18)
    (cut0_8_6_us r 2 h14)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut2_0_z_6s r 0 h17)
    (cut2_8_z_us r 0 2 h20)
    (cut2_7_z_8s r 0 h10)
    (cut2_6_z_7s r 0 h13)
    (cut8_0_z_us r 2 6 h24)
    (cut8_2_z_us r 2 0 h23)
    (cut8_7_z_us r 2 8 h21)
    (cut8_6_z_us r 2 7 h22)
    (cut7_0_8_us r 6 h11)
    (cut7_2_8_us r 0 h9)
    (cut7_8_z_us r 8 2 h19)
    (cut7_6_8_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_2_7_us r 0 h12)
    (cut6_8_7_us r 2 h7)
    (cut6_7_z_8s r 7 h6)

theorem seed23259 (r : Model) : Yes (asgn r) (seeds 23259) :=
  moveClause r 23259 (sparseMask 0x5b018e01aa01c003d103e207bb084b085608a108ef08f609050968096e0a5d0aa930a130a7317d318131b131b531b73483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6663 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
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
  fiveTest r.q 0 2 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_8_9_us r 2 h6)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut2_0_z_9s r 0 h11)
    (cut2_8_z_us r 0 2 h14)
    (cut2_7_z_8s r 0 h8)
    (cut2_9_z_7s r 0 h9)
    (cut8_0_z_9p r 2 h18)
    (cut8_2_z_us r 2 0 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_9_z_up r 2 7 h24)
    (cut7_0_8_9p r h17)
    (cut7_2_8_us r 0 h7)
    (cut7_8_z_us r 8 2 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_0_z_up r 7 9 h19)
    (cut9_2_z_up r 7 0 h20)
    (cut9_8_z_up r 7 2 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed23260 (r : Model) : Yes (asgn r) (seeds 23260) :=
  moveClause r 23260 (sparseMask 0xa301ab01c001f702c202d4031503d103e2087d08a108f60909096e0a4f0a5d0aa9309f30a531b931bb31bd31ef327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq83 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 8 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_8_z_us r 1 2 h14)
    (cut0_9_z_8s r 1 h10)
    (cut0_1_z_9s r 1 h12)
    (cut2_0_z_us r 0 1 h18)
    (cut2_8_z_us r 0 2 h13)
    (cut2_9_z_8s r 0 h8)
    (cut2_1_z_9s r 0 h5)
    (cut8_0_z_us r 2 1 h17)
    (cut8_2_z_us r 2 0 h15)
    (cut8_9_z_up r 2 8 h24)
    (cut8_1_z_9p r 2 h20)
    (cut9_0_z_up r 8 1 h19)
    (cut9_2_z_up r 8 0 h22)
    (cut9_8_z_up r 8 2 h23)
    (cut9_1_z_up r 8 9 h21)
    (cut1_0_9_us r 1 h11)
    (cut1_2_9_us r 0 h6)
    (cut1_8_9_us r 2 h7)
    (cut1_9_z_8s r 9 h9)

theorem seed23261 (r : Model) : Yes (asgn r) (seeds 23261) :=
  moveClause r 23261 (sparseMask 0xa301ab01c0031503d103e2052105da05ec087d08a108f60909096e09fd0a5d0aa930c730c931b931bd31d131d532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq83 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h16)
    (cut0_8_z_us r 4 2 h14)
    (cut0_9_z_8s r 4 h10)
    (cut0_4_z_9s r 4 h12)
    (cut2_0_z_us r 0 4 h18)
    (cut2_8_z_us r 0 2 h13)
    (cut2_9_z_8s r 0 h9)
    (cut2_4_z_9s r 0 h8)
    (cut8_0_z_us r 2 4 h17)
    (cut8_2_z_us r 2 0 h15)
    (cut8_9_z_up r 2 8 h24)
    (cut8_4_z_9p r 2 h21)
    (cut9_0_z_up r 8 4 h19)
    (cut9_2_z_up r 8 0 h20)
    (cut9_8_z_up r 8 2 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut4_0_9_us r 4 h11)
    (cut4_2_9_us r 0 h7)
    (cut4_8_9_us r 2 h5)
    (cut4_9_z_8s r 9 h6)

theorem seed23262 (r : Model) : Yes (asgn r) (seeds 23262) :=
  moveClause r 23262 (sparseMask 0x5b01aa03d108a1090f097d09d00a5d0aa930a130a731b731c531f332293489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_9_us r 0 h11)
    (cut0_8_9_us r 2 h9)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h7)
    (cut2_0_z_9s r 0 h10)
    (cut2_8_z_us r 0 2 h12)
    (cut2_10_z_8s r 0 h8)
    (cut2_9_z_10s r 0 h6)
    (cut8_0_z_9p r 2 h14)
    (cut8_2_z_us r 2 0 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut8_9_z_10p r 2)
    (cut10_0_z_up r 8 9)
    (cut10_2_z_up r 8 0)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)

theorem seed23265 (r : Model) : Yes (asgn r) (seeds 23265) :=
  moveClause r 23265 (sparseMask 0x6900a301c00201022302d40315033103e2041904ea09130921092f093d0a4f0a5d0aaf0ac330a330a931c731c931cb31cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6674 r) rfl
  let h6 := neg h (eq6673 r) rfl
  let h7 := neg h (eq6672 r) rfl
  let h8 := neg h (eq6671 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq1184 r) rfl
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
  let h24 := pos h (eq630 r) rfl
  fiveTest r.q 0 2 9 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_9_z_us r 1 2 h14)
    (cut0_3_z_9s r 1 h10)
    (cut0_1_z_us r 1 3 h18)
    (cut2_0_z_us r 0 1 h19)
    (cut2_9_z_us r 0 2 h12)
    (cut2_3_z_9s r 0 h7)
    (cut2_1_z_us r 0 3 h17)
    (cut9_0_z_up r 2 1 h21)
    (cut9_2_z_up r 2 0 h23)
    (cut9_3_z_up r 2 9 h24)
    (cut9_1_z_up r 2 3 h22)
    (cut3_0_9_us r 1 h9)
    (cut3_2_9_us r 0 h5)
    (cut3_9_z_us r 9 2 h11)
    (cut3_1_9_us r 3 h6)
    (cut1_0_z_us r 3 1 h20)
    (cut1_2_z_us r 3 0 h15)
    (cut1_9_z_us r 3 2 h13)
    (cut1_3_z_9s r 3 h8)

theorem seed23266 (r : Model) : Yes (asgn r) (seeds 23266) :=
  moveClause r 23266 (sparseMask 0x6900a301c00201022302d40315033103e2052105ec09130921092f094b0a4f0a5d0aaf0b2530c730c931cf31d131d331d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1428 r) rfl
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
  fiveTest r.q 0 2 9 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_9_z_us r 1 2 h14)
    (cut0_4_z_9s r 1 h10)
    (cut0_1_z_us r 1 4 h18)
    (cut2_0_z_us r 0 1 h19)
    (cut2_9_z_us r 0 2 h12)
    (cut2_4_z_9s r 0 h7)
    (cut2_1_z_us r 0 4 h17)
    (cut9_0_z_up r 2 1 h21)
    (cut9_2_z_up r 2 0 h23)
    (cut9_4_z_up r 2 9 h24)
    (cut9_1_z_up r 2 4 h22)
    (cut4_0_9_us r 1 h9)
    (cut4_2_9_us r 0 h5)
    (cut4_9_z_us r 9 2 h11)
    (cut4_1_9_us r 4 h6)
    (cut1_0_z_us r 4 1 h20)
    (cut1_2_z_us r 4 0 h15)
    (cut1_9_z_us r 4 2 h13)
    (cut1_4_z_9s r 4 h8)

theorem seed23267 (r : Model) : Yes (asgn r) (seeds 23267) :=
  moveClause r 23267 (sparseMask 0x3d016d01c003a703e2052105ec0703072f079e092f094b09610a5d0aaf0b59307d3083313f31d131d532e732e933c533c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6927 r) rfl
  let h6 := neg h (eq6926 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h13)
    (cut0_9_6_us r 2 h11)
    (cut0_4_6_9s r h6)
    (cut0_6_z_us r 6 4 h18)
    (cut2_0_z_6s r 0 h12)
    (cut2_9_z_us r 0 2 h16)
    (cut2_4_z_9s r 0 h10)
    (cut2_6_z_us r 0 4 h17)
    (cut9_0_z_up r 2 6 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_4_z_up r 2 9 h23)
    (cut9_6_z_up r 2 4 h24)
    (cut4_0_9_6s r h5)
    (cut4_2_9_us r 0 h9)
    (cut4_9_z_us r 9 2 h15)
    (cut4_6_9_us r 4 h8)
    (cut6_0_z_us r 4 6 h20)
    (cut6_2_z_us r 4 0 h19)
    (cut6_9_z_us r 4 2 h14)
    (cut6_4_z_9s r 4 h7)

theorem seed23268 (r : Model) : Yes (asgn r) (seeds 23268) :=
  moveClause r 23268 (sparseMask 0x47018f01c003bd03e2052105ec07cb07f30856092f094b09690a5d0aaf0b633089308f317d31d131d532eb32ed342f3431) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6980 r) rfl
  let h6 := neg h (eq6979 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_9_7_us r 2 h11)
    (cut0_4_7_9s r h6)
    (cut0_7_z_us r 7 4 h18)
    (cut2_0_z_7s r 0 h12)
    (cut2_9_z_us r 0 2 h16)
    (cut2_4_z_9s r 0 h10)
    (cut2_7_z_us r 0 4 h17)
    (cut9_0_z_up r 2 7 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_4_z_up r 2 9 h23)
    (cut9_7_z_up r 2 4 h24)
    (cut4_0_9_7s r h5)
    (cut4_2_9_us r 0 h9)
    (cut4_9_z_us r 9 2 h15)
    (cut4_7_9_us r 4 h8)
    (cut7_0_z_us r 4 7 h20)
    (cut7_2_z_us r 4 0 h19)
    (cut7_9_z_us r 4 2 h14)
    (cut7_4_z_9s r 4 h7)

theorem seed23269 (r : Model) : Yes (asgn r) (seeds 23269) :=
  moveClause r 23269 (sparseMask 0x5101ab01c003d103e2052105da05ec087d08a108f6092f094b096e0a5d0aaf0b6b3095309b31b931d131d532ef346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_9_8_us r 2 h10)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut2_0_z_8s r 0 h11)
    (cut2_9_z_us r 0 2 h14)
    (cut2_4_z_9s r 0 h9)
    (cut2_8_z_us r 0 4 h15)
    (cut9_0_z_up r 2 8 h19)
    (cut9_2_z_up r 2 0 h20)
    (cut9_4_z_up r 2 9 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_2_9_us r 0 h8)
    (cut4_9_z_us r 9 2 h13)
    (cut4_8_9_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_2_z_us r 4 0 h17)
    (cut8_9_z_up r 4 2 h24)
    (cut8_4_z_9p r 4 h21)

theorem seed23270 (r : Model) : Yes (asgn r) (seeds 23270) :=
  moveClause r 23270 (sparseMask 0x6503e2052105ec092f094b0985099d0a5d0aaf0b7530ad30b331d131d531f332f134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 2 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h8)
    (cut0_4_10_9s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h16)
    (cut2_4_z_9s r 0 h10)
    (cut2_10_z_us r 0 4 h13)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut4_0_9_10s r h5)
    (cut4_2_9_us r 0 h9)
    (cut4_9_z_us r 9 2 h15)
    (cut4_10_9_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)

theorem seed23271 (r : Model) : Yes (asgn r) (seeds 23271) :=
  moveClause r 23271 (sparseMask 0x3d016d01c003a703e2061b06d006e7079e092f095709610a5d0aaf307d308330e130e5313f31d931dd3377337933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_9_6_us r 2 h11)
    (cut0_5_6_9s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut2_0_z_6s r 0 h14)
    (cut2_9_z_us r 0 2 h18)
    (cut2_5_z_9s r 0 h10)
    (cut2_6_z_5s r 0 h12)
    (cut9_0_z_up r 2 6 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_5_z_up r 2 9 h23)
    (cut9_6_z_up r 2 5 h24)
    (cut5_0_9_6s r h5)
    (cut5_2_9_us r 0 h9)
    (cut5_9_z_us r 9 2 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_0_z_us r 5 6 h20)
    (cut6_2_z_us r 5 0 h19)
    (cut6_9_z_us r 5 2 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed23272 (r : Model) : Yes (asgn r) (seeds 23272) :=
  moveClause r 23272 (sparseMask 0x47018f01c003bd03e2061b06d007b10856092f095709690a5d0aaf3089308f30eb30ef317d31d931dd337d337f343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_9_7_us r 2 h11)
    (cut0_5_7_9s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut2_0_z_7s r 0 h14)
    (cut2_9_z_us r 0 2 h18)
    (cut2_5_z_9s r 0 h10)
    (cut2_7_z_5s r 0 h12)
    (cut9_0_z_up r 2 7 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_5_z_up r 2 9 h23)
    (cut9_7_z_up r 2 5 h24)
    (cut5_0_9_7s r h5)
    (cut5_2_9_us r 0 h9)
    (cut5_9_z_us r 9 2 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_2_z_us r 5 0 h19)
    (cut7_9_z_us r 5 2 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed23273 (r : Model) : Yes (asgn r) (seeds 23273) :=
  moveClause r 23273 (sparseMask 0x5101ab01c003d103e2061b06c006d0086508f6092f0957096e0a5d0aaf3095309b30f530f931b931d931dd338334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h14)
    (cut0_9_8_us r 2 h10)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h12)
    (cut2_0_z_8s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut2_5_z_9s r 0 h9)
    (cut2_8_z_5s r 0 h11)
    (cut9_0_z_up r 2 8 h19)
    (cut9_2_z_up r 2 0 h20)
    (cut9_5_z_up r 2 9 h22)
    (cut9_8_z_up r 2 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_2_9_us r 0 h8)
    (cut5_9_z_us r 9 2 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_0_z_us r 5 8 h18)
    (cut8_2_z_us r 5 0 h17)
    (cut8_9_z_up r 5 2 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed23274 (r : Model) : Yes (asgn r) (seeds 23274) :=
  moveClause r 23274 (sparseMask 0x6503e2061b06d0092f095709710a5d0aaf30ad30b33109310d31d931dd31f3338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h14)
    (cut0_9_10_us r 2 h8)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut2_0_z_10s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut2_5_z_9s r 0 h10)
    (cut2_10_z_5s r 0 h11)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut5_0_9_10s r h5)
    (cut5_2_9_us r 0 h9)
    (cut5_9_z_us r 9 2 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed23275 (r : Model) : Yes (asgn r) (seeds 23275) :=
  moveClause r 23275 (sparseMask 0x3301c003e2060906d006f9079e092f09610a5d0aaf3071307730df30e730ff31233127314531e131e53347334933773379) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6888 r) rfl
  let h6 := neg h (eq6887 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6863 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_9_5_us r 2 h14)
    (cut0_6_5_9s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_9_z_us r 0 2 h20)
    (cut2_6_z_9s r 0 h10)
    (cut2_5_z_6s r 0 h13)
    (cut9_0_z_up r 2 5 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_6_z_up r 2 9 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut6_0_9_us r 5 h11)
    (cut6_2_9_us r 0 h9)
    (cut6_9_z_us r 9 2 h19)
    (cut6_5_9_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_2_6_us r 0 h12)
    (cut5_9_6_us r 2 h7)
    (cut5_6_z_9s r 6 h6)

theorem seed23276 (r : Model) : Yes (asgn r) (seeds 23276) :=
  moveClause r 23276 (sparseMask 0x5101ab01c003d103e206f90790079e086908f6092f0961096e0a5d0aaf3095309b3135313931b931e131e533ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h14)
    (cut0_9_8_us r 2 h10)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut2_0_z_8s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut2_6_z_9s r 0 h9)
    (cut2_8_z_6s r 0 h11)
    (cut9_0_z_up r 2 8 h19)
    (cut9_2_z_up r 2 0 h20)
    (cut9_6_z_up r 2 9 h22)
    (cut9_8_z_up r 2 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_2_9_us r 0 h8)
    (cut6_9_z_us r 9 2 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_2_z_us r 6 0 h17)
    (cut8_9_z_up r 6 2 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed23277 (r : Model) : Yes (asgn r) (seeds 23277) :=
  moveClause r 23277 (sparseMask 0x6503e206f9079e092f096109750a5d0aaf30ad30b33149314d31e131e531f33403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h14)
    (cut0_9_10_us r 2 h8)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut2_0_z_10s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut2_6_z_9s r 0 h10)
    (cut2_10_z_6s r 0 h11)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut6_0_9_10s r h5)
    (cut6_2_9_us r 0 h9)
    (cut6_9_z_us r 9 2 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)

theorem seed23278 (r : Model) : Yes (asgn r) (seeds 23278) :=
  moveClause r 23278 (sparseMask 0x3301c003e2060f06d007c10856092f09690a5d0aaf3071307730e930f130ff31633167318331e931ed3359335b337d337f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6891 r) rfl
  let h6 := neg h (eq6890 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6872 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_9_5_us r 2 h14)
    (cut0_7_5_9s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_9_z_us r 0 2 h20)
    (cut2_7_z_9s r 0 h10)
    (cut2_5_z_7s r 0 h13)
    (cut9_0_z_up r 2 5 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut9_5_z_up r 2 7 h23)
    (cut7_0_9_us r 5 h11)
    (cut7_2_9_us r 0 h9)
    (cut7_9_z_us r 9 2 h19)
    (cut7_5_9_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_2_7_us r 0 h12)
    (cut5_9_7_us r 2 h7)
    (cut5_7_z_9s r 7 h6)

theorem seed23279 (r : Model) : Yes (asgn r) (seeds 23279) :=
  moveClause r 23279 (sparseMask 0x3d01c003e206ed079e07c10856092f09690a5d0aaf307d308331293131313f316b316f318331e931ed33e133e333f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6509 r) rfl
  let h18 := neg h (eq6506 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 2 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h18)
    (cut0_9_6_us r 2 h14)
    (cut0_7_6_9s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut2_0_z_6s r 0 h17)
    (cut2_9_z_us r 0 2 h20)
    (cut2_7_z_9s r 0 h10)
    (cut2_6_z_7s r 0 h13)
    (cut9_0_z_up r 2 6 h21)
    (cut9_2_z_up r 2 0 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut9_6_z_up r 2 7 h23)
    (cut7_0_9_us r 6 h11)
    (cut7_2_9_us r 0 h9)
    (cut7_9_z_us r 9 2 h19)
    (cut7_6_9_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_2_7_us r 0 h12)
    (cut6_9_7_us r 2 h7)
    (cut6_7_z_9s r 7 h6)

theorem seed23280 (r : Model) : Yes (asgn r) (seeds 23280) :=
  moveClause r 23280 (sparseMask 0x51018e01ab01c003d103e207c1084a0856086d08ee08f6092f0969096e0a5d0aaf3095309b3173317731b931e931ed3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6690 r) rfl
  let h7 := neg h (eq6688 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_9_8_us r 2 h8)
    (cut0_7_8_9s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut2_0_z_8s r 0 h11)
    (cut2_9_z_us r 0 2 h14)
    (cut2_7_z_9s r 0 h7)
    (cut2_8_z_7s r 0 h9)
    (cut9_0_z_up r 2 8 h18)
    (cut9_2_z_up r 2 0 h19)
    (cut9_7_z_up r 2 9 h21)
    (cut9_8_z_up r 2 7 h23)
    (cut7_0_9_8p r h17)
    (cut7_2_9_us r 0 h6)
    (cut7_9_z_us r 9 2 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_0_z_us r 7 8 h16)
    (cut8_2_z_us r 7 0 h15)
    (cut8_9_z_up r 7 2 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed23281 (r : Model) : Yes (asgn r) (seeds 23281) :=
  moveClause r 23281 (sparseMask 0x65018603e207c10856092f0969097909ca0a5d0aaf30ad30b33187318b31e931ed31f3349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 2 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h6)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h14)
    (cut2_7_z_9s r 0 h8)
    (cut2_10_z_7s r 0 h9)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h16)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut7_0_9_10p r h15)
    (cut7_2_9_us r 0 h7)
    (cut7_9_z_us r 9 2 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed23282 (r : Model) : Yes (asgn r) (seeds 23282) :=
  moveClause r 23282 (sparseMask 0xa301aa01c0031503d003e2051b05da05ec087308f60913092f096e09fd0a5d0aaf30c330c53199319d31b731f132df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 2 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h15)
    (cut0_9_z_us r 4 2 h14)
    (cut0_8_z_9s r 4 h8)
    (cut0_4_z_8s r 4 h12)
    (cut2_0_z_us r 0 4 h16)
    (cut2_9_z_us r 0 2 h13)
    (cut2_8_z_9s r 0 h7)
    (cut2_4_z_8s r 0 h10)
    (cut9_0_z_up r 2 4 h18)
    (cut9_2_z_up r 2 0 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut9_4_z_up r 2 8 h22)
    (cut8_0_9_up r 4 h17)
    (cut8_2_9_up r 0 h19)
    (cut8_9_z_up r 9 2 h24)
    (cut8_4_9_up r 8 h21)
    (cut4_0_8_us r 4 h11)
    (cut4_2_8_us r 0 h9)
    (cut4_9_8_us r 2 h6)
    (cut4_8_z_9s r 8 h5)

theorem seed23283 (r : Model) : Yes (asgn r) (seeds 23283) :=
  moveClause r 23283 (sparseMask 0x4701aa01c003d003e207bb084a0856087308ee08f6092f0968096e0a5d0aaf3089308f31713179317d31b131b531f1344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1177 r) rfl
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
  fiveTest r.q 0 2 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_9_7_us r 2 h9)
    (cut0_8_7_9s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h12)
    (cut2_9_z_us r 0 2 h14)
    (cut2_8_z_9s r 0 h6)
    (cut2_7_z_8s r 0 h8)
    (cut9_0_z_up r 2 7 h16)
    (cut9_2_z_up r 2 0 h18)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h20)
    (cut8_0_9_up r 7 h15)
    (cut8_2_9_up r 0 h17)
    (cut8_9_z_up r 9 2 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_2_8_us r 0 h7)
    (cut7_9_8_up r 2 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed23284 (r : Model) : Yes (asgn r) (seeds 23284) :=
  moveClause r 23284 (sparseMask 0x6900a30201022303150331052709850991099d09b50a4f0a5d0ab30b2530cb30cd3203320532073209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1428 r) rfl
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
  fiveTest r.q 0 2 10 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h16)
    (cut0_10_z_us r 1 2 h14)
    (cut0_4_z_10s r 1 h10)
    (cut0_1_z_us r 1 4 h18)
    (cut2_0_z_us r 0 1 h19)
    (cut2_10_z_us r 0 2 h12)
    (cut2_4_z_10s r 0 h7)
    (cut2_1_z_us r 0 4 h17)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)
    (cut10_4_z_up r 2 10)
    (cut10_1_z_up r 2 4)
    (cut4_0_10_us r 1 h9)
    (cut4_2_10_us r 0 h5)
    (cut4_10_z_us r 10 2 h11)
    (cut4_1_10_us r 4 h6)
    (cut1_0_z_us r 4 1 h20)
    (cut1_2_z_us r 4 0 h15)
    (cut1_10_z_us r 4 2 h13)
    (cut1_4_z_10s r 4 h8)

theorem seed23285 (r : Model) : Yes (asgn r) (seeds 23285) :=
  moveClause r 23285 (sparseMask 0xa300dd031503530423045b05270985099d09a909b509e90a5d0ab30b4130cb30cd32053209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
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
  fiveTest r.q 0 2 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 3 0 h18)
    (cut0_10_z_us r 3 2 h14)
    (cut0_4_z_10s r 3 h10)
    (cut0_3_z_us r 3 4 h16)
    (cut2_0_z_us r 0 3 h20)
    (cut2_10_z_us r 0 2 h13)
    (cut2_4_z_10s r 0 h8)
    (cut2_3_z_us r 0 4 h15)
    (cut10_0_z_up r 2 3)
    (cut10_2_z_up r 2 0)
    (cut10_4_z_up r 2 10)
    (cut10_3_z_up r 2 4)
    (cut4_0_10_us r 3 h9)
    (cut4_2_10_us r 0 h7)
    (cut4_10_z_us r 10 2 h11)
    (cut4_3_10_us r 4 h5)
    (cut3_0_z_us r 4 3 h19)
    (cut3_2_z_us r 4 0 h17)
    (cut3_10_z_us r 4 2 h12)
    (cut3_4_z_10s r 4 h6)

theorem seed23286 (r : Model) : Yes (asgn r) (seeds 23286) :=
  moveClause r 23286 (sparseMask 0x5101ab03d1052705d8087d08a1099d09b509d00a5d0ab30b6b3095309b31c13205320932ff346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_10_8_us r 2 h10)
    (cut0_4_8_10s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut2_0_z_8s r 0 h11)
    (cut2_10_z_us r 0 2 h14)
    (cut2_4_z_10s r 0 h9)
    (cut2_8_z_us r 0 4 h15)
    (cut10_0_z_up r 2 8)
    (cut10_2_z_up r 2 0)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut4_0_10_8s r h5)
    (cut4_2_10_us r 0 h8)
    (cut4_10_z_us r 10 2 h13)
    (cut4_8_10_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_2_z_us r 4 0 h17)
    (cut8_10_z_up r 4 2 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed23287 (r : Model) : Yes (asgn r) (seeds 23287) :=
  moveClause r 23287 (sparseMask 0x5b01c003e205270913092f099d09b50a5d0ab30b7130a130a731f532053209330134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 2 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_10_9_us r 2 h10)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut2_0_z_9s r 0 h11)
    (cut2_10_z_us r 0 2 h14)
    (cut2_4_z_10s r 0 h9)
    (cut2_9_z_us r 0 4 h15)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut4_0_10_9s r h5)
    (cut4_2_10_us r 0 h8)
    (cut4_10_z_us r 10 2 h13)
    (cut4_9_10_us r 4 h7)
    (cut9_0_z_up r 4 9 h17)
    (cut9_2_z_up r 4 0 h18)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)

theorem seed23288 (r : Model) : Yes (asgn r) (seeds 23288) :=
  moveClause r 23288 (sparseMask 0x3d016d03a7062106e7099d09bf09c70a5d0ab3307d308330e130e53149320d3211338b338d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h15)
    (cut0_10_6_us r 2 h11)
    (cut0_5_6_10s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut2_0_z_6s r 0 h14)
    (cut2_10_z_us r 0 2 h18)
    (cut2_5_z_10s r 0 h10)
    (cut2_6_z_5s r 0 h12)
    (cut10_0_z_up r 2 6)
    (cut10_2_z_up r 2 0)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut5_0_10_6s r h5)
    (cut5_2_10_us r 0 h9)
    (cut5_10_z_us r 10 2 h17)
    (cut5_6_10_us r 5 h8)
    (cut6_0_z_us r 5 6 h20)
    (cut6_2_z_us r 5 0 h19)
    (cut6_10_z_us r 5 2 h16)
    (cut6_5_z_10s r 5 h7)

theorem seed23289 (r : Model) : Yes (asgn r) (seeds 23289) :=
  moveClause r 23289 (sparseMask 0x47018f03bd062107b1099d09bf09cd0a5d0ab33089308f30eb30ef3187320d321133913393343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h15)
    (cut0_10_7_us r 2 h11)
    (cut0_5_7_10s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut2_0_z_7s r 0 h14)
    (cut2_10_z_us r 0 2 h18)
    (cut2_5_z_10s r 0 h10)
    (cut2_7_z_5s r 0 h12)
    (cut10_0_z_up r 2 7)
    (cut10_2_z_up r 2 0)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut5_0_10_7s r h5)
    (cut5_2_10_us r 0 h9)
    (cut5_10_z_us r 10 2 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_2_z_us r 5 0 h19)
    (cut7_10_z_us r 5 2 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed23290 (r : Model) : Yes (asgn r) (seeds 23290) :=
  moveClause r 23290 (sparseMask 0x5b01c003e2062108fd099d09bf0a5d0ab330a130a730ff310331f5320d3211339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 2 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_10_9_us r 2 h10)
    (cut0_5_9_10s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut2_0_z_9s r 0 h13)
    (cut2_10_z_us r 0 2 h16)
    (cut2_5_z_10s r 0 h9)
    (cut2_9_z_5s r 0 h11)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_0_10_9s r h5)
    (cut5_2_10_us r 0 h8)
    (cut5_10_z_us r 10 2 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_0_z_up r 5 9 h17)
    (cut9_2_z_up r 5 0 h18)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed23291 (r : Model) : Yes (asgn r) (seeds 23291) :=
  moveClause r 23291 (sparseMask 0xa301e5031506ff0985099d09c70a4f0a5d0ab3307b30813147314b314f3213321532173219323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 2 10 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h19)
    (cut0_10_z_us r 1 2 h18)
    (cut0_6_z_10s r 1 h13)
    (cut0_1_z_6s r 1 h15)
    (cut2_0_z_us r 0 1 h20)
    (cut2_10_z_us r 0 2 h17)
    (cut2_6_z_10s r 0 h9)
    (cut2_1_z_6s r 0 h5)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)
    (cut10_6_z_up r 2 10)
    (cut10_1_z_up r 2 6)
    (cut6_0_10_us r 1 h11)
    (cut6_2_10_us r 0 h7)
    (cut6_10_z_us r 10 2 h16)
    (cut6_1_10_us r 6 h8)
    (cut1_0_6_us r 1 h14)
    (cut1_2_6_us r 0 h6)
    (cut1_10_6_us r 2 h12)
    (cut1_6_z_10s r 6 h10)

theorem seed23292 (r : Model) : Yes (asgn r) (seeds 23292) :=
  moveClause r 23292 (sparseMask 0x33060906ff099d09c70a5d0ab33071307730df30e7310931233127314f32153219334b334d338b338d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6898 r) rfl
  let h6 := neg h (eq6897 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6865 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 0 2 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_10_5_us r 2 h14)
    (cut0_6_5_10s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_10_z_us r 0 2 h20)
    (cut2_6_z_10s r 0 h10)
    (cut2_5_z_6s r 0 h13)
    (cut10_0_z_up r 2 5)
    (cut10_2_z_up r 2 0)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut6_0_10_us r 5 h11)
    (cut6_2_10_us r 0 h9)
    (cut6_10_z_us r 10 2 h19)
    (cut6_5_10_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_2_6_us r 0 h12)
    (cut5_10_6_us r 2 h7)
    (cut5_6_z_10s r 6 h6)

theorem seed23293 (r : Model) : Yes (asgn r) (seeds 23293) :=
  moveClause r 23293 (sparseMask 0x5b01c003e206ff0901099d09c70a5d0ab330a130a7313f314331f5321532193411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 2 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h14)
    (cut0_10_9_us r 2 h10)
    (cut0_6_9_10s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut2_0_z_9s r 0 h13)
    (cut2_10_z_us r 0 2 h16)
    (cut2_6_z_10s r 0 h9)
    (cut2_9_z_6s r 0 h11)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut6_0_10_9s r h5)
    (cut6_2_10_us r 0 h8)
    (cut6_10_z_us r 10 2 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_0_z_up r 6 9 h17)
    (cut9_2_z_up r 6 0 h18)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)

theorem seed23294 (r : Model) : Yes (asgn r) (seeds 23294) :=
  moveClause r 23294 (sparseMask 0xa301eb031507c70985099d09cd0a4f0a5d0ab33087308d31853189318d321b321d321f322132513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq247 r) rfl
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
  fiveTest r.q 0 2 10 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 1 0 h19)
    (cut0_10_z_us r 1 2 h18)
    (cut0_7_z_10s r 1 h13)
    (cut0_1_z_7s r 1 h15)
    (cut2_0_z_us r 0 1 h20)
    (cut2_10_z_us r 0 2 h17)
    (cut2_7_z_10s r 0 h9)
    (cut2_1_z_7s r 0 h5)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)
    (cut10_7_z_up r 2 10)
    (cut10_1_z_up r 2 7)
    (cut7_0_10_us r 1 h11)
    (cut7_2_10_us r 0 h7)
    (cut7_10_z_us r 10 2 h16)
    (cut7_1_10_us r 7 h8)
    (cut1_0_7_us r 1 h14)
    (cut1_2_7_us r 0 h6)
    (cut1_10_7_us r 2 h12)
    (cut1_7_z_10s r 7 h10)

theorem seed23295 (r : Model) : Yes (asgn r) (seeds 23295) :=
  moveClause r 23295 (sparseMask 0x33060f07c7099d09cd0a5d0ab33071307730e930f1310931633167318d321d3221335d335f33913393) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6901 r) rfl
  let h6 := neg h (eq6900 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6874 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 0 2 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h18)
    (cut0_10_5_us r 2 h14)
    (cut0_7_5_10s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut2_0_z_5s r 0 h17)
    (cut2_10_z_us r 0 2 h20)
    (cut2_7_z_10s r 0 h10)
    (cut2_5_z_7s r 0 h13)
    (cut10_0_z_up r 2 5)
    (cut10_2_z_up r 2 0)
    (cut10_7_z_up r 2 10)
    (cut10_5_z_up r 2 7)
    (cut7_0_10_us r 5 h11)
    (cut7_2_10_us r 0 h9)
    (cut7_10_z_us r 10 2 h19)
    (cut7_5_10_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_2_7_us r 0 h12)
    (cut5_10_7_us r 2 h7)
    (cut5_7_z_10s r 7 h6)

theorem seed23296 (r : Model) : Yes (asgn r) (seeds 23296) :=
  moveClause r 23296 (sparseMask 0x3d06ed07c7099d09cd0a5d0ab3307d3083312931313149316b316f318d321d322133e533e734073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6942 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6509 r) rfl
  let h18 := neg h (eq6506 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 0 2 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_6_us r 0 h18)
    (cut0_10_6_us r 2 h14)
    (cut0_7_6_10s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut2_0_z_6s r 0 h17)
    (cut2_10_z_us r 0 2 h20)
    (cut2_7_z_10s r 0 h10)
    (cut2_6_z_7s r 0 h13)
    (cut10_0_z_up r 2 6)
    (cut10_2_z_up r 2 0)
    (cut10_7_z_up r 2 10)
    (cut10_6_z_up r 2 7)
    (cut7_0_10_us r 6 h11)
    (cut7_2_10_us r 0 h9)
    (cut7_10_z_us r 10 2 h19)
    (cut7_6_10_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_2_7_us r 0 h12)
    (cut6_10_7_us r 2 h7)
    (cut6_7_z_10s r 7 h6)

theorem seed23297 (r : Model) : Yes (asgn r) (seeds 23297) :=
  moveClause r 23297 (sparseMask 0x5b018601c003e207c709050966099d09cd0a5d0ab330a130a7317d318131f5321d3221349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 2 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_10_9_us r 2 h8)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut2_0_z_9s r 0 h11)
    (cut2_10_z_us r 0 2 h14)
    (cut2_7_z_10s r 0 h7)
    (cut2_9_z_7s r 0 h9)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut7_0_10_9p r h15)
    (cut7_2_10_us r 0 h6)
    (cut7_10_z_us r 10 2 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_0_z_up r 7 9 h16)
    (cut9_2_z_up r 7 0 h17)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)

theorem seed23298 (r : Model) : Yes (asgn r) (seeds 23298) :=
  moveClause r 23298 (sparseMask 0xa301a6031503ce051b05d808790985099d09d009fd0a5d0ab330c330c53199319d31bf322532e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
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
  fiveTest r.q 0 2 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_z_us r 4 0 h15)
    (cut0_10_z_us r 4 2 h14)
    (cut0_8_z_10s r 4 h8)
    (cut0_4_z_8s r 4 h12)
    (cut2_0_z_us r 0 4 h16)
    (cut2_10_z_us r 0 2 h13)
    (cut2_8_z_10s r 0 h7)
    (cut2_4_z_8s r 0 h10)
    (cut10_0_z_up r 2 4)
    (cut10_2_z_up r 2 0)
    (cut10_8_z_up r 2 10)
    (cut10_4_z_up r 2 8)
    (cut8_0_10_up r 4 h17)
    (cut8_2_10_up r 0 h18)
    (cut8_10_z_up r 10 2 h20)
    (cut8_4_10_up r 8 h19)
    (cut4_0_8_us r 4 h11)
    (cut4_2_8_us r 0 h9)
    (cut4_10_8_us r 2 h6)
    (cut4_8_z_10s r 8 h5)

theorem seed23299 (r : Model) : Yes (asgn r) (seeds 23299) :=
  moveClause r 23299 (sparseMask 0x4701a603ce07bb0848087908ec099d09cc09d00a5d0ab33089308f31713179318731b131b532253451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_7_us r 0 h13)
    (cut0_10_7_us r 2 h9)
    (cut0_8_7_10s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut2_0_z_7s r 0 h12)
    (cut2_10_z_us r 0 2 h14)
    (cut2_8_z_10s r 0 h6)
    (cut2_7_z_8s r 0 h8)
    (cut10_0_z_up r 2 7)
    (cut10_2_z_up r 2 0)
    (cut10_8_z_up r 2 10)
    (cut10_7_z_up r 2 8)
    (cut8_0_10_up r 7 h15)
    (cut8_2_10_up r 0 h16)
    (cut8_10_z_up r 10 2 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_0_8_us r 7 h10)
    (cut7_2_8_us r 0 h7)
    (cut7_10_8_up r 2 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed23300 (r : Model) : Yes (asgn r) (seeds 23300) :=
  moveClause r 23300 (sparseMask 0x5b01c003ce03e208790909099d09d00a5d0ab330a130a731b931bd31f5322534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 2 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h11)
    (cut0_10_9_us r 2 h7)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut2_0_z_9s r 0 h10)
    (cut2_10_z_us r 0 2 h12)
    (cut2_8_z_10s r 0 h6)
    (cut2_9_z_8s r 0 h8)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut8_0_10_9p r )
    (cut8_2_10_up r 0 h14)
    (cut8_10_z_up r 10 2 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_2_z_up r 8 0 h15)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)

theorem seed23301 (r : Model) : Yes (asgn r) (seeds 23301) :=
  moveClause r 23301 (sparseMask 0x5101ab0245028102c3043f049704d9063d066d06c1086508d50a1d0ac10ac3309330973099309d30f330f530f730fb3237) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6727 r) rfl
  let h6 := neg h (eq6569 r) rfl
  let h7 := neg h (eq6567 r) rfl
  let h8 := neg h (eq6566 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 1 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_1_8_us r 3 h13)
    (cut0_5_8_us r 1 h9)
    (cut0_8_z_5s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_1_z_us r 0 3 h23)
    (cut3_5_z_us r 0 1 h16)
    (cut3_8_z_5s r 0 h5)
    (cut1_0_z_8s r 3 h11)
    (cut1_3_z_us r 3 0 h20)
    (cut1_5_z_us r 3 1 h17)
    (cut1_8_z_5s r 3 h7)
    (cut5_0_z_8s r 1 h6)
    (cut5_3_z_us r 1 0 h19)
    (cut5_1_z_us r 1 3 h22)
    (cut5_8_z_us r 1 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_3_z_us r 5 0 h18)
    (cut8_1_z_us r 5 3 h21)
    (cut8_5_z_us r 5 1 h15)

theorem seed23302 (r : Model) : Yes (asgn r) (seeds 23302) :=
  moveClause r 23302 (sparseMask 0x5b01c00245028102d4043f049704ea063d066d06d008fd09570a1d0ac10ac3309f30a330a530a930fd30ff310131053239) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6728 r) rfl
  let h6 := neg h (eq6574 r) rfl
  let h7 := neg h (eq6572 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 1 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_1_9_us r 3 h13)
    (cut0_5_9_us r 1 h9)
    (cut0_9_z_5s r 9 h8)
    (cut3_0_z_9s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_5_z_us r 0 1 h15)
    (cut3_9_z_5s r 0 h5)
    (cut1_0_z_9s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_5_z_us r 3 1 h16)
    (cut1_9_z_5s r 3 h7)
    (cut5_0_z_9s r 1 h6)
    (cut5_3_z_us r 1 0 h17)
    (cut5_1_z_us r 1 3 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_3_z_up r 5 0 h23)
    (cut9_1_z_up r 5 3 h22)
    (cut9_5_z_up r 5 1 h24)

theorem seed23303 (r : Model) : Yes (asgn r) (seeds 23303) :=
  moveClause r 23303 (sparseMask 0x6502450281043f0497063d066d097109bf0a1d0ac10ac330ab30af30b130b531073109310b310f323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6579 r) rfl
  let h7 := neg h (eq6577 r) rfl
  let h8 := neg h (eq6576 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 3 1 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_1_10_us r 3 h13)
    (cut0_5_10_us r 1 h9)
    (cut0_10_z_5s r 10 h8)
    (cut3_0_z_10s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_5_z_us r 0 1 h15)
    (cut3_10_z_5s r 0 h5)
    (cut1_0_z_10s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_5_z_us r 3 1 h16)
    (cut1_10_z_5s r 3 h7)
    (cut5_0_z_10s r 1 h6)
    (cut5_3_z_us r 1 0 h17)
    (cut5_1_z_us r 1 3 h19)
    (cut5_10_z_us r 1 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)

theorem seed23304 (r : Model) : Yes (asgn r) (seeds 23304) :=
  moveClause r 23304 (sparseMask 0x33016d02450299043f04af0609069b07190745076f0a2b0ac10ac3306f30733075307930df30e130e73121312532453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 1 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_1_5_us r 3 h15)
    (cut0_6_5_us r 1 h10)
    (cut0_5_z_6s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_1_z_us r 0 3 h23)
    (cut3_6_z_us r 0 1 h17)
    (cut3_5_z_6s r 0 h6)
    (cut1_0_z_5s r 3 h13)
    (cut1_3_z_us r 3 0 h21)
    (cut1_6_z_us r 3 1 h18)
    (cut1_5_z_6s r 3 h8)
    (cut6_0_z_us r 1 5 h24)
    (cut6_3_z_us r 1 0 h20)
    (cut6_1_z_us r 1 3 h22)
    (cut6_5_z_us r 1 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_3_6_us r 0 h5)
    (cut5_1_6_us r 3 h7)
    (cut5_6_z_us r 6 1 h16)

theorem seed23305 (r : Model) : Yes (asgn r) (seeds 23305) :=
  moveClause r 23305 (sparseMask 0x5101ab0245029902c3043f04af04d9071907450791086908e30a2b0ac10ac3309330973099309d313331353137313b324b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6737 r) rfl
  let h6 := neg h (eq6601 r) rfl
  let h7 := neg h (eq6599 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 1 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_1_8_us r 3 h13)
    (cut0_6_8_us r 1 h9)
    (cut0_8_z_6s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_1_z_us r 0 3 h23)
    (cut3_6_z_us r 0 1 h16)
    (cut3_8_z_6s r 0 h5)
    (cut1_0_z_8s r 3 h11)
    (cut1_3_z_us r 3 0 h20)
    (cut1_6_z_us r 3 1 h17)
    (cut1_8_z_6s r 3 h7)
    (cut6_0_z_8s r 1 h6)
    (cut6_3_z_us r 1 0 h19)
    (cut6_1_z_us r 1 3 h22)
    (cut6_8_z_us r 1 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h18)
    (cut8_1_z_us r 6 3 h21)
    (cut8_6_z_us r 6 1 h15)

theorem seed23306 (r : Model) : Yes (asgn r) (seeds 23306) :=
  moveClause r 23306 (sparseMask 0x5b01c00245029902d4043f04af04ea07190745079e090109610a2b0ac10ac3309f30a330a530a9313d313f31413145324d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6738 r) rfl
  let h6 := neg h (eq6606 r) rfl
  let h7 := neg h (eq6604 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 1 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_1_9_us r 3 h13)
    (cut0_6_9_us r 1 h9)
    (cut0_9_z_6s r 9 h8)
    (cut3_0_z_9s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_6_z_us r 0 1 h15)
    (cut3_9_z_6s r 0 h5)
    (cut1_0_z_9s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_6_z_us r 3 1 h16)
    (cut1_9_z_6s r 3 h7)
    (cut6_0_z_9s r 1 h6)
    (cut6_3_z_us r 1 0 h17)
    (cut6_1_z_us r 1 3 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_3_z_up r 6 0 h23)
    (cut9_1_z_up r 6 3 h22)
    (cut9_6_z_up r 6 1 h24)

theorem seed23307 (r : Model) : Yes (asgn r) (seeds 23307) :=
  moveClause r 23307 (sparseMask 0x6502450299043f04af07190745097509c70a2b0ac10ac330ab30af30b130b531473149314b314f324f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6739 r) rfl
  let h6 := neg h (eq6611 r) rfl
  let h7 := neg h (eq6609 r) rfl
  let h8 := neg h (eq6608 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 3 1 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_1_10_us r 3 h13)
    (cut0_6_10_us r 1 h9)
    (cut0_10_z_6s r 10 h8)
    (cut3_0_z_10s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_6_z_us r 0 1 h15)
    (cut3_10_z_6s r 0 h5)
    (cut1_0_z_10s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_6_z_us r 3 1 h16)
    (cut1_10_z_6s r 3 h7)
    (cut6_0_z_10s r 1 h6)
    (cut6_3_z_us r 1 0 h17)
    (cut6_1_z_us r 1 3 h19)
    (cut6_10_z_us r 1 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)

theorem seed23308 (r : Model) : Yes (asgn r) (seeds 23308) :=
  moveClause r 23308 (sparseMask 0x33018f024502af043f04c5060f06af07df0807082d0a370ac10ac3306f30733075307930e930eb30f1316131653259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 1 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_1_5_us r 3 h15)
    (cut0_7_5_us r 1 h10)
    (cut0_5_z_7s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_1_z_us r 0 3 h23)
    (cut3_7_z_us r 0 1 h17)
    (cut3_5_z_7s r 0 h6)
    (cut1_0_z_5s r 3 h13)
    (cut1_3_z_us r 3 0 h21)
    (cut1_7_z_us r 3 1 h18)
    (cut1_5_z_7s r 3 h8)
    (cut7_0_z_us r 1 5 h24)
    (cut7_3_z_us r 1 0 h20)
    (cut7_1_z_us r 1 3 h22)
    (cut7_5_z_us r 1 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_3_7_us r 0 h5)
    (cut5_1_7_us r 3 h7)
    (cut5_7_z_us r 7 1 h16)

theorem seed23309 (r : Model) : Yes (asgn r) (seeds 23309) :=
  moveClause r 23309 (sparseMask 0x5101ab024502af02c3043f04c504d907df0807084b086d08ef0a370ac10ac3309330973099309d31713173317531793261) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6748 r) rfl
  let h6 := neg h (eq6632 r) rfl
  let h7 := neg h (eq6630 r) rfl
  let h8 := neg h (eq6629 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 1 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_1_8_us r 3 h13)
    (cut0_7_8_us r 1 h9)
    (cut0_8_z_7s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_1_z_us r 0 3 h23)
    (cut3_7_z_us r 0 1 h16)
    (cut3_8_z_7s r 0 h5)
    (cut1_0_z_8s r 3 h11)
    (cut1_3_z_us r 3 0 h20)
    (cut1_7_z_us r 3 1 h17)
    (cut1_8_z_7s r 3 h7)
    (cut7_0_z_8s r 1 h6)
    (cut7_3_z_us r 1 0 h19)
    (cut7_1_z_us r 1 3 h22)
    (cut7_8_z_us r 1 7 h14)
    (cut8_0_z_us r 7 8 h24)
    (cut8_3_z_us r 7 0 h18)
    (cut8_1_z_us r 7 3 h21)
    (cut8_7_z_us r 7 1 h15)

theorem seed23310 (r : Model) : Yes (asgn r) (seeds 23310) :=
  moveClause r 23310 (sparseMask 0x5b01c0024502af02d4043f04c504ea07df08070856090509690a370ac10ac3309f30a330a530a9317b317d317f31833263) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6749 r) rfl
  let h6 := neg h (eq6637 r) rfl
  let h7 := neg h (eq6635 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 3 1 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_1_9_us r 3 h13)
    (cut0_7_9_us r 1 h9)
    (cut0_9_z_7s r 9 h8)
    (cut3_0_z_9s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_7_z_us r 0 1 h15)
    (cut3_9_z_7s r 0 h5)
    (cut1_0_z_9s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_7_z_us r 3 1 h16)
    (cut1_9_z_7s r 3 h7)
    (cut7_0_z_9s r 1 h6)
    (cut7_3_z_us r 1 0 h17)
    (cut7_1_z_us r 1 3 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_3_z_up r 7 0 h23)
    (cut9_1_z_up r 7 3 h22)
    (cut9_7_z_up r 7 1 h24)

theorem seed23311 (r : Model) : Yes (asgn r) (seeds 23311) :=
  moveClause r 23311 (sparseMask 0x65024502af043f04c507df0807097909cd0a370ac10ac330ab30af30b130b5318531873189318d3265) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6750 r) rfl
  let h6 := neg h (eq6642 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 3 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_1_10_us r 3 h13)
    (cut0_7_10_us r 1 h9)
    (cut0_10_z_7s r 10 h8)
    (cut3_0_z_10s r 0 h10)
    (cut3_1_z_us r 0 3 h20)
    (cut3_7_z_us r 0 1 h15)
    (cut3_10_z_7s r 0 h5)
    (cut1_0_z_10s r 3 h11)
    (cut1_3_z_us r 3 0 h18)
    (cut1_7_z_us r 3 1 h16)
    (cut1_10_z_7s r 3 h7)
    (cut7_0_z_10s r 1 h6)
    (cut7_3_z_us r 1 0 h17)
    (cut7_1_z_us r 1 3 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)

theorem seed23312 (r : Model) : Yes (asgn r) (seeds 23312) :=
  moveClause r 23312 (sparseMask 0x3301ab024502c3043f04d9061506c1088f08b308d50a410ac10ac3306f30733075307930f330f530fb319f31a3326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 1 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_1_5_us r 3 h15)
    (cut0_8_5_us r 1 h10)
    (cut0_5_z_8s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_1_z_us r 0 3 h23)
    (cut3_8_z_us r 0 1 h17)
    (cut3_5_z_8s r 0 h6)
    (cut1_0_z_5s r 3 h13)
    (cut1_3_z_us r 3 0 h21)
    (cut1_8_z_us r 3 1 h18)
    (cut1_5_z_8s r 3 h8)
    (cut8_0_z_us r 1 5 h24)
    (cut8_3_z_us r 1 0 h20)
    (cut8_1_z_us r 1 3 h22)
    (cut8_5_z_us r 1 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_3_8_us r 0 h5)
    (cut5_1_8_us r 3 h7)
    (cut5_8_z_us r 8 1 h16)

theorem seed23313 (r : Model) : Yes (asgn r) (seeds 23313) :=
  moveClause r 23313 (sparseMask 0x3d01ab024502c3043f04d906f30791088f08b308e30a410ac10ac3307b307f3081308531333135313b31a731ab32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 1 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h14)
    (cut0_1_6_us r 3 h15)
    (cut0_8_6_us r 1 h10)
    (cut0_6_z_8s r 6 h11)
    (cut3_0_z_6s r 0 h12)
    (cut3_1_z_us r 0 3 h23)
    (cut3_8_z_us r 0 1 h17)
    (cut3_6_z_8s r 0 h6)
    (cut1_0_z_6s r 3 h13)
    (cut1_3_z_us r 3 0 h21)
    (cut1_8_z_us r 3 1 h18)
    (cut1_6_z_8s r 3 h8)
    (cut8_0_z_us r 1 6 h24)
    (cut8_3_z_us r 1 0 h20)
    (cut8_1_z_us r 1 3 h22)
    (cut8_6_z_us r 1 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_3_8_us r 0 h5)
    (cut6_1_8_us r 3 h7)
    (cut6_8_z_us r 8 1 h16)

theorem seed23314 (r : Model) : Yes (asgn r) (seeds 23314) :=
  moveClause r 23314 (sparseMask 0x5b01aa01c0024502c302d4043f04d904ea088f08b308f60909096e0a410ac10ac3309f30a330a530a931b731b931bb327b) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6761 r) rfl
  let h6 := neg h (eq6665 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 1 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h11)
    (cut0_1_9_us r 3 h12)
    (cut0_8_9_us r 1 h8)
    (cut0_9_z_8s r 9 h7)
    (cut3_0_z_9s r 0 h9)
    (cut3_1_z_us r 0 3 h18)
    (cut3_8_z_us r 0 1 h13)
    (cut3_9_z_8s r 0 h5)
    (cut1_0_z_9s r 3 h10)
    (cut1_3_z_us r 3 0 h16)
    (cut1_8_z_us r 3 1 h14)
    (cut1_9_z_8s r 3 h6)
    (cut8_0_z_9p r 1 h19)
    (cut8_3_z_us r 1 0 h15)
    (cut8_1_z_us r 1 3 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_3_z_up r 8 0 h22)
    (cut9_1_z_up r 8 3 h21)
    (cut9_8_z_up r 8 1 h23)

theorem seed23315 (r : Model) : Yes (asgn r) (seeds 23315) :=
  moveClause r 23315 (sparseMask 0x6501a6024502c3043f04d9088f08b3097d09d00a410ac10ac330ab30af30b130b531bf31c131c3327d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6762 r) rfl
  let h6 := neg h (eq6669 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 1 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h11)
    (cut0_1_10_us r 3 h12)
    (cut0_8_10_us r 1 h8)
    (cut0_10_z_8s r 10 h7)
    (cut3_0_z_10s r 0 h9)
    (cut3_1_z_us r 0 3 h18)
    (cut3_8_z_us r 0 1 h13)
    (cut3_10_z_8s r 0 h5)
    (cut1_0_z_10s r 3 h10)
    (cut1_3_z_us r 3 0 h16)
    (cut1_8_z_us r 3 1 h14)
    (cut1_10_z_8s r 3 h6)
    (cut8_0_z_10p r 1 h19)
    (cut8_3_z_us r 1 0 h15)
    (cut8_1_z_us r 1 3 h17)
    (cut8_10_z_up r 1 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)

theorem seed23316 (r : Model) : Yes (asgn r) (seeds 23316) :=
  moveClause r 23316 (sparseMask 0x3301c0024502d4043f04ea061b06d00921093d09570a490ac10ac3306f30733075307930fd30ff310531d731db32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 1 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_1_5_us r 3 h15)
    (cut0_9_5_us r 1 h10)
    (cut0_5_z_9s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_1_z_us r 0 3 h20)
    (cut3_9_z_us r 0 1 h17)
    (cut3_5_z_9s r 0 h6)
    (cut1_0_z_5s r 3 h13)
    (cut1_3_z_us r 3 0 h19)
    (cut1_9_z_us r 3 1 h18)
    (cut1_5_z_9s r 3 h8)
    (cut9_0_z_up r 1 5 h21)
    (cut9_3_z_up r 1 0 h23)
    (cut9_1_z_up r 1 3 h22)
    (cut9_5_z_up r 1 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_3_9_us r 0 h5)
    (cut5_1_9_us r 3 h7)
    (cut5_9_z_us r 9 1 h16)

theorem seed23317 (r : Model) : Yes (asgn r) (seeds 23317) :=
  moveClause r 23317 (sparseMask 0x3d01c0024502d4043f04ea06f9079e0921093d09610a490ac10ac3307b307f30813085313d313f314531df31e3328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 1 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h14)
    (cut0_1_6_us r 3 h15)
    (cut0_9_6_us r 1 h10)
    (cut0_6_z_9s r 6 h11)
    (cut3_0_z_6s r 0 h12)
    (cut3_1_z_us r 0 3 h20)
    (cut3_9_z_us r 0 1 h17)
    (cut3_6_z_9s r 0 h6)
    (cut1_0_z_6s r 3 h13)
    (cut1_3_z_us r 3 0 h19)
    (cut1_9_z_us r 3 1 h18)
    (cut1_6_z_9s r 3 h8)
    (cut9_0_z_up r 1 6 h21)
    (cut9_3_z_up r 1 0 h23)
    (cut9_1_z_up r 1 3 h22)
    (cut9_6_z_up r 1 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_3_9_us r 0 h5)
    (cut6_1_9_us r 3 h7)
    (cut6_9_z_us r 9 1 h16)

theorem seed23318 (r : Model) : Yes (asgn r) (seeds 23318) :=
  moveClause r 23318 (sparseMask 0x65024502d4043f04ea0921093d09810a490ac10ac330ab30af30b130b531f331f531f73295) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6774 r) rfl
  let h6 := neg h (eq6695 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 3 1 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h11)
    (cut0_1_10_us r 3 h12)
    (cut0_9_10_us r 1 h8)
    (cut0_10_z_9s r 10 h7)
    (cut3_0_z_10s r 0 h9)
    (cut3_1_z_us r 0 3 h16)
    (cut3_9_z_us r 0 1 h13)
    (cut3_10_z_9s r 0 h5)
    (cut1_0_z_10s r 3 h10)
    (cut1_3_z_us r 3 0 h15)
    (cut1_9_z_us r 3 1 h14)
    (cut1_10_z_9s r 3 h6)
    (cut9_0_z_10p r 1)
    (cut9_3_z_up r 1 0 h18)
    (cut9_1_z_up r 1 3 h17)
    (cut9_10_z_up r 1 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_1_z_up r 9 3)
    (cut10_9_z_up r 9 1)

theorem seed23319 (r : Model) : Yes (asgn r) (seeds 23319) :=
  moveClause r 23319 (sparseMask 0x330245043f0621099109a909bf0a4d0ac10ac3306f30733075307931073109310f320b320f329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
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
  fiveTest r.q 0 3 1 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_1_5_us r 3 h15)
    (cut0_10_5_us r 1 h10)
    (cut0_5_z_10s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_1_z_us r 0 3 h20)
    (cut3_10_z_us r 0 1 h17)
    (cut3_5_z_10s r 0 h6)
    (cut1_0_z_5s r 3 h13)
    (cut1_3_z_us r 3 0 h19)
    (cut1_10_z_us r 3 1 h18)
    (cut1_5_z_10s r 3 h8)
    (cut10_0_z_up r 1 5)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut5_0_10_us r 5 h9)
    (cut5_3_10_us r 0 h5)
    (cut5_1_10_us r 3 h7)
    (cut5_10_z_us r 10 1 h16)

theorem seed23320 (r : Model) : Yes (asgn r) (seeds 23320) :=
  moveClause r 23320 (sparseMask 0x3d0245043f06ff099109a909c70a4d0ac10ac3307b307f3081308531473149314f3213321732a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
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
  fiveTest r.q 0 3 1 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h14)
    (cut0_1_6_us r 3 h15)
    (cut0_10_6_us r 1 h10)
    (cut0_6_z_10s r 6 h11)
    (cut3_0_z_6s r 0 h12)
    (cut3_1_z_us r 0 3 h20)
    (cut3_10_z_us r 0 1 h17)
    (cut3_6_z_10s r 0 h6)
    (cut1_0_z_6s r 3 h13)
    (cut1_3_z_us r 3 0 h19)
    (cut1_10_z_us r 3 1 h18)
    (cut1_6_z_10s r 3 h8)
    (cut10_0_z_up r 1 6)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut6_0_10_us r 6 h9)
    (cut6_3_10_us r 0 h5)
    (cut6_1_10_us r 3 h7)
    (cut6_10_z_us r 10 1 h16)

theorem seed23321 (r : Model) : Yes (asgn r) (seeds 23321) :=
  moveClause r 23321 (sparseMask 0x5101ab0353038f03d1045b049704d90655066d06c1086508d50a8b0ac10ad130953097309b309d30f330f530f930fb3237) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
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
  fiveTest r.q 0 3 2 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_2_8_us r 3 h13)
    (cut0_5_8_us r 2 h9)
    (cut0_8_z_5s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_2_z_us r 0 3 h23)
    (cut3_5_z_us r 0 2 h16)
    (cut3_8_z_5s r 0 h5)
    (cut2_0_z_8s r 3 h11)
    (cut2_3_z_us r 3 0 h20)
    (cut2_5_z_us r 3 2 h17)
    (cut2_8_z_5s r 3 h7)
    (cut5_0_z_8s r 2 h6)
    (cut5_3_z_us r 2 0 h19)
    (cut5_2_z_us r 2 3 h22)
    (cut5_8_z_us r 2 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_3_z_us r 5 0 h18)
    (cut8_2_z_us r 5 3 h21)
    (cut8_5_z_us r 5 2 h15)

theorem seed23322 (r : Model) : Yes (asgn r) (seeds 23322) :=
  moveClause r 23322 (sparseMask 0x5b01c00353038f03e2045b049704ea0655066d06d008fd09570a8b0ac10ad130a130a330a730a930fd30ff310331053239) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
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
  fiveTest r.q 0 3 2 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_2_9_us r 3 h13)
    (cut0_5_9_us r 2 h9)
    (cut0_9_z_5s r 9 h8)
    (cut3_0_z_9s r 0 h10)
    (cut3_2_z_us r 0 3 h20)
    (cut3_5_z_us r 0 2 h15)
    (cut3_9_z_5s r 0 h5)
    (cut2_0_z_9s r 3 h11)
    (cut2_3_z_us r 3 0 h18)
    (cut2_5_z_us r 3 2 h16)
    (cut2_9_z_5s r 3 h7)
    (cut5_0_z_9s r 2 h6)
    (cut5_3_z_us r 2 0 h17)
    (cut5_2_z_us r 2 3 h19)
    (cut5_9_z_us r 2 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_3_z_up r 5 0 h23)
    (cut9_2_z_up r 5 3 h22)
    (cut9_5_z_up r 5 2 h24)

theorem seed23323 (r : Model) : Yes (asgn r) (seeds 23323) :=
  moveClause r 23323 (sparseMask 0x5101ab035303a703d1045b04af04d9072f07450791086908e30a970ac10ad130953097309b309d313331353139313b324b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6737 r) rfl
  let h6 := neg h (eq6601 r) rfl
  let h7 := neg h (eq6600 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 2 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_2_8_us r 3 h13)
    (cut0_6_8_us r 2 h9)
    (cut0_8_z_6s r 8 h8)
    (cut3_0_z_8s r 0 h10)
    (cut3_2_z_us r 0 3 h23)
    (cut3_6_z_us r 0 2 h16)
    (cut3_8_z_6s r 0 h5)
    (cut2_0_z_8s r 3 h11)
    (cut2_3_z_us r 3 0 h20)
    (cut2_6_z_us r 3 2 h17)
    (cut2_8_z_6s r 3 h7)
    (cut6_0_z_8s r 2 h6)
    (cut6_3_z_us r 2 0 h19)
    (cut6_2_z_us r 2 3 h22)
    (cut6_8_z_us r 2 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h18)
    (cut8_2_z_us r 6 3 h21)
    (cut8_6_z_us r 6 2 h15)

theorem seed23324 (r : Model) : Yes (asgn r) (seeds 23324) :=
  moveClause r 23324 (sparseMask 0x33018f035303bd045b04c5060f06af07f30807082d0aa10ac10ad1307130733077307930e930eb30f1316331673259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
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
  fiveTest r.q 0 3 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_2_5_us r 3 h15)
    (cut0_7_5_us r 2 h10)
    (cut0_5_z_7s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_2_z_us r 0 3 h23)
    (cut3_7_z_us r 0 2 h17)
    (cut3_5_z_7s r 0 h6)
    (cut2_0_z_5s r 3 h13)
    (cut2_3_z_us r 3 0 h21)
    (cut2_7_z_us r 3 2 h18)
    (cut2_5_z_7s r 3 h8)
    (cut7_0_z_us r 2 5 h24)
    (cut7_3_z_us r 2 0 h20)
    (cut7_2_z_us r 2 3 h22)
    (cut7_5_z_us r 2 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_3_7_us r 0 h5)
    (cut5_2_7_us r 3 h7)
    (cut5_7_z_us r 7 2 h16)

theorem seed23325 (r : Model) : Yes (asgn r) (seeds 23325) :=
  moveClause r 23325 (sparseMask 0x3d018f035303bd045b04c506ed078107f30807083d0aa10ac10ad1307d307f308330853129312b3131316b316f325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6509 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 2 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h14)
    (cut0_2_6_us r 3 h15)
    (cut0_7_6_us r 2 h10)
    (cut0_6_z_7s r 6 h11)
    (cut3_0_z_6s r 0 h12)
    (cut3_2_z_us r 0 3 h23)
    (cut3_7_z_us r 0 2 h17)
    (cut3_6_z_7s r 0 h6)
    (cut2_0_z_6s r 3 h13)
    (cut2_3_z_us r 3 0 h21)
    (cut2_7_z_us r 3 2 h18)
    (cut2_6_z_7s r 3 h8)
    (cut7_0_z_us r 2 6 h24)
    (cut7_3_z_us r 2 0 h20)
    (cut7_2_z_us r 2 3 h22)
    (cut7_6_z_us r 2 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_3_7_us r 0 h5)
    (cut6_2_7_us r 3 h7)
    (cut6_7_z_us r 7 2 h16)

theorem seed23326 (r : Model) : Yes (asgn r) (seeds 23326) :=
  moveClause r 23326 (sparseMask 0x4701ab035303d1045b04d907bb084b08a108b308ef0aa90ac10ad13089308b308f309131713173317931b131b532773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6515 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 2 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h14)
    (cut0_2_7_us r 3 h15)
    (cut0_8_7_us r 2 h10)
    (cut0_7_z_8s r 7 h11)
    (cut3_0_z_7s r 0 h12)
    (cut3_2_z_us r 0 3 h23)
    (cut3_8_z_us r 0 2 h17)
    (cut3_7_z_8s r 0 h6)
    (cut2_0_z_7s r 3 h13)
    (cut2_3_z_us r 3 0 h21)
    (cut2_8_z_us r 3 2 h18)
    (cut2_7_z_8s r 3 h8)
    (cut8_0_z_us r 2 7 h24)
    (cut8_3_z_us r 2 0 h20)
    (cut8_2_z_us r 2 3 h22)
    (cut8_7_z_us r 2 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_3_8_us r 0 h5)
    (cut7_2_8_us r 3 h7)
    (cut7_8_z_us r 8 2 h16)

theorem seed23327 (r : Model) : Yes (asgn r) (seeds 23327) :=
  moveClause r 23327 (sparseMask 0xa300dd01c00315035303e20423045b04ea052105ec0913092f093d094b09fd0aaf0ac10ad130c730c931d131d532833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq658 r) rfl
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
  fiveTest r.q 0 3 2 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h16)
    (cut0_2_z_us r 4 3 h18)
    (cut0_9_z_us r 4 2 h14)
    (cut0_4_z_9s r 4 h10)
    (cut3_0_z_us r 0 4 h19)
    (cut3_2_z_us r 0 3 h17)
    (cut3_9_z_us r 0 2 h12)
    (cut3_4_z_9s r 0 h6)
    (cut2_0_z_us r 3 4 h20)
    (cut2_3_z_us r 3 0 h15)
    (cut2_9_z_us r 3 2 h13)
    (cut2_4_z_9s r 3 h8)
    (cut9_0_z_up r 2 4 h21)
    (cut9_3_z_up r 2 0 h23)
    (cut9_2_z_up r 2 3 h22)
    (cut9_4_z_up r 2 9 h24)
    (cut4_0_9_us r 4 h9)
    (cut4_3_9_us r 0 h5)
    (cut4_2_9_us r 3 h7)
    (cut4_9_z_us r 9 2 h11)

theorem seed23328 (r : Model) : Yes (asgn r) (seeds 23328) :=
  moveClause r 23328 (sparseMask 0x5101aa01c0035303d003e2045b04d804ea087308f6092f093d096e0aaf0ac10ad130953097309b309d31b731b931f13293) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 2 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h11)
    (cut0_2_8_us r 3 h12)
    (cut0_9_8_us r 2 h7)
    (cut0_8_z_9s r 8 h8)
    (cut3_0_z_8s r 0 h9)
    (cut3_2_z_us r 0 3 h16)
    (cut3_9_z_us r 0 2 h13)
    (cut3_8_z_9s r 0 h5)
    (cut2_0_z_8s r 3 h10)
    (cut2_3_z_us r 3 0 h15)
    (cut2_9_z_us r 3 2 h14)
    (cut2_8_z_9s r 3 h6)
    (cut9_0_z_up r 2 8 h18)
    (cut9_3_z_up r 2 0 h22)
    (cut9_2_z_up r 2 3 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_3_9_up r 0 h21)
    (cut8_2_9_up r 3 h19)
    (cut8_9_z_up r 9 2 h24)

theorem seed23329 (r : Model) : Yes (asgn r) (seeds 23329) :=
  moveClause r 23329 (sparseMask 0xa300dd031503530423045b05270985099d09a909b509fd0ab30ac10ad130cb30cd32053209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 3 2 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 4 0 h16)
    (cut0_2_z_us r 4 3 h18)
    (cut0_10_z_us r 4 2 h14)
    (cut0_4_z_10s r 4 h10)
    (cut3_0_z_us r 0 4 h19)
    (cut3_2_z_us r 0 3 h17)
    (cut3_10_z_us r 0 2 h12)
    (cut3_4_z_10s r 0 h6)
    (cut2_0_z_us r 3 4 h20)
    (cut2_3_z_us r 3 0 h15)
    (cut2_10_z_us r 3 2 h13)
    (cut2_4_z_10s r 3 h8)
    (cut10_0_z_up r 2 4)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut4_0_10_us r 4 h9)
    (cut4_3_10_us r 0 h5)
    (cut4_2_10_us r 3 h7)
    (cut4_10_z_us r 10 2 h11)

theorem seed23330 (r : Model) : Yes (asgn r) (seeds 23330) :=
  moveClause r 23330 (sparseMask 0x330353045b0621099d09a909bf0ab30ac10ad1307130733077307931073109310f320d3211329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 3 2 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h14)
    (cut0_2_5_us r 3 h15)
    (cut0_10_5_us r 2 h10)
    (cut0_5_z_10s r 5 h11)
    (cut3_0_z_5s r 0 h12)
    (cut3_2_z_us r 0 3 h20)
    (cut3_10_z_us r 0 2 h17)
    (cut3_5_z_10s r 0 h6)
    (cut2_0_z_5s r 3 h13)
    (cut2_3_z_us r 3 0 h19)
    (cut2_10_z_us r 3 2 h18)
    (cut2_5_z_10s r 3 h8)
    (cut10_0_z_up r 2 5)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut5_0_10_us r 5 h9)
    (cut5_3_10_us r 0 h5)
    (cut5_2_10_us r 3 h7)
    (cut5_10_z_us r 10 2 h16)

theorem seed23331 (r : Model) : Yes (asgn r) (seeds 23331) :=
  moveClause r 23331 (sparseMask 0x470353045b07c7099d09a909cd0ab30ac10ad13089308b308f309131853187318d321d322132a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6515 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 0 3 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h14)
    (cut0_2_7_us r 3 h15)
    (cut0_10_7_us r 2 h10)
    (cut0_7_z_10s r 7 h11)
    (cut3_0_z_7s r 0 h12)
    (cut3_2_z_us r 0 3 h20)
    (cut3_10_z_us r 0 2 h17)
    (cut3_7_z_10s r 0 h6)
    (cut2_0_z_7s r 3 h13)
    (cut2_3_z_us r 3 0 h19)
    (cut2_10_z_us r 3 2 h18)
    (cut2_7_z_10s r 3 h8)
    (cut10_0_z_up r 2 7)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut7_0_10_us r 7 h9)
    (cut7_3_10_us r 0 h5)
    (cut7_2_10_us r 3 h7)
    (cut7_10_z_us r 10 2 h16)

theorem seed23332 (r : Model) : Yes (asgn r) (seeds 23332) :=
  moveClause r 23332 (sparseMask 0x5101a6035303ce045b04d60879099d09a909d00ab30ac10ad130953097309b309d31bf31c1322532ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h11)
    (cut0_2_8_us r 3 h12)
    (cut0_10_8_us r 2 h7)
    (cut0_8_z_10s r 8 h8)
    (cut3_0_z_8s r 0 h9)
    (cut3_2_z_us r 0 3 h16)
    (cut3_10_z_us r 0 2 h13)
    (cut3_8_z_10s r 0 h5)
    (cut2_0_z_8s r 3 h10)
    (cut2_3_z_us r 3 0 h15)
    (cut2_10_z_us r 3 2 h14)
    (cut2_8_z_10s r 3 h6)
    (cut10_0_z_up r 2 8)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut8_0_10_up r 8 h17)
    (cut8_3_10_up r 0 h19)
    (cut8_2_10_up r 3 h18)
    (cut8_10_z_up r 10 2 h20)

theorem seed23333 (r : Model) : Yes (asgn r) (seeds 23333) :=
  moveClause r 23333 (sparseMask 0x5b0353045b090f099d09a90ab30ac10ad130a130a330a730a931f331f5322932ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  fiveTest r.q 0 3 2 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_9_us r 0 h11)
    (cut0_2_9_us r 3 h12)
    (cut0_10_9_us r 2 h7)
    (cut0_9_z_10s r 9 h8)
    (cut3_0_z_9s r 0 h9)
    (cut3_2_z_us r 0 3 h16)
    (cut3_10_z_us r 0 2 h13)
    (cut3_9_z_10s r 0 h5)
    (cut2_0_z_9s r 3 h10)
    (cut2_3_z_us r 3 0 h15)
    (cut2_10_z_us r 3 2 h14)
    (cut2_9_z_10s r 3 h6)
    (cut10_0_z_up r 2 9)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)

theorem seed23334 (r : Model) : Yes (asgn r) (seeds 23334) :=
  moveClause r 23334 (sparseMask 0xdd0117014501df02810423047d0497052b057f05990625063d066d06850a4f0ac10adf0b4d306f307530cf30d330d730db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6553 r) rfl
  let h6 := neg h (eq6551 r) rfl
  let h7 := neg h (eq6549 r) rfl
  let h8 := neg h (eq6547 r) rfl
  let h9 := neg h (eq6502 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 4 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 1 0 h20)
    (cut0_4_z_us r 1 3 h17)
    (cut0_5_z_us r 1 4 h14)
    (cut0_1_z_5s r 1 h10)
    (cut3_0_z_us r 0 1 h24)
    (cut3_4_z_us r 0 3 h16)
    (cut3_5_z_us r 0 4 h12)
    (cut3_1_z_5s r 0 h7)
    (cut4_0_z_us r 3 1 h23)
    (cut4_3_z_us r 3 0 h19)
    (cut4_5_z_us r 3 4 h11)
    (cut4_1_z_5s r 3 h5)
    (cut5_0_z_us r 4 1 h22)
    (cut5_3_z_us r 4 0 h18)
    (cut5_4_z_us r 4 3 h15)
    (cut5_1_z_us r 4 5 h21)
    (cut1_0_5_us r 1 h9)
    (cut1_3_5_us r 0 h8)
    (cut1_4_5_us r 3 h6)
    (cut1_5_z_us r 5 4 h13)

theorem seed23335 (r : Model) : Yes (asgn r) (seeds 23335) :=
  moveClause r 23335 (sparseMask 0x3d016d047d049704af057f059905b1066d0685069b06e7076f0ac10adf0b4d307f308530bb30bd30df30e130e7323332af) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6725 r) rfl
  let h7 := neg h (eq6559 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 4 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_6_us r 0 h13)
    (cut0_4_6_us r 3 h11)
    (cut0_5_6_us r 4 h9)
    (cut0_6_z_5s r 6 h8)
    (cut3_0_z_6s r 0 h12)
    (cut3_4_z_us r 0 3 h20)
    (cut3_5_z_us r 0 4 h17)
    (cut3_6_z_5s r 0 h6)
    (cut4_0_z_6s r 3 h10)
    (cut4_3_z_us r 3 0 h23)
    (cut4_5_z_us r 3 4 h16)
    (cut4_6_z_5s r 3 h5)
    (cut5_0_z_6s r 4 h7)
    (cut5_3_z_us r 4 0 h22)
    (cut5_4_z_us r 4 3 h19)
    (cut5_6_z_us r 4 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_3_z_us r 5 0 h21)
    (cut6_4_z_us r 5 3 h18)
    (cut6_5_z_us r 5 4 h15)

theorem seed23336 (r : Model) : Yes (asgn r) (seeds 23336) :=
  moveClause r 23336 (sparseMask 0x47018f047d049704c5057f059905c7066d068506af07b1082d0ac10adf0b4d308b309130bf30c130e930eb30f1323532b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6726 r) rfl
  let h7 := neg h (eq6564 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h13)
    (cut0_4_7_us r 3 h11)
    (cut0_5_7_us r 4 h9)
    (cut0_7_z_5s r 7 h8)
    (cut3_0_z_7s r 0 h12)
    (cut3_4_z_us r 0 3 h20)
    (cut3_5_z_us r 0 4 h17)
    (cut3_7_z_5s r 0 h6)
    (cut4_0_z_7s r 3 h10)
    (cut4_3_z_us r 3 0 h23)
    (cut4_5_z_us r 3 4 h16)
    (cut4_7_z_5s r 3 h5)
    (cut5_0_z_7s r 4 h7)
    (cut5_3_z_us r 4 0 h22)
    (cut5_4_z_us r 4 3 h19)
    (cut5_7_z_us r 4 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_3_z_us r 5 0 h21)
    (cut7_4_z_us r 5 3 h18)
    (cut7_5_z_us r 5 4 h15)

theorem seed23337 (r : Model) : Yes (asgn r) (seeds 23337) :=
  moveClause r 23337 (sparseMask 0x5101ab047d049704d9057f059905db066d068506c1086508d50ac10adf0b4d3097309d30c330c530f330f530fb323732b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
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
  fiveTest r.q 0 3 4 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h13)
    (cut0_4_8_us r 3 h11)
    (cut0_5_8_us r 4 h9)
    (cut0_8_z_5s r 8 h8)
    (cut3_0_z_8s r 0 h12)
    (cut3_4_z_us r 0 3 h20)
    (cut3_5_z_us r 0 4 h17)
    (cut3_8_z_5s r 0 h6)
    (cut4_0_z_8s r 3 h10)
    (cut4_3_z_us r 3 0 h23)
    (cut4_5_z_us r 3 4 h16)
    (cut4_8_z_5s r 3 h5)
    (cut5_0_z_8s r 4 h7)
    (cut5_3_z_us r 4 0 h22)
    (cut5_4_z_us r 4 3 h19)
    (cut5_8_z_us r 4 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_3_z_us r 5 0 h21)
    (cut8_4_z_us r 5 3 h18)
    (cut8_5_z_us r 5 4 h15)

theorem seed23338 (r : Model) : Yes (asgn r) (seeds 23338) :=
  moveClause r 23338 (sparseMask 0xdd0117016d02f903a70423047d04af052b057f05b10703072f0745075b09d10ac10adf0b59307d308331133117311b311f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6587 r) rfl
  let h6 := neg h (eq6585 r) rfl
  let h7 := neg h (eq6583 r) rfl
  let h8 := neg h (eq6581 r) rfl
  let h9 := neg h (eq6509 r) rfl
  let h10 := neg h (eq6506 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_4_z_us r 2 3 h17)
    (cut0_6_z_us r 2 4 h14)
    (cut0_2_z_6s r 2 h10)
    (cut3_0_z_us r 0 2 h24)
    (cut3_4_z_us r 0 3 h16)
    (cut3_6_z_us r 0 4 h12)
    (cut3_2_z_6s r 0 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_3_z_us r 3 0 h19)
    (cut4_6_z_us r 3 4 h11)
    (cut4_2_z_6s r 3 h5)
    (cut6_0_z_us r 4 2 h22)
    (cut6_3_z_us r 4 0 h18)
    (cut6_4_z_us r 4 3 h15)
    (cut6_2_z_us r 4 6 h21)
    (cut2_0_6_us r 2 h9)
    (cut2_3_6_us r 0 h8)
    (cut2_4_6_us r 3 h6)
    (cut2_6_z_us r 6 4 h13)

theorem seed23339 (r : Model) : Yes (asgn r) (seeds 23339) :=
  moveClause r 23339 (sparseMask 0x33016d047d04af057f05b10609069b0745075b076f0ac10adf0b593073307930b730b930df30e130e73245324732b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 3 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_4_5_us r 3 h13)
    (cut0_6_5_us r 4 h10)
    (cut0_5_z_6s r 5 h11)
    (cut3_0_z_5s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_6_z_us r 0 4 h18)
    (cut3_5_z_6s r 0 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_6_z_us r 3 4 h17)
    (cut4_5_z_6s r 3 h6)
    (cut6_0_z_us r 4 5 h24)
    (cut6_3_z_us r 4 0 h22)
    (cut6_4_z_us r 4 3 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_3_6_us r 0 h7)
    (cut5_4_6_us r 3 h5)
    (cut5_6_z_us r 6 4 h16)

theorem seed23340 (r : Model) : Yes (asgn r) (seeds 23340) :=
  moveClause r 23340 (sparseMask 0x47018f047d04af04c5057f05b105c70745075b078107b5083d0ac10adf0b59308b309130bf30c13129312b3131324932bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6736 r) rfl
  let h7 := neg h (eq6596 r) rfl
  let h8 := neg h (eq6593 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_7_us r 0 h13)
    (cut0_4_7_us r 3 h11)
    (cut0_6_7_us r 4 h9)
    (cut0_7_z_6s r 7 h8)
    (cut3_0_z_7s r 0 h12)
    (cut3_4_z_us r 0 3 h20)
    (cut3_6_z_us r 0 4 h17)
    (cut3_7_z_6s r 0 h6)
    (cut4_0_z_7s r 3 h10)
    (cut4_3_z_us r 3 0 h23)
    (cut4_6_z_us r 3 4 h16)
    (cut4_7_z_6s r 3 h5)
    (cut6_0_z_7s r 4 h7)
    (cut6_3_z_us r 4 0 h22)
    (cut6_4_z_us r 4 3 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_3_z_us r 6 0 h21)
    (cut7_4_z_us r 6 3 h18)
    (cut7_6_z_us r 6 4 h15)

theorem seed23341 (r : Model) : Yes (asgn r) (seeds 23341) :=
  moveClause r 23341 (sparseMask 0x5101ab047d04af04d9057f05b105db0745075b0791086908e30ac10adf0b593097309d30c330c531333135313b324b32bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6795 r) rfl
  let h6 := neg h (eq6737 r) rfl
  let h7 := neg h (eq6601 r) rfl
  let h8 := neg h (eq6598 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_8_us r 0 h13)
    (cut0_4_8_us r 3 h11)
    (cut0_6_8_us r 4 h9)
    (cut0_8_z_6s r 8 h8)
    (cut3_0_z_8s r 0 h12)
    (cut3_4_z_us r 0 3 h20)
    (cut3_6_z_us r 0 4 h17)
    (cut3_8_z_6s r 0 h6)
    (cut4_0_z_8s r 3 h10)
    (cut4_3_z_us r 3 0 h23)
    (cut4_6_z_us r 3 4 h16)
    (cut4_8_z_6s r 3 h5)
    (cut6_0_z_8s r 4 h7)
    (cut6_3_z_us r 4 0 h22)
    (cut6_4_z_us r 4 3 h19)
    (cut6_8_z_us r 4 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h21)
    (cut8_4_z_us r 6 3 h18)
    (cut8_6_z_us r 6 4 h15)

theorem seed23342 (r : Model) : Yes (asgn r) (seeds 23342) :=
  moveClause r 23342 (sparseMask 0xdd0117018f02ff03bd0423047d04c5052b057f05c707cb07f30807081b09d10ac10adf0b633089308f31533157315b315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6619 r) rfl
  let h6 := neg h (eq6617 r) rfl
  let h7 := neg h (eq6615 r) rfl
  let h8 := neg h (eq6613 r) rfl
  let h9 := neg h (eq6515 r) rfl
  let h10 := neg h (eq6512 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_4_z_us r 2 3 h17)
    (cut0_7_z_us r 2 4 h14)
    (cut0_2_z_7s r 2 h10)
    (cut3_0_z_us r 0 2 h24)
    (cut3_4_z_us r 0 3 h16)
    (cut3_7_z_us r 0 4 h12)
    (cut3_2_z_7s r 0 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_3_z_us r 3 0 h19)
    (cut4_7_z_us r 3 4 h11)
    (cut4_2_z_7s r 3 h5)
    (cut7_0_z_us r 4 2 h22)
    (cut7_3_z_us r 4 0 h18)
    (cut7_4_z_us r 4 3 h15)
    (cut7_2_z_us r 4 7 h21)
    (cut2_0_7_us r 2 h9)
    (cut2_3_7_us r 0 h8)
    (cut2_4_7_us r 3 h6)
    (cut2_7_z_us r 7 4 h13)

theorem seed23343 (r : Model) : Yes (asgn r) (seeds 23343) :=
  moveClause r 23343 (sparseMask 0x33018f047d04c5057f05c7060f06af0807081b082d0ac10adf0b633073307930b730b930e930eb30f13259325b32c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 3 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_4_5_us r 3 h13)
    (cut0_7_5_us r 4 h10)
    (cut0_5_z_7s r 5 h11)
    (cut3_0_z_5s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_7_z_us r 0 4 h18)
    (cut3_5_z_7s r 0 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_7_z_us r 3 4 h17)
    (cut4_5_z_7s r 3 h6)
    (cut7_0_z_us r 4 5 h24)
    (cut7_3_z_us r 4 0 h22)
    (cut7_4_z_us r 4 3 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_3_7_us r 0 h7)
    (cut5_4_7_us r 3 h5)
    (cut5_7_z_us r 7 4 h16)

theorem seed23344 (r : Model) : Yes (asgn r) (seeds 23344) :=
  moveClause r 23344 (sparseMask 0x3d018f047d04c5057f05c706ed07810807081b083d0ac10adf0b63307f308530bb30bd3129312b3131325d325f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 3 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_4_6_us r 3 h13)
    (cut0_7_6_us r 4 h10)
    (cut0_6_z_7s r 6 h11)
    (cut3_0_z_6s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_7_z_us r 0 4 h18)
    (cut3_6_z_7s r 0 h8)
    (cut4_0_z_6s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_7_z_us r 3 4 h17)
    (cut4_6_z_7s r 3 h6)
    (cut7_0_z_us r 4 6 h24)
    (cut7_3_z_us r 4 0 h22)
    (cut7_4_z_us r 4 3 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_3_7_us r 0 h7)
    (cut6_4_7_us r 3 h5)
    (cut6_7_z_us r 7 4 h16)

theorem seed23345 (r : Model) : Yes (asgn r) (seeds 23345) :=
  moveClause r 23345 (sparseMask 0x5b01c0047d04c504ea057f05c705ec0807081b0856090509690ac10adf0b6330a330a930c730c9317b317d3183326332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 3 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h13)
    (cut0_4_9_us r 3 h11)
    (cut0_7_9_us r 4 h9)
    (cut0_9_z_7s r 9 h8)
    (cut3_0_z_9s r 0 h12)
    (cut3_4_z_us r 0 3 h18)
    (cut3_7_z_us r 0 4 h16)
    (cut3_9_z_7s r 0 h6)
    (cut4_0_z_9s r 3 h10)
    (cut4_3_z_us r 3 0 h20)
    (cut4_7_z_us r 3 4 h15)
    (cut4_9_z_7s r 3 h5)
    (cut7_0_z_9s r 4 h7)
    (cut7_3_z_us r 4 0 h19)
    (cut7_4_z_us r 4 3 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_3_z_up r 7 0 h22)
    (cut9_4_z_up r 7 3 h23)
    (cut9_7_z_up r 7 4 h24)

theorem seed23346 (r : Model) : Yes (asgn r) (seeds 23346) :=
  moveClause r 23346 (sparseMask 0x65047d04c5057f05c70807081b097909cd0ac10adf0b6330af30b530cb30cd31853187318d326532d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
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
  fiveTest r.q 0 3 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h13)
    (cut0_4_10_us r 3 h11)
    (cut0_7_10_us r 4 h9)
    (cut0_10_z_7s r 10 h8)
    (cut3_0_z_10s r 0 h12)
    (cut3_4_z_us r 0 3 h18)
    (cut3_7_z_us r 0 4 h16)
    (cut3_10_z_7s r 0 h6)
    (cut4_0_z_10s r 3 h10)
    (cut4_3_z_us r 3 0 h20)
    (cut4_7_z_us r 3 4 h15)
    (cut4_10_z_7s r 3 h5)
    (cut7_0_z_10s r 4 h7)
    (cut7_3_z_us r 4 0 h19)
    (cut7_4_z_us r 4 3 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_4_z_up r 7 3)
    (cut10_7_z_up r 7 4)

theorem seed23347 (r : Model) : Yes (asgn r) (seeds 23347) :=
  moveClause r 23347 (sparseMask 0xdd011701ab030503d10423047d04d9052b057f05db087d08a108b308c509d10ac10adf0b6b3095309b319131953199319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 3 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h20)
    (cut0_4_z_us r 2 3 h17)
    (cut0_8_z_us r 2 4 h14)
    (cut0_2_z_8s r 2 h10)
    (cut3_0_z_us r 0 2 h24)
    (cut3_4_z_us r 0 3 h16)
    (cut3_8_z_us r 0 4 h12)
    (cut3_2_z_8s r 0 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_3_z_us r 3 0 h19)
    (cut4_8_z_us r 3 4 h11)
    (cut4_2_z_8s r 3 h5)
    (cut8_0_z_us r 4 2 h22)
    (cut8_3_z_us r 4 0 h18)
    (cut8_4_z_us r 4 3 h15)
    (cut8_2_z_us r 4 8 h21)
    (cut2_0_8_us r 2 h9)
    (cut2_3_8_us r 0 h8)
    (cut2_4_8_us r 3 h6)
    (cut2_8_z_us r 8 4 h13)

theorem seed23348 (r : Model) : Yes (asgn r) (seeds 23348) :=
  moveClause r 23348 (sparseMask 0x3301ab047d04d9057f05db061506c108b308c508d50ac10adf0b6b3073307930b730b930f330f530fb326f327132d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6756 r) rfl
  let h8 := neg h (eq6755 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 3 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_4_5_us r 3 h13)
    (cut0_8_5_us r 4 h10)
    (cut0_5_z_8s r 5 h11)
    (cut3_0_z_5s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_8_z_us r 0 4 h18)
    (cut3_5_z_8s r 0 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_8_z_us r 3 4 h17)
    (cut4_5_z_8s r 3 h6)
    (cut8_0_z_us r 4 5 h24)
    (cut8_3_z_us r 4 0 h22)
    (cut8_4_z_us r 4 3 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_3_8_us r 0 h7)
    (cut5_4_8_us r 3 h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed23349 (r : Model) : Yes (asgn r) (seeds 23349) :=
  moveClause r 23349 (sparseMask 0x3d01ab047d04d9057f05db06f3079108b308c508e30ac10adf0b6b307f308530bb30bd31333135313b3273327532d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 3 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_4_6_us r 3 h13)
    (cut0_8_6_us r 4 h10)
    (cut0_6_z_8s r 6 h11)
    (cut3_0_z_6s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_8_z_us r 0 4 h18)
    (cut3_6_z_8s r 0 h8)
    (cut4_0_z_6s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_8_z_us r 3 4 h17)
    (cut4_6_z_8s r 3 h6)
    (cut8_0_z_us r 4 6 h24)
    (cut8_3_z_us r 4 0 h22)
    (cut8_4_z_us r 4 3 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_3_8_us r 0 h7)
    (cut6_4_8_us r 3 h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed23350 (r : Model) : Yes (asgn r) (seeds 23350) :=
  moveClause r 23350 (sparseMask 0x4701ab047d04d9057f05db07bb084b08b308c508ef0ac10adf0b6b308b309130bf30c13171317331793277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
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
  fiveTest r.q 0 3 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_4_7_us r 3 h13)
    (cut0_8_7_us r 4 h10)
    (cut0_7_z_8s r 7 h11)
    (cut3_0_z_7s r 0 h14)
    (cut3_4_z_us r 0 3 h21)
    (cut3_8_z_us r 0 4 h18)
    (cut3_7_z_8s r 0 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_3_z_us r 3 0 h23)
    (cut4_8_z_us r 3 4 h17)
    (cut4_7_z_8s r 3 h6)
    (cut8_0_z_us r 4 7 h24)
    (cut8_3_z_us r 4 0 h22)
    (cut8_4_z_us r 4 3 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_3_8_us r 0 h7)
    (cut7_4_8_us r 3 h5)
    (cut7_8_z_us r 8 4 h16)

theorem seed23351 (r : Model) : Yes (asgn r) (seeds 23351) :=
  moveClause r 23351 (sparseMask 0x5b01aa01c0047d04d904ea057f05db05ec08b308c508f60909096e0ac10adf0b6b30a330a930c730c931b731b9327b32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 3 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_9_us r 0 h12)
    (cut0_4_9_us r 3 h10)
    (cut0_8_9_us r 4 h8)
    (cut0_9_z_8s r 9 h7)
    (cut3_0_z_9s r 0 h11)
    (cut3_4_z_us r 0 3 h16)
    (cut3_8_z_us r 0 4 h14)
    (cut3_9_z_8s r 0 h6)
    (cut4_0_z_9s r 3 h9)
    (cut4_3_z_us r 3 0 h18)
    (cut4_8_z_us r 3 4 h13)
    (cut4_9_z_8s r 3 h5)
    (cut8_0_z_9p r 4 h19)
    (cut8_3_z_us r 4 0 h17)
    (cut8_4_z_us r 4 3 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_3_z_up r 8 0 h21)
    (cut9_4_z_up r 8 3 h22)
    (cut9_8_z_up r 8 4 h23)

theorem seed23352 (r : Model) : Yes (asgn r) (seeds 23352) :=
  moveClause r 23352 (sparseMask 0x6501a6047d04d9057f05db08b308c5097d09d00ac10adf0b6b30af30b530cb30cd31bf31c1327d32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 3 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_4_10_us r 3 h10)
    (cut0_8_10_us r 4 h8)
    (cut0_10_z_8s r 10 h7)
    (cut3_0_z_10s r 0 h11)
    (cut3_4_z_us r 0 3 h16)
    (cut3_8_z_us r 0 4 h14)
    (cut3_10_z_8s r 0 h6)
    (cut4_0_z_10s r 3 h9)
    (cut4_3_z_us r 3 0 h18)
    (cut4_8_z_us r 3 4 h13)
    (cut4_10_z_8s r 3 h5)
    (cut8_0_z_10p r 4 h19)
    (cut8_3_z_us r 4 0 h17)
    (cut8_4_z_us r 4 3 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)

theorem seed23353 (r : Model) : Yes (asgn r) (seeds 23353) :=
  moveClause r 23353 (sparseMask 0xdd011701c0030b03e20423047d04ea052b057f05ec0913092f093d094b09d10ac10adf0b7130a130a731c931cd31d131d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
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
  fiveTest r.q 0 3 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_4_z_us r 2 3 h16)
    (cut0_9_z_us r 2 4 h14)
    (cut0_2_z_9s r 2 h10)
    (cut3_0_z_us r 0 2 h20)
    (cut3_4_z_us r 0 3 h15)
    (cut3_9_z_us r 0 4 h12)
    (cut3_2_z_9s r 0 h7)
    (cut4_0_z_us r 3 2 h19)
    (cut4_3_z_us r 3 0 h17)
    (cut4_9_z_us r 3 4 h11)
    (cut4_2_z_9s r 3 h5)
    (cut9_0_z_up r 4 2 h21)
    (cut9_3_z_up r 4 0 h23)
    (cut9_4_z_up r 4 3 h24)
    (cut9_2_z_up r 4 9 h22)
    (cut2_0_9_us r 2 h9)
    (cut2_3_9_us r 0 h8)
    (cut2_4_9_us r 3 h6)
    (cut2_9_z_us r 9 4 h13)

theorem seed23354 (r : Model) : Yes (asgn r) (seeds 23354) :=
  moveClause r 23354 (sparseMask 0x3301c0047d04ea057f05ec061b06d0093d094b09570ac10adf0b713073307930b730b930fd30ff31053287328932e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 3 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_5_us r 0 h15)
    (cut0_4_5_us r 3 h13)
    (cut0_9_5_us r 4 h10)
    (cut0_5_z_9s r 5 h11)
    (cut3_0_z_5s r 0 h14)
    (cut3_4_z_us r 0 3 h19)
    (cut3_9_z_us r 0 4 h18)
    (cut3_5_z_9s r 0 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_3_z_us r 3 0 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_5_z_9s r 3 h6)
    (cut9_0_z_up r 4 5 h21)
    (cut9_3_z_up r 4 0 h22)
    (cut9_4_z_up r 4 3 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_3_9_us r 0 h7)
    (cut5_4_9_us r 3 h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed23355 (r : Model) : Yes (asgn r) (seeds 23355) :=
  moveClause r 23355 (sparseMask 0x3d01c0047d04ea057f05ec06f9079e093d094b09610ac10adf0b71307f308530bb30bd313d313f3145328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 3 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_6_us r 0 h15)
    (cut0_4_6_us r 3 h13)
    (cut0_9_6_us r 4 h10)
    (cut0_6_z_9s r 6 h11)
    (cut3_0_z_6s r 0 h14)
    (cut3_4_z_us r 0 3 h19)
    (cut3_9_z_us r 0 4 h18)
    (cut3_6_z_9s r 0 h8)
    (cut4_0_z_6s r 3 h12)
    (cut4_3_z_us r 3 0 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_6_z_9s r 3 h6)
    (cut9_0_z_up r 4 6 h21)
    (cut9_3_z_up r 4 0 h22)
    (cut9_4_z_up r 4 3 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut6_0_9_us r 6 h9)
    (cut6_3_9_us r 0 h7)
    (cut6_4_9_us r 3 h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed23356 (r : Model) : Yes (asgn r) (seeds 23356) :=
  moveClause r 23356 (sparseMask 0x4701c0047d04ea057f05ec07c10856093d094b09690ac10adf0b71308b309130bf30c1317b317d3183328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 3 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_7_us r 0 h15)
    (cut0_4_7_us r 3 h13)
    (cut0_9_7_us r 4 h10)
    (cut0_7_z_9s r 7 h11)
    (cut3_0_z_7s r 0 h14)
    (cut3_4_z_us r 0 3 h19)
    (cut3_9_z_us r 0 4 h18)
    (cut3_7_z_9s r 0 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_3_z_us r 3 0 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_7_z_9s r 3 h6)
    (cut9_0_z_up r 4 7 h21)
    (cut9_3_z_up r 4 0 h22)
    (cut9_4_z_up r 4 3 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut7_0_9_us r 7 h9)
    (cut7_3_9_us r 0 h7)
    (cut7_4_9_us r 3 h5)
    (cut7_9_z_us r 9 4 h16)

theorem seed23357 (r : Model) : Yes (asgn r) (seeds 23357) :=
  moveClause r 23357 (sparseMask 0x5101aa01c0047d04d804ea057f05da05ec087308f6093d094b096e0ac10adf0b713097309d30c330c531b731b9329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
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
  fiveTest r.q 0 3 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_8_us r 0 h12)
    (cut0_4_8_us r 3 h10)
    (cut0_9_8_us r 4 h7)
    (cut0_8_z_9s r 8 h8)
    (cut3_0_z_8s r 0 h11)
    (cut3_4_z_us r 0 3 h15)
    (cut3_9_z_us r 0 4 h14)
    (cut3_8_z_9s r 0 h6)
    (cut4_0_z_8s r 3 h9)
    (cut4_3_z_us r 3 0 h16)
    (cut4_9_z_us r 3 4 h13)
    (cut4_8_z_9s r 3 h5)
    (cut9_0_z_up r 4 8 h18)
    (cut9_3_z_up r 4 0 h20)
    (cut9_4_z_up r 4 3 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_3_9_up r 0 h19)
    (cut8_4_9_up r 3 h21)
    (cut8_9_z_up r 9 4 h24)

theorem seed23358 (r : Model) : Yes (asgn r) (seeds 23358) :=
  moveClause r 23358 (sparseMask 0x65047d04ea057f05ec093d094b09810ac10adf0b7130af30b530cb30cd31f331f5329532f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 3 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_3_10_us r 0 h12)
    (cut0_4_10_us r 3 h10)
    (cut0_9_10_us r 4 h8)
    (cut0_10_z_9s r 10 h7)
    (cut3_0_z_10s r 0 h11)
    (cut3_4_z_us r 0 3 h15)
    (cut3_9_z_us r 0 4 h14)
    (cut3_10_z_9s r 0 h6)
    (cut4_0_z_10s r 3 h9)
    (cut4_3_z_us r 3 0 h16)
    (cut4_9_z_us r 3 4 h13)
    (cut4_10_z_9s r 3 h5)
    (cut9_0_z_10p r 4)
    (cut9_3_z_up r 4 0 h17)
    (cut9_4_z_up r 4 3 h18)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)

theorem seed23359 (r : Model) : Yes (asgn r) (seeds 23359) :=
  moveClause r 23359 (sparseMask 0xdd011703110423047d052b057f0985099d09a909b509d10ac10adf0b7530ad30b331fd320132053209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6704 r) rfl
  let h6 := neg h (eq6702 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 3 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_3_z_us r 2 0 h18)
    (cut0_4_z_us r 2 3 h16)
    (cut0_10_z_us r 2 4 h14)
    (cut0_2_z_10s r 2 h10)
    (cut3_0_z_us r 0 2 h20)
    (cut3_4_z_us r 0 3 h15)
    (cut3_10_z_us r 0 4 h12)
    (cut3_2_z_10s r 0 h7)
    (cut4_0_z_us r 3 2 h19)
    (cut4_3_z_us r 3 0 h17)
    (cut4_10_z_us r 3 4 h11)
    (cut4_2_z_10s r 3 h5)
    (cut10_0_z_up r 4 2)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h9)
    (cut2_3_10_us r 0 h8)
    (cut2_4_10_us r 3 h6)
    (cut2_10_z_us r 10 4 h13)

end ElevenFiveSAT
