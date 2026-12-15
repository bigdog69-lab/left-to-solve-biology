import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22882 (r : Model) : Yes (asgn r) (seeds 22882) :=
  moveClause r 22882 (sparseMask 0x5101a6029902c00719078e0879097509c709d009e10a2b309330993133313b314b31bf3223340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6609 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_6_8_us r 1 h11)
    (cut0_10_8_6s r h6)
    (cut0_8_z_10s r 8 h8)
    (cut1_0_z_8s r 0 h12)
    (cut1_6_z_us r 0 1 h15)
    (cut1_10_z_6s r 0 h9)
    (cut1_8_z_10s r 0 h7)
    (cut6_0_z_8s r 1 h10)
    (cut6_1_z_us r 1 0 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut6_8_z_10s r 1 h5)
    (cut10_0_z_up r 6 8)
    (cut10_1_z_up r 6 0)
    (cut10_6_z_up r 6 1)
    (cut10_8_z_up r 6 10)
    (cut8_0_10_up r 8 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_6_10_up r 1 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed22885 (r : Model) : Yes (asgn r) (seeds 22885) :=
  moveClause r 22885 (sparseMask 0x5b02990719090f097509c709e10a2b309f30a5313d3145314b31f33227340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6609 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  fiveTest r.q 0 1 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_6_9_us r 1 h11)
    (cut0_10_9_6s r h6)
    (cut0_9_z_10s r 9 h8)
    (cut1_0_z_9s r 0 h12)
    (cut1_6_z_us r 0 1 h15)
    (cut1_10_z_6s r 0 h9)
    (cut1_9_z_10s r 0 h7)
    (cut6_0_z_9s r 1 h10)
    (cut6_1_z_us r 1 0 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut6_9_z_10s r 1 h5)
    (cut10_0_z_up r 6 9)
    (cut10_1_z_up r 6 0)
    (cut10_6_z_up r 6 1)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)

theorem seed22898 (r : Model) : Yes (asgn r) (seeds 22898) :=
  moveClause r 22898 (sparseMask 0x6900a3018f0201022302af0315033103bd051505c707cb07df07f3081b09d109e10a370b3330bf30c13159315b315d315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 7 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_7_z_us r 2 1 h14)
    (cut0_4_z_7s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h13)
    (cut1_4_z_7s r 0 h8)
    (cut1_2_z_us r 0 4 h17)
    (cut7_0_z_us r 1 2 h22)
    (cut7_1_z_us r 1 0 h19)
    (cut7_4_z_us r 1 7 h15)
    (cut7_2_z_us r 1 4 h16)
    (cut4_0_7_us r 2 h9)
    (cut4_1_7_us r 0 h6)
    (cut4_7_z_us r 7 1 h11)
    (cut4_2_7_us r 4 h5)
    (cut2_0_z_us r 4 2 h23)
    (cut2_1_z_us r 4 0 h20)
    (cut2_7_z_us r 4 1 h12)
    (cut2_4_z_7s r 4 h7)

theorem seed22899 (r : Model) : Yes (asgn r) (seeds 22899) :=
  moveClause r 22899 (sparseMask 0x330145018f028102af051505c70625063d06af07df081b082d09e10a370b4d306f307530eb3159315d32c532c7332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 1 7 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_5_us r 0 h13)
    (cut0_7_5_us r 1 h11)
    (cut0_4_5_7s r h6)
    (cut0_5_z_us r 5 4 h19)
    (cut1_0_z_5s r 0 h12)
    (cut1_7_z_us r 0 1 h16)
    (cut1_4_z_7s r 0 h10)
    (cut1_5_z_us r 0 4 h18)
    (cut7_0_z_us r 1 5 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_4_z_us r 1 7 h20)
    (cut7_5_z_us r 1 4 h17)
    (cut4_0_7_5s r h5)
    (cut4_1_7_us r 0 h9)
    (cut4_7_z_us r 7 1 h15)
    (cut4_5_7_us r 4 h8)
    (cut5_0_z_us r 4 5 h24)
    (cut5_1_z_us r 4 0 h22)
    (cut5_7_z_us r 4 1 h14)
    (cut5_4_z_7s r 4 h7)

theorem seed22900 (r : Model) : Yes (asgn r) (seeds 22900) :=
  moveClause r 22900 (sparseMask 0x3d016d018f029902af051505c707030719078107df081b083d09e10a370b59307b3081312b3159315d32c932cb33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h13)
    (cut0_7_6_us r 1 h11)
    (cut0_4_6_7s r h6)
    (cut0_6_z_us r 6 4 h19)
    (cut1_0_z_6s r 0 h12)
    (cut1_7_z_us r 0 1 h16)
    (cut1_4_z_7s r 0 h10)
    (cut1_6_z_us r 0 4 h18)
    (cut7_0_z_us r 1 6 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_4_z_us r 1 7 h20)
    (cut7_6_z_us r 1 4 h17)
    (cut4_0_7_6s r h5)
    (cut4_1_7_us r 0 h9)
    (cut4_7_z_us r 7 1 h15)
    (cut4_6_7_us r 4 h8)
    (cut6_0_z_us r 4 6 h24)
    (cut6_1_z_us r 4 0 h22)
    (cut6_7_z_us r 4 1 h14)
    (cut6_4_z_7s r 4 h7)

theorem seed22903 (r : Model) : Yes (asgn r) (seeds 22903) :=
  moveClause r 22903 (sparseMask 0x5101ab02af02c3051505c705db07df081b084b087d088f08ef09e10a370b6b309330993159315d3171317932cd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_7_8_us r 1 h9)
    (cut0_4_8_7s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut1_0_z_8s r 0 h12)
    (cut1_7_z_us r 0 1 h19)
    (cut1_4_z_7s r 0 h11)
    (cut1_8_z_us r 0 4 h15)
    (cut7_0_z_8s r 1 h8)
    (cut7_1_z_us r 1 0 h23)
    (cut7_4_z_us r 1 7 h21)
    (cut7_8_z_us r 1 4 h14)
    (cut4_0_7_8s r h5)
    (cut4_1_7_us r 0 h10)
    (cut4_7_z_us r 7 1 h18)
    (cut4_8_7_us r 4 h7)
    (cut8_0_z_us r 4 8 h24)
    (cut8_1_z_us r 4 0 h22)
    (cut8_7_z_us r 4 1 h17)
    (cut8_4_z_us r 4 7 h20)

theorem seed22906 (r : Model) : Yes (asgn r) (seeds 22906) :=
  moveClause r 22906 (sparseMask 0x5b01c002af02d4051505c705ec07df081b085609130921096909e10a370b71309f30a53159315d317b318332cf342f3431) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6980 r) rfl
  let h6 := neg h (eq6979 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_7_9_us r 1 h9)
    (cut0_4_9_7s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut1_0_z_9s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut1_4_z_7s r 0 h11)
    (cut1_9_z_us r 0 4 h15)
    (cut7_0_z_9s r 1 h8)
    (cut7_1_z_us r 1 0 h20)
    (cut7_4_z_us r 1 7 h19)
    (cut7_9_z_us r 1 4 h14)
    (cut4_0_7_9s r h5)
    (cut4_1_7_us r 0 h10)
    (cut4_7_z_us r 7 1 h17)
    (cut4_9_7_us r 4 h7)
    (cut9_0_z_up r 4 9 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_7_z_up r 4 1 h24)
    (cut9_4_z_up r 4 7 h23)

theorem seed22909 (r : Model) : Yes (asgn r) (seeds 22909) :=
  moveClause r 22909 (sparseMask 0x6502af051505c707df081b0985099109cd09e10a370b7530ab30b13159315d3185318d32d134333435) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6982 r) rfl
  let h6 := neg h (eq6981 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 0 1 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h13)
    (cut0_7_10_us r 1 h9)
    (cut0_4_10_7s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut1_0_z_10s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut1_4_z_7s r 0 h11)
    (cut1_10_z_us r 0 4 h15)
    (cut7_0_z_10s r 1 h8)
    (cut7_1_z_us r 1 0 h20)
    (cut7_4_z_us r 1 7 h19)
    (cut7_10_z_us r 1 4 h14)
    (cut4_0_7_10s r h5)
    (cut4_1_7_us r 0 h10)
    (cut4_7_z_us r 7 1 h17)
    (cut4_10_7_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)

theorem seed22910 (r : Model) : Yes (asgn r) (seeds 22910) :=
  moveClause r 22910 (sparseMask 0x69018f020102af02f303bd060f06af07cb07df082d09d109e10a373071307730e930ef30f13161316331653167322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6620 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h22)
    (cut0_7_z_us r 2 1 h18)
    (cut0_5_z_7s r 2 h13)
    (cut0_2_z_5s r 2 h15)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut1_5_z_7s r 0 h10)
    (cut1_2_z_5s r 0 h6)
    (cut7_0_z_us r 1 2 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_5_z_us r 1 7 h19)
    (cut7_2_z_us r 1 5 h20)
    (cut5_0_7_us r 2 h11)
    (cut5_1_7_us r 0 h8)
    (cut5_7_z_us r 7 1 h16)
    (cut5_2_7_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_1_5_us r 0 h5)
    (cut2_7_5_us r 1 h12)
    (cut2_5_z_7s r 5 h9)

theorem seed22911 (r : Model) : Yes (asgn r) (seeds 22911) :=
  moveClause r 22911 (sparseMask 0x69018f020102af040104c5060f06af07cb07df082d09e109e90a373073307930cf30d330e930f13161316532353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h22)
    (cut0_7_z_us r 3 1 h18)
    (cut0_5_z_7s r 3 h11)
    (cut0_3_z_5s r 3 h15)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut1_5_z_7s r 0 h9)
    (cut1_3_z_5s r 0 h13)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_5_z_us r 1 7 h19)
    (cut7_3_z_us r 1 5 h20)
    (cut5_0_7_us r 3 h10)
    (cut5_1_7_us r 0 h8)
    (cut5_7_z_us r 7 1 h16)
    (cut5_3_7_us r 5 h5)
    (cut3_0_5_us r 3 h14)
    (cut3_1_5_us r 0 h12)
    (cut3_7_5_us r 1 h7)
    (cut3_5_z_7s r 5 h6)

theorem seed22912 (r : Model) : Yes (asgn r) (seeds 22912) :=
  moveClause r 22912 (sparseMask 0x3d016d018f029902af060f06af06e7078107df082d083d09e10a37307b308130e130e3312b316131653351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6622 r) rfl
  let h10 := neg h (eq6620 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_7_6_us r 1 h11)
    (cut0_5_6_7s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut1_0_z_6s r 0 h14)
    (cut1_7_z_us r 0 1 h18)
    (cut1_5_z_7s r 0 h10)
    (cut1_6_z_5s r 0 h12)
    (cut7_0_z_us r 1 6 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut5_0_7_6s r h5)
    (cut5_1_7_us r 0 h9)
    (cut5_7_z_us r 7 1 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_1_z_us r 5 0 h22)
    (cut6_7_z_us r 5 1 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed22917 (r : Model) : Yes (asgn r) (seeds 22917) :=
  moveClause r 22917 (sparseMask 0x5101ab02af02c3060f06af06c107df082d084b086508ef09e10a373093309930f530f73161316531713179335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6567 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h15)
    (cut0_7_8_us r 1 h9)
    (cut0_5_8_7s r h6)
    (cut0_8_z_5s r 8 h13)
    (cut1_0_z_8s r 0 h14)
    (cut1_7_z_us r 0 1 h19)
    (cut1_5_z_7s r 0 h11)
    (cut1_8_z_5s r 0 h12)
    (cut7_0_z_8s r 1 h8)
    (cut7_1_z_us r 1 0 h23)
    (cut7_5_z_us r 1 7 h21)
    (cut7_8_z_us r 1 5 h16)
    (cut5_0_7_8s r h5)
    (cut5_1_7_us r 0 h10)
    (cut5_7_z_us r 7 1 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_0_z_us r 5 8 h24)
    (cut8_1_z_us r 5 0 h22)
    (cut8_7_z_us r 5 1 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed22920 (r : Model) : Yes (asgn r) (seeds 22920) :=
  moveClause r 22920 (sparseMask 0x5b01c002af02d4060f06af06d007df082d085608fd096909e10a37309f30a530ff310131613165317b3183335b343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h15)
    (cut0_7_9_us r 1 h9)
    (cut0_5_9_7s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut1_0_z_9s r 0 h14)
    (cut1_7_z_us r 0 1 h18)
    (cut1_5_z_7s r 0 h11)
    (cut1_9_z_5s r 0 h12)
    (cut7_0_z_9s r 1 h8)
    (cut7_1_z_us r 1 0 h20)
    (cut7_5_z_us r 1 7 h19)
    (cut7_9_z_us r 1 5 h16)
    (cut5_0_7_9s r h5)
    (cut5_1_7_us r 0 h10)
    (cut5_7_z_us r 7 1 h17)
    (cut5_9_7_us r 5 h7)
    (cut9_0_z_up r 5 9 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_7_z_up r 5 1 h24)
    (cut9_5_z_up r 5 7 h23)

theorem seed22923 (r : Model) : Yes (asgn r) (seeds 22923) :=
  moveClause r 22923 (sparseMask 0x69018f020102af02f903bd06ed078107cb07df083d09d109e10a37307d30833129312f31313169316b316d316f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h22)
    (cut0_7_z_us r 2 1 h18)
    (cut0_6_z_7s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut1_6_z_7s r 0 h10)
    (cut1_2_z_6s r 0 h6)
    (cut7_0_z_us r 1 2 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_6_z_us r 1 7 h19)
    (cut7_2_z_us r 1 6 h20)
    (cut6_0_7_us r 2 h11)
    (cut6_1_7_us r 0 h8)
    (cut6_7_z_us r 7 1 h16)
    (cut6_2_7_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_1_6_us r 0 h5)
    (cut2_7_6_us r 1 h12)
    (cut2_6_z_7s r 6 h9)

theorem seed22924 (r : Model) : Yes (asgn r) (seeds 22924) :=
  moveClause r 22924 (sparseMask 0x69018f020102af040704c506ed078107cb07df083d09e109e90a37307f308531113115312931313169316d3249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h22)
    (cut0_7_z_us r 3 1 h18)
    (cut0_6_z_7s r 3 h11)
    (cut0_3_z_6s r 3 h15)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut1_6_z_7s r 0 h9)
    (cut1_3_z_6s r 0 h13)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_6_z_us r 1 7 h19)
    (cut7_3_z_us r 1 6 h20)
    (cut6_0_7_us r 3 h10)
    (cut6_1_7_us r 0 h8)
    (cut6_7_z_us r 7 1 h16)
    (cut6_3_7_us r 6 h5)
    (cut3_0_6_us r 3 h14)
    (cut3_1_6_us r 0 h12)
    (cut3_7_6_us r 1 h7)
    (cut3_6_z_7s r 6 h6)

theorem seed22925 (r : Model) : Yes (asgn r) (seeds 22925) :=
  moveClause r 22925 (sparseMask 0x33018f02af060906af06ed078107df083d09e10a37306f307530df30e730eb3121312531313169316d333f334133513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6859 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6502 r) rfl
  let h18 := neg h (eq6499 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h18)
    (cut0_7_5_us r 1 h14)
    (cut0_6_5_7s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut1_0_z_5s r 0 h17)
    (cut1_7_z_us r 0 1 h20)
    (cut1_6_z_7s r 0 h10)
    (cut1_5_z_6s r 0 h13)
    (cut7_0_z_us r 1 5 h24)
    (cut7_1_z_us r 1 0 h23)
    (cut7_6_z_us r 1 7 h21)
    (cut7_5_z_us r 1 6 h22)
    (cut6_0_7_us r 5 h11)
    (cut6_1_7_us r 0 h9)
    (cut6_7_z_us r 7 1 h19)
    (cut6_5_7_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_1_6_us r 0 h12)
    (cut5_7_6_us r 1 h7)
    (cut5_6_z_7s r 6 h6)

theorem seed22928 (r : Model) : Yes (asgn r) (seeds 22928) :=
  moveClause r 22928 (sparseMask 0x5101ab02af02c306ed0781079107df083d084b086908ef09e10a3730933099313531373169316d3171317933df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6599 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h15)
    (cut0_7_8_us r 1 h9)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut1_0_z_8s r 0 h14)
    (cut1_7_z_us r 0 1 h19)
    (cut1_6_z_7s r 0 h11)
    (cut1_8_z_6s r 0 h12)
    (cut7_0_z_8s r 1 h8)
    (cut7_1_z_us r 1 0 h23)
    (cut7_6_z_us r 1 7 h21)
    (cut7_8_z_us r 1 6 h16)
    (cut6_0_7_8s r h5)
    (cut6_1_7_us r 0 h10)
    (cut6_7_z_us r 7 1 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_0_z_us r 6 8 h24)
    (cut8_1_z_us r 6 0 h22)
    (cut8_7_z_us r 6 1 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed22933 (r : Model) : Yes (asgn r) (seeds 22933) :=
  moveClause r 22933 (sparseMask 0x69018f01ab020102af02c3030503d107cb07df084b086d08ef09d109e10a373095309b31733175317731b131b532673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_7_z_us r 2 1 h17)
    (cut0_8_z_7s r 2 h11)
    (cut0_2_z_8s r 2 h13)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h16)
    (cut1_8_z_7s r 0 h10)
    (cut1_2_z_8s r 0 h6)
    (cut7_0_z_us r 1 2 h23)
    (cut7_1_z_us r 1 0 h20)
    (cut7_8_z_us r 1 7 h14)
    (cut7_2_z_8s r 1 h7)
    (cut8_0_z_us r 7 2 h22)
    (cut8_1_z_us r 7 0 h19)
    (cut8_7_z_us r 7 1 h15)
    (cut8_2_z_us r 7 8 h18)
    (cut2_0_8_us r 2 h12)
    (cut2_1_8_us r 0 h5)
    (cut2_7_8_us r 1 h8)
    (cut2_8_z_7s r 8 h9)

theorem seed22934 (r : Model) : Yes (asgn r) (seeds 22934) :=
  moveClause r 22934 (sparseMask 0x69018f01ab020102af02c3041304d907cb07df084b086d08ef09e109e90a373097309d31733175318f3193326132773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h21)
    (cut0_7_z_us r 3 1 h17)
    (cut0_8_z_7s r 3 h11)
    (cut0_3_z_8s r 3 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h16)
    (cut1_8_z_7s r 0 h10)
    (cut1_3_z_8s r 0 h9)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h20)
    (cut7_8_z_us r 1 7 h14)
    (cut7_3_z_8s r 1 h5)
    (cut8_0_z_us r 7 3 h22)
    (cut8_1_z_us r 7 0 h19)
    (cut8_7_z_us r 7 1 h15)
    (cut8_3_z_us r 7 8 h18)
    (cut3_0_8_us r 3 h12)
    (cut3_1_8_us r 0 h8)
    (cut3_7_8_us r 1 h6)
    (cut3_8_z_7s r 8 h7)

theorem seed22935 (r : Model) : Yes (asgn r) (seeds 22935) :=
  moveClause r 22935 (sparseMask 0x69018f01ab020102af02c3051b05db07cb07df084b086d08ef09e109fd0a3730c330c5317331753197319b32cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h21)
    (cut0_7_z_us r 4 1 h17)
    (cut0_8_z_7s r 4 h11)
    (cut0_4_z_8s r 4 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_7_z_us r 0 1 h16)
    (cut1_8_z_7s r 0 h10)
    (cut1_4_z_8s r 0 h9)
    (cut7_0_z_us r 1 4 h23)
    (cut7_1_z_us r 1 0 h20)
    (cut7_8_z_us r 1 7 h14)
    (cut7_4_z_8s r 1 h5)
    (cut8_0_z_us r 7 4 h22)
    (cut8_1_z_us r 7 0 h19)
    (cut8_7_z_us r 7 1 h15)
    (cut8_4_z_us r 7 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_1_8_us r 0 h8)
    (cut4_7_8_us r 1 h6)
    (cut4_8_z_7s r 8 h7)

theorem seed22936 (r : Model) : Yes (asgn r) (seeds 22936) :=
  moveClause r 22936 (sparseMask 0x33018f01ab02af02c3061506c107df084b086d08ef09e10a37306f307530eb30f330fb3175319f31a3335733673369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h16)
    (cut0_7_5_us r 1 h14)
    (cut0_8_5_7s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut1_0_z_5s r 0 h15)
    (cut1_7_z_us r 0 1 h19)
    (cut1_8_z_7s r 0 h11)
    (cut1_5_z_8s r 0 h10)
    (cut7_0_z_us r 1 5 h24)
    (cut7_1_z_us r 1 0 h22)
    (cut7_8_z_us r 1 7 h17)
    (cut7_5_z_8s r 1 h5)
    (cut8_0_z_us r 7 5 h23)
    (cut8_1_z_us r 7 0 h21)
    (cut8_7_z_us r 7 1 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_1_8_us r 0 h9)
    (cut5_7_8_us r 1 h6)
    (cut5_8_z_7s r 8 h8)

theorem seed22937 (r : Model) : Yes (asgn r) (seeds 22937) :=
  moveClause r 22937 (sparseMask 0x3d018f01ab02af02c306f3079107df084b086d08ef09e10a37307b3081312b3133313b317531a731ab33df33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_7_6_us r 1 h14)
    (cut0_8_6_7s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut1_0_z_6s r 0 h15)
    (cut1_7_z_us r 0 1 h19)
    (cut1_8_z_7s r 0 h11)
    (cut1_6_z_8s r 0 h10)
    (cut7_0_z_us r 1 6 h24)
    (cut7_1_z_us r 1 0 h22)
    (cut7_8_z_us r 1 7 h17)
    (cut7_6_z_8s r 1 h5)
    (cut8_0_z_us r 7 6 h23)
    (cut8_1_z_us r 7 0 h21)
    (cut8_7_z_us r 7 1 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_0_8_us r 6 h12)
    (cut6_1_8_us r 0 h9)
    (cut6_7_8_us r 1 h6)
    (cut6_8_z_7s r 8 h8)

theorem seed22940 (r : Model) : Yes (asgn r) (seeds 22940) :=
  moveClause r 22940 (sparseMask 0x69018f01c0020102af02d4041904ea07cb07df08560905096909e109e90a3730a330a9317d317f31c731cb3263328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h18)
    (cut0_7_z_us r 3 1 h16)
    (cut0_9_z_7s r 3 h11)
    (cut0_3_z_9s r 3 h13)
    (cut1_0_z_us r 0 3 h20)
    (cut1_7_z_us r 0 1 h15)
    (cut1_9_z_7s r 0 h10)
    (cut1_3_z_9s r 0 h9)
    (cut7_0_z_us r 1 3 h19)
    (cut7_1_z_us r 1 0 h17)
    (cut7_9_z_us r 1 7 h14)
    (cut7_3_z_9s r 1 h5)
    (cut9_0_z_up r 7 3 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_7_z_up r 7 1 h24)
    (cut9_3_z_up r 7 9 h23)
    (cut3_0_9_us r 3 h12)
    (cut3_1_9_us r 0 h8)
    (cut3_7_9_us r 1 h6)
    (cut3_9_z_7s r 9 h7)

theorem seed22941 (r : Model) : Yes (asgn r) (seeds 22941) :=
  moveClause r 22941 (sparseMask 0x69018f01c0020102af02d4052105ec07cb07df08560905096909e109fd0a3730c730c9317d317f31cf31d332cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_7_z_us r 4 1 h16)
    (cut0_9_z_7s r 4 h11)
    (cut0_4_z_9s r 4 h13)
    (cut1_0_z_us r 0 4 h20)
    (cut1_7_z_us r 0 1 h15)
    (cut1_9_z_7s r 0 h10)
    (cut1_4_z_9s r 0 h9)
    (cut7_0_z_us r 1 4 h19)
    (cut7_1_z_us r 1 0 h17)
    (cut7_9_z_us r 1 7 h14)
    (cut7_4_z_9s r 1 h5)
    (cut9_0_z_up r 7 4 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_7_z_up r 7 1 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut4_0_9_us r 4 h12)
    (cut4_1_9_us r 0 h8)
    (cut4_7_9_us r 1 h6)
    (cut4_9_z_7s r 9 h7)

theorem seed22942 (r : Model) : Yes (asgn r) (seeds 22942) :=
  moveClause r 22942 (sparseMask 0x3d018f01c002af02d406f9079e07df08560905096909e10a37307b3081312b313d3145317f31df31e333e333f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h16)
    (cut0_7_6_us r 1 h14)
    (cut0_9_6_7s r h7)
    (cut0_6_z_9s r 6 h13)
    (cut1_0_z_6s r 0 h15)
    (cut1_7_z_us r 0 1 h18)
    (cut1_9_z_7s r 0 h11)
    (cut1_6_z_9s r 0 h10)
    (cut7_0_z_us r 1 6 h20)
    (cut7_1_z_us r 1 0 h19)
    (cut7_9_z_us r 1 7 h17)
    (cut7_6_z_9s r 1 h5)
    (cut9_0_z_up r 7 6 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_7_z_up r 7 1 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_0_9_us r 6 h12)
    (cut6_1_9_us r 0 h9)
    (cut6_7_9_us r 1 h6)
    (cut6_9_z_7s r 9 h8)

theorem seed22944 (r : Model) : Yes (asgn r) (seeds 22944) :=
  moveClause r 22944 (sparseMask 0x5101aa01c002af02c202d407df084a0856087308ee08f609050969096e09e10a373093309931713179317f31b731ef3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_7_8_us r 1 h10)
    (cut0_9_8_7s r h5)
    (cut0_8_z_9s r 8 h7)
    (cut1_0_z_8s r 0 h11)
    (cut1_7_z_us r 0 1 h14)
    (cut1_9_z_7s r 0 h8)
    (cut1_8_z_9s r 0 h6)
    (cut7_0_z_8s r 1 h9)
    (cut7_1_z_us r 1 0 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_8_z_9p r 1 h22)
    (cut9_0_z_up r 7 8 h17)
    (cut9_1_z_up r 7 0 h19)
    (cut9_7_z_up r 7 1 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_1_9_up r 0 h18)
    (cut8_7_9_up r 1 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed22946 (r : Model) : Yes (asgn r) (seeds 22946) :=
  moveClause r 22946 (sparseMask 0x6502af02d407df085609050969098109ca09e10a3730ab30b1317f3185318d31f531f73455) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6695 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 1 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_7_10_us r 1 h9)
    (cut0_9_10_7s r h5)
    (cut0_10_z_9s r 10 h7)
    (cut1_0_z_10s r 0 h11)
    (cut1_7_z_us r 0 1 h14)
    (cut1_9_z_7s r 0 h10)
    (cut1_10_z_9s r 0 h6)
    (cut7_0_z_10s r 1 h8)
    (cut7_1_z_us r 1 0 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_10_z_9p r 1 h18)
    (cut9_0_z_10p r 7)
    (cut9_1_z_up r 7 0 h16)
    (cut9_7_z_up r 7 1 h17)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)

theorem seed22947 (r : Model) : Yes (asgn r) (seeds 22947) :=
  moveClause r 22947 (sparseMask 0x69018f020102af041f07cb07df097909cd09e109e90a3730af30b53187318931fb31ff326532a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h18)
    (cut0_7_z_us r 3 1 h16)
    (cut0_10_z_7s r 3 h11)
    (cut0_3_z_10s r 3 h13)
    (cut1_0_z_us r 0 3 h20)
    (cut1_7_z_us r 0 1 h15)
    (cut1_10_z_7s r 0 h10)
    (cut1_3_z_10s r 0 h9)
    (cut7_0_z_us r 1 3 h19)
    (cut7_1_z_us r 1 0 h17)
    (cut7_10_z_us r 1 7 h14)
    (cut7_3_z_10s r 1 h5)
    (cut10_0_z_up r 7 3)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)
    (cut10_3_z_up r 7 10)
    (cut3_0_10_us r 3 h12)
    (cut3_1_10_us r 0 h8)
    (cut3_7_10_us r 1 h6)
    (cut3_10_z_7s r 10 h7)

theorem seed22949 (r : Model) : Yes (asgn r) (seeds 22949) :=
  moveClause r 22949 (sparseMask 0x5101a602af02c007df0848087908ec097909cd09d009e10a373093309931713179318931bf32233457) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_7_8_us r 1 h10)
    (cut0_10_8_7s r h5)
    (cut0_8_z_10s r 8 h7)
    (cut1_0_z_8s r 0 h11)
    (cut1_7_z_us r 0 1 h14)
    (cut1_10_z_7s r 0 h8)
    (cut1_8_z_10s r 0 h6)
    (cut7_0_z_8s r 1 h9)
    (cut7_1_z_us r 1 0 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_8_z_10p r 1 h19)
    (cut10_0_z_up r 7 8)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h16)
    (cut8_1_10_up r 0 h17)
    (cut8_7_10_up r 1 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed22951 (r : Model) : Yes (asgn r) (seeds 22951) :=
  moveClause r 22951 (sparseMask 0x5b02af07df090f0966097909cd09e10a37309f30a5317b3183318931f332273459) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 1 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_7_9_us r 1 h10)
    (cut0_10_9_7s r h5)
    (cut0_9_z_10s r 9 h7)
    (cut1_0_z_9s r 0 h11)
    (cut1_7_z_us r 0 1 h14)
    (cut1_10_z_7s r 0 h8)
    (cut1_9_z_10s r 0 h6)
    (cut7_0_z_9s r 1 h9)
    (cut7_1_z_us r 1 0 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_9_z_10p r 1 h16)
    (cut10_0_z_up r 7 9)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)

theorem seed22960 (r : Model) : Yes (asgn r) (seeds 22960) :=
  moveClause r 22960 (sparseMask 0x6900a301ab0201022302c30315033103d1051b05db087d088f08a108c509d109e10a410b3330c330c531973199319b319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 8 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_8_z_us r 2 1 h14)
    (cut0_4_z_8s r 2 h10)
    (cut0_2_z_us r 2 4 h18)
    (cut1_0_z_us r 0 2 h24)
    (cut1_8_z_us r 0 1 h13)
    (cut1_4_z_8s r 0 h8)
    (cut1_2_z_us r 0 4 h17)
    (cut8_0_z_us r 1 2 h22)
    (cut8_1_z_us r 1 0 h19)
    (cut8_4_z_us r 1 8 h15)
    (cut8_2_z_us r 1 4 h16)
    (cut4_0_8_us r 2 h9)
    (cut4_1_8_us r 0 h6)
    (cut4_8_z_us r 8 1 h11)
    (cut4_2_8_us r 4 h5)
    (cut2_0_z_us r 4 2 h23)
    (cut2_1_z_us r 4 0 h20)
    (cut2_8_z_us r 4 1 h12)
    (cut2_4_z_8s r 4 h7)

theorem seed22961 (r : Model) : Yes (asgn r) (seeds 22961) :=
  moveClause r 22961 (sparseMask 0x47018f01ab02af02c3051b05db07cb07df084b088f08c508ef09e10a410b633087308d31733197319b32db32dd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_8_7_us r 1 h11)
    (cut0_4_7_8s r h6)
    (cut0_7_z_us r 7 4 h19)
    (cut1_0_z_7s r 0 h12)
    (cut1_8_z_us r 0 1 h16)
    (cut1_4_z_8s r 0 h10)
    (cut1_7_z_us r 0 4 h18)
    (cut8_0_z_us r 1 7 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_4_z_us r 1 8 h20)
    (cut8_7_z_us r 1 4 h17)
    (cut4_0_8_7s r h5)
    (cut4_1_8_us r 0 h9)
    (cut4_8_z_us r 8 1 h15)
    (cut4_7_8_us r 4 h8)
    (cut7_0_z_us r 4 7 h24)
    (cut7_1_z_us r 4 0 h22)
    (cut7_8_z_us r 4 1 h14)
    (cut7_4_z_8s r 4 h7)

theorem seed22964 (r : Model) : Yes (asgn r) (seeds 22964) :=
  moveClause r 22964 (sparseMask 0x5b01aa01c002c302d4051b05db05ec088f08c508f609130921096e09e10a410b71309f30a53197319b31b732df346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_8_9_us r 1 h8)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h14)
    (cut1_0_z_9s r 0 h11)
    (cut1_8_z_us r 0 1 h16)
    (cut1_4_z_8s r 0 h10)
    (cut1_9_z_us r 0 4 h13)
    (cut8_0_z_9p r 1 h19)
    (cut8_1_z_us r 1 0 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_9_z_up r 1 4 h24)
    (cut4_0_8_9s r h5)
    (cut4_1_8_us r 0 h9)
    (cut4_8_z_us r 8 1 h15)
    (cut4_9_8_us r 4 h7)
    (cut9_0_z_up r 4 9 h20)
    (cut9_1_z_up r 4 0 h21)
    (cut9_8_z_up r 4 1 h23)
    (cut9_4_z_up r 4 8 h22)

theorem seed22967 (r : Model) : Yes (asgn r) (seeds 22967) :=
  moveClause r 22967 (sparseMask 0x6501a602c3051b05db088f08c50985099109d009e10a410b7530ab30b13197319b31bf32e1346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_8_10_us r 1 h8)
    (cut0_4_10_8s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut1_0_z_10s r 0 h11)
    (cut1_8_z_us r 0 1 h16)
    (cut1_4_z_8s r 0 h10)
    (cut1_10_z_us r 0 4 h13)
    (cut8_0_z_10p r 1 h19)
    (cut8_1_z_us r 1 0 h18)
    (cut8_4_z_us r 1 8 h17)
    (cut8_10_z_up r 1 4 h20)
    (cut4_0_8_10s r h5)
    (cut4_1_8_us r 0 h9)
    (cut4_8_z_us r 8 1 h15)
    (cut4_10_8_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)

theorem seed22968 (r : Model) : Yes (asgn r) (seeds 22968) :=
  moveClause r 22968 (sparseMask 0x3d016d01ab029902c3061506c106e70791088f08d508e309e10a41307b308130e130e33135319f31a33363336533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_8_6_us r 1 h11)
    (cut0_5_6_8s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut1_0_z_6s r 0 h14)
    (cut1_8_z_us r 0 1 h18)
    (cut1_5_z_8s r 0 h10)
    (cut1_6_z_5s r 0 h12)
    (cut8_0_z_us r 1 6 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_5_z_us r 1 8 h20)
    (cut8_6_z_us r 1 5 h19)
    (cut5_0_8_6s r h5)
    (cut5_1_8_us r 0 h9)
    (cut5_8_z_us r 8 1 h17)
    (cut5_6_8_us r 5 h8)
    (cut6_0_z_us r 5 6 h24)
    (cut6_1_z_us r 5 0 h22)
    (cut6_8_z_us r 5 1 h16)
    (cut6_5_z_8s r 5 h7)

theorem seed22969 (r : Model) : Yes (asgn r) (seeds 22969) :=
  moveClause r 22969 (sparseMask 0x47018f01ab02af02c3061506c107b1084b088f08d508ef09e10a413087308d30eb30ed3173319f31a33369336b34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_8_7_us r 1 h11)
    (cut0_5_7_8s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut1_0_z_7s r 0 h14)
    (cut1_8_z_us r 0 1 h18)
    (cut1_5_z_8s r 0 h10)
    (cut1_7_z_5s r 0 h12)
    (cut8_0_z_us r 1 7 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_5_z_us r 1 8 h20)
    (cut8_7_z_us r 1 5 h19)
    (cut5_0_8_7s r h5)
    (cut5_1_8_us r 0 h9)
    (cut5_8_z_us r 8 1 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_0_z_us r 5 7 h24)
    (cut7_1_z_us r 5 0 h22)
    (cut7_8_z_us r 5 1 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed22974 (r : Model) : Yes (asgn r) (seeds 22974) :=
  moveClause r 22974 (sparseMask 0x6901ab020102c302f903d106f30791087d088f08e309d109e10a41307d308331333139313b31a731a931ab31ad323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h22)
    (cut0_8_z_us r 2 1 h18)
    (cut0_6_z_8s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut1_0_z_us r 0 2 h24)
    (cut1_8_z_us r 0 1 h17)
    (cut1_6_z_8s r 0 h10)
    (cut1_2_z_6s r 0 h6)
    (cut8_0_z_us r 1 2 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_6_z_us r 1 8 h19)
    (cut8_2_z_us r 1 6 h20)
    (cut6_0_8_us r 2 h11)
    (cut6_1_8_us r 0 h8)
    (cut6_8_z_us r 8 1 h16)
    (cut6_2_8_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_1_6_us r 0 h5)
    (cut2_8_6_us r 1 h12)
    (cut2_6_z_8s r 6 h9)

theorem seed22975 (r : Model) : Yes (asgn r) (seeds 22975) :=
  moveClause r 22975 (sparseMask 0x6901ab020102c3050f05db06f30791087d088f08e309e109fd0a4130bb30bd3119311d3133313b31a731ab32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h22)
    (cut0_8_z_us r 4 1 h18)
    (cut0_6_z_8s r 4 h11)
    (cut0_4_z_6s r 4 h15)
    (cut1_0_z_us r 0 4 h24)
    (cut1_8_z_us r 0 1 h17)
    (cut1_6_z_8s r 0 h9)
    (cut1_4_z_6s r 0 h13)
    (cut8_0_z_us r 1 4 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_6_z_us r 1 8 h19)
    (cut8_4_z_us r 1 6 h20)
    (cut6_0_8_us r 4 h10)
    (cut6_1_8_us r 0 h8)
    (cut6_8_z_us r 8 1 h16)
    (cut6_4_8_us r 6 h5)
    (cut4_0_6_us r 4 h14)
    (cut4_1_6_us r 0 h12)
    (cut4_8_6_us r 1 h7)
    (cut4_6_z_8s r 6 h6)

theorem seed22976 (r : Model) : Yes (asgn r) (seeds 22976) :=
  moveClause r 22976 (sparseMask 0x3301ab02c3060906c106f30791088f08e309e10a41306f307530df30e730f531213125313b31a731ab3343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6502 r) rfl
  let h18 := neg h (eq6499 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h18)
    (cut0_8_5_us r 1 h14)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut1_0_z_5s r 0 h17)
    (cut1_8_z_us r 0 1 h20)
    (cut1_6_z_8s r 0 h10)
    (cut1_5_z_6s r 0 h13)
    (cut8_0_z_us r 1 5 h24)
    (cut8_1_z_us r 1 0 h23)
    (cut8_6_z_us r 1 8 h21)
    (cut8_5_z_us r 1 6 h22)
    (cut6_0_8_us r 5 h11)
    (cut6_1_8_us r 0 h9)
    (cut6_8_z_us r 8 1 h19)
    (cut6_5_8_us r 6 h5)
    (cut5_0_6_us r 5 h15)
    (cut5_1_6_us r 0 h12)
    (cut5_8_6_us r 1 h7)
    (cut5_6_z_8s r 6 h6)

theorem seed22977 (r : Model) : Yes (asgn r) (seeds 22977) :=
  moveClause r 22977 (sparseMask 0x47018f01ab02af02c306f3079107b5084b088f08e308ef09e10a413087308d312b312d317331a731ab33eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_8_7_us r 1 h11)
    (cut0_6_7_8s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut1_0_z_7s r 0 h14)
    (cut1_8_z_us r 0 1 h18)
    (cut1_6_z_8s r 0 h10)
    (cut1_7_z_6s r 0 h12)
    (cut8_0_z_us r 1 7 h23)
    (cut8_1_z_us r 1 0 h21)
    (cut8_6_z_us r 1 8 h20)
    (cut8_7_z_us r 1 6 h19)
    (cut6_0_8_7s r h5)
    (cut6_1_8_us r 0 h9)
    (cut6_8_z_us r 8 1 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_0_z_us r 6 7 h24)
    (cut7_1_z_us r 6 0 h22)
    (cut7_8_z_us r 6 1 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed22980 (r : Model) : Yes (asgn r) (seeds 22980) :=
  moveClause r 22980 (sparseMask 0x5b01aa01c002c302d406f30791079e088f08e308f60901096e09e10a41309f30a5313f314131a731ab31b733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6604 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6526 r) rfl
  let h14 := neg h (eq6523 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h14)
    (cut0_8_9_us r 1 h8)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut1_0_z_9s r 0 h13)
    (cut1_8_z_us r 0 1 h16)
    (cut1_6_z_8s r 0 h10)
    (cut1_9_z_6s r 0 h11)
    (cut8_0_z_9p r 1 h19)
    (cut8_1_z_us r 1 0 h18)
    (cut8_6_z_us r 1 8 h17)
    (cut8_9_z_up r 1 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_1_8_us r 0 h9)
    (cut6_8_z_us r 8 1 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_0_z_up r 6 9 h20)
    (cut9_1_z_up r 6 0 h21)
    (cut9_8_z_up r 6 1 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed22983 (r : Model) : Yes (asgn r) (seeds 22983) :=
  moveClause r 22983 (sparseMask 0x3301ab02c3060f06c107bb084b088f08ef09e10a41306f307530e930f130f531613165317931af31b3335533573369336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6881 r) rfl
  let h6 := neg h (eq6880 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6502 r) rfl
  let h18 := neg h (eq6499 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h18)
    (cut0_8_5_us r 1 h14)
    (cut0_7_5_8s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut1_0_z_5s r 0 h17)
    (cut1_8_z_us r 0 1 h20)
    (cut1_7_z_8s r 0 h10)
    (cut1_5_z_7s r 0 h13)
    (cut8_0_z_us r 1 5 h24)
    (cut8_1_z_us r 1 0 h23)
    (cut8_7_z_us r 1 8 h21)
    (cut8_5_z_us r 1 7 h22)
    (cut7_0_8_us r 5 h11)
    (cut7_1_8_us r 0 h9)
    (cut7_8_z_us r 8 1 h19)
    (cut7_5_8_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_1_7_us r 0 h12)
    (cut5_8_7_us r 1 h7)
    (cut5_7_z_8s r 7 h6)

theorem seed22984 (r : Model) : Yes (asgn r) (seeds 22984) :=
  moveClause r 22984 (sparseMask 0x3d01ab02c306ed079107bb084b088f08ef09e10a41307b30813129313131353169316d317931af31b333dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6508 r) rfl
  let h18 := neg h (eq6505 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h18)
    (cut0_8_6_us r 1 h14)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut1_0_z_6s r 0 h17)
    (cut1_8_z_us r 0 1 h20)
    (cut1_7_z_8s r 0 h10)
    (cut1_6_z_7s r 0 h13)
    (cut8_0_z_us r 1 6 h24)
    (cut8_1_z_us r 1 0 h23)
    (cut8_7_z_us r 1 8 h21)
    (cut8_6_z_us r 1 7 h22)
    (cut7_0_8_us r 6 h11)
    (cut7_1_8_us r 0 h9)
    (cut7_8_z_us r 8 1 h19)
    (cut7_6_8_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_1_7_us r 0 h12)
    (cut6_8_7_us r 1 h7)
    (cut6_7_z_8s r 7 h6)

theorem seed22987 (r : Model) : Yes (asgn r) (seeds 22987) :=
  moveClause r 22987 (sparseMask 0x6901ab01c0020102c302d4052105da05ec087d088f08f60909096e09e109fd0a4130c730c931b931bb31cf31d332df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := neg h (eq258 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq54 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h16)
    (cut0_8_z_us r 4 1 h14)
    (cut0_9_z_8s r 4 h10)
    (cut0_4_z_9s r 4 h12)
    (cut1_0_z_us r 0 4 h18)
    (cut1_8_z_us r 0 1 h13)
    (cut1_9_z_8s r 0 h9)
    (cut1_4_z_9s r 0 h8)
    (cut8_0_z_us r 1 4 h17)
    (cut8_1_z_us r 1 0 h15)
    (cut8_9_z_up r 1 8 h24)
    (cut8_4_z_9p r 1 h21)
    (cut9_0_z_up r 8 4 h19)
    (cut9_1_z_up r 8 0 h20)
    (cut9_8_z_up r 8 1 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut4_0_9_us r 4 h11)
    (cut4_1_9_us r 0 h7)
    (cut4_8_9_us r 1 h5)
    (cut4_9_z_8s r 9 h6)

theorem seed22988 (r : Model) : Yes (asgn r) (seeds 22988) :=
  moveClause r 22988 (sparseMask 0x3d01ab01c002c302d406f90790079e088f08f60909096e09e10a41307b30813135313d314531bb31df31e333f133fd33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_8_6_us r 1 h13)
    (cut0_9_6_8s r h6)
    (cut0_6_z_9s r 6 h12)
    (cut1_0_z_6s r 0 h14)
    (cut1_8_z_us r 0 1 h16)
    (cut1_9_z_8s r 0 h10)
    (cut1_6_z_9s r 0 h9)
    (cut8_0_z_us r 1 6 h18)
    (cut8_1_z_us r 1 0 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut8_6_z_9p r 1 h21)
    (cut9_0_z_up r 8 6 h19)
    (cut9_1_z_up r 8 0 h20)
    (cut9_8_z_up r 8 1 h23)
    (cut9_6_z_up r 8 9 h22)
    (cut6_0_9_us r 6 h11)
    (cut6_1_9_us r 0 h8)
    (cut6_8_9_us r 1 h5)
    (cut6_9_z_8s r 9 h7)

theorem seed22989 (r : Model) : Yes (asgn r) (seeds 22989) :=
  moveClause r 22989 (sparseMask 0x4701ab01c002c302d407c1084a0856088f08ee08f609090968096e09e10a413087308d3173317b318331bb31e731eb3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6689 r) rfl
  let h7 := neg h (eq6687 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_8_7_us r 1 h11)
    (cut0_9_7_8s r h5)
    (cut0_7_z_9s r 7 h10)
    (cut1_0_z_7s r 0 h12)
    (cut1_8_z_us r 0 1 h14)
    (cut1_9_z_8s r 0 h8)
    (cut1_7_z_9s r 0 h7)
    (cut8_0_z_us r 1 7 h16)
    (cut8_1_z_us r 1 0 h15)
    (cut8_9_z_up r 1 8 h24)
    (cut8_7_z_9p r 1 h19)
    (cut9_0_z_up r 8 7 h17)
    (cut9_1_z_up r 8 0 h18)
    (cut9_8_z_up r 8 1 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_0_9_us r 7 h9)
    (cut7_1_9_us r 0 h6)
    (cut7_8_9_up r 1 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed22992 (r : Model) : Yes (asgn r) (seeds 22992) :=
  moveClause r 22992 (sparseMask 0x5b01aa02c3088f090f097d09d009e10a41309f30a531b731c331f332273489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h11)
    (cut0_8_9_us r 1 h9)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h7)
    (cut1_0_z_9s r 0 h10)
    (cut1_8_z_us r 0 1 h12)
    (cut1_10_z_8s r 0 h8)
    (cut1_9_z_10s r 0 h6)
    (cut8_0_z_9p r 1 h14)
    (cut8_1_z_us r 1 0 h13)
    (cut8_10_z_up r 1 8 h15)
    (cut8_9_z_10p r 1)
    (cut10_0_z_up r 8 9)
    (cut10_1_z_up r 8 0)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)

theorem seed22993 (r : Model) : Yes (asgn r) (seeds 22993) :=
  moveClause r 22993 (sparseMask 0x69011701c00201026702d4030b03e2052b054705ec09130921092f094b09e109fd0a490a7d30a130a731d131d5327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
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
  fiveTest r.q 0 1 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_9_z_us r 4 1 h14)
    (cut0_2_z_9s r 4 h10)
    (cut0_4_z_us r 4 2 h16)
    (cut1_0_z_us r 0 4 h20)
    (cut1_9_z_us r 0 1 h13)
    (cut1_2_z_9s r 0 h6)
    (cut1_4_z_us r 0 2 h15)
    (cut9_0_z_up r 1 4 h21)
    (cut9_1_z_up r 1 0 h22)
    (cut9_2_z_up r 1 9 h23)
    (cut9_4_z_up r 1 2 h24)
    (cut2_0_9_us r 4 h9)
    (cut2_1_9_us r 0 h5)
    (cut2_9_z_us r 9 1 h12)
    (cut2_4_9_us r 2 h8)
    (cut4_0_z_us r 2 4 h19)
    (cut4_1_z_us r 2 0 h17)
    (cut4_9_z_us r 2 1 h11)
    (cut4_2_z_9s r 2 h7)

theorem seed22994 (r : Model) : Yes (asgn r) (seeds 22994) :=
  moveClause r 22994 (sparseMask 0x33014501c0028102d4030b03e20625063d06d00921092f095709e10a490a8b306f307530ff31d931dd327f3281330f3311) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq6836 r) rfl
  let h6 := neg h (eq6835 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 9 2 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_5_us r 0 h13)
    (cut0_9_5_us r 1 h11)
    (cut0_2_5_9s r h6)
    (cut0_5_z_us r 5 2 h18)
    (cut1_0_z_5s r 0 h12)
    (cut1_9_z_us r 0 1 h16)
    (cut1_2_z_9s r 0 h8)
    (cut1_5_z_us r 0 2 h17)
    (cut9_0_z_up r 1 5 h21)
    (cut9_1_z_up r 1 0 h22)
    (cut9_2_z_up r 1 9 h23)
    (cut9_5_z_up r 1 2 h24)
    (cut2_0_9_5s r h5)
    (cut2_1_9_us r 0 h7)
    (cut2_9_z_us r 9 1 h15)
    (cut2_5_9_us r 2 h10)
    (cut5_0_z_us r 2 5 h20)
    (cut5_1_z_us r 2 0 h19)
    (cut5_9_z_us r 2 1 h14)
    (cut5_2_z_9s r 2 h9)

theorem seed22999 (r : Model) : Yes (asgn r) (seeds 22999) :=
  moveClause r 22999 (sparseMask 0x6502d4041904ea0921093d0985099109e10a490b1530ab30b131c731cb31f33295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 1 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_9_10_us r 1 h8)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut1_0_z_10s r 0 h11)
    (cut1_9_z_us r 0 1 h16)
    (cut1_3_z_9s r 0 h10)
    (cut1_10_z_us r 0 3 h13)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut3_0_9_10s r h5)
    (cut3_1_9_us r 0 h9)
    (cut3_9_z_us r 9 1 h15)
    (cut3_10_9_us r 3 h7)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)

theorem seed23000 (r : Model) : Yes (asgn r) (seeds 23000) :=
  moveClause r 23000 (sparseMask 0x6900a301c00201022302d40315033103e2052105ec09130921092f094b09d109e10a490b3330c730c931cf31d131d331d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h18)
    (cut0_9_z_us r 2 1 h14)
    (cut0_4_z_9s r 2 h10)
    (cut0_2_z_us r 2 4 h16)
    (cut1_0_z_us r 0 2 h20)
    (cut1_9_z_us r 0 1 h13)
    (cut1_4_z_9s r 0 h8)
    (cut1_2_z_us r 0 4 h15)
    (cut9_0_z_up r 1 2 h21)
    (cut9_1_z_up r 1 0 h22)
    (cut9_4_z_up r 1 9 h24)
    (cut9_2_z_up r 1 4 h23)
    (cut4_0_9_us r 2 h9)
    (cut4_1_9_us r 0 h6)
    (cut4_9_z_us r 9 1 h11)
    (cut4_2_9_us r 4 h5)
    (cut2_0_z_us r 4 2 h19)
    (cut2_1_z_us r 4 0 h17)
    (cut2_9_z_us r 4 1 h12)
    (cut2_4_z_9s r 4 h7)

theorem seed23001 (r : Model) : Yes (asgn r) (seeds 23001) :=
  moveClause r 23001 (sparseMask 0x5101ab01c002c302d4052105da05ec087d088f08f60921094b096e09e10a490b6b3093309931b931cf31d332ef346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_9_8_us r 1 h10)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut1_0_z_8s r 0 h11)
    (cut1_9_z_us r 0 1 h14)
    (cut1_4_z_9s r 0 h9)
    (cut1_8_z_us r 0 4 h15)
    (cut9_0_z_up r 1 8 h19)
    (cut9_1_z_up r 1 0 h20)
    (cut9_4_z_up r 1 9 h22)
    (cut9_8_z_up r 1 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_1_9_us r 0 h8)
    (cut4_9_z_us r 9 1 h13)
    (cut4_8_9_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_1_z_us r 4 0 h17)
    (cut8_9_z_up r 4 1 h24)
    (cut8_4_z_9p r 4 h21)

theorem seed23004 (r : Model) : Yes (asgn r) (seeds 23004) :=
  moveClause r 23004 (sparseMask 0x6502d4052105ec0921094b0985099109e10a490b7530ab30b131cf31d331f332f134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 1 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_9_10_us r 1 h8)
    (cut0_4_10_9s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut1_0_z_10s r 0 h11)
    (cut1_9_z_us r 0 1 h16)
    (cut1_4_z_9s r 0 h10)
    (cut1_10_z_us r 0 4 h13)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_10_z_up r 1 4)
    (cut4_0_9_10s r h5)
    (cut4_1_9_us r 0 h9)
    (cut4_9_z_us r 9 1 h15)
    (cut4_10_9_us r 4 h7)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)

theorem seed23005 (r : Model) : Yes (asgn r) (seeds 23005) :=
  moveClause r 23005 (sparseMask 0x47018f01c002af02d4061b06d007b1085609210957096909e10a493087308d30eb30ed317d31d731db337d337f343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_9_7_us r 1 h11)
    (cut0_5_7_9s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut1_0_z_7s r 0 h14)
    (cut1_9_z_us r 0 1 h18)
    (cut1_5_z_9s r 0 h10)
    (cut1_7_z_5s r 0 h12)
    (cut9_0_z_up r 1 7 h21)
    (cut9_1_z_up r 1 0 h22)
    (cut9_5_z_up r 1 9 h23)
    (cut9_7_z_up r 1 5 h24)
    (cut5_0_9_7s r h5)
    (cut5_1_9_us r 0 h9)
    (cut5_9_z_us r 9 1 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_1_z_us r 5 0 h19)
    (cut7_9_z_us r 5 1 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed23006 (r : Model) : Yes (asgn r) (seeds 23006) :=
  moveClause r 23006 (sparseMask 0x5101ab01c002c302d4061b06c006d0086508f609210957096e09e10a493093309930f530f731b931d731db338334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6567 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h14)
    (cut0_9_8_us r 1 h10)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h12)
    (cut1_0_z_8s r 0 h13)
    (cut1_9_z_us r 0 1 h16)
    (cut1_5_z_9s r 0 h9)
    (cut1_8_z_5s r 0 h11)
    (cut9_0_z_up r 1 8 h19)
    (cut9_1_z_up r 1 0 h20)
    (cut9_5_z_up r 1 9 h22)
    (cut9_8_z_up r 1 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_1_9_us r 0 h8)
    (cut5_9_z_us r 9 1 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_0_z_us r 5 8 h18)
    (cut8_1_z_us r 5 0 h17)
    (cut8_9_z_up r 5 1 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed23009 (r : Model) : Yes (asgn r) (seeds 23009) :=
  moveClause r 23009 (sparseMask 0x6502d4061b06d009210957097109e10a4930ab30b13109310b31d731db31f3338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h14)
    (cut0_9_10_us r 1 h8)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut1_0_z_10s r 0 h13)
    (cut1_9_z_us r 0 1 h16)
    (cut1_5_z_9s r 0 h10)
    (cut1_10_z_5s r 0 h11)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h17)
    (cut9_5_z_up r 1 9 h18)
    (cut9_10_z_up r 1 5)
    (cut5_0_9_10s r h5)
    (cut5_1_9_us r 0 h9)
    (cut5_9_z_us r 9 1 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)

theorem seed23010 (r : Model) : Yes (asgn r) (seeds 23010) :=
  moveClause r 23010 (sparseMask 0x5101ab01c002c302d406f90790079e086908f609210961096e09e10a49309330993135313731b931df31e333ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h14)
    (cut0_9_8_us r 1 h10)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut1_0_z_8s r 0 h13)
    (cut1_9_z_us r 0 1 h16)
    (cut1_6_z_9s r 0 h9)
    (cut1_8_z_6s r 0 h11)
    (cut9_0_z_up r 1 8 h19)
    (cut9_1_z_up r 1 0 h20)
    (cut9_6_z_up r 1 9 h22)
    (cut9_8_z_up r 1 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_1_9_us r 0 h8)
    (cut6_9_z_us r 9 1 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_1_z_us r 6 0 h17)
    (cut8_9_z_up r 6 1 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed23013 (r : Model) : Yes (asgn r) (seeds 23013) :=
  moveClause r 23013 (sparseMask 0x6901c0020102d402ff03e207c1085609130921096909d109e10a493089308f317b3181318331e731e931eb31ed32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h19)
    (cut0_9_z_us r 2 1 h18)
    (cut0_7_z_9s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut1_0_z_us r 0 2 h20)
    (cut1_9_z_us r 0 1 h17)
    (cut1_7_z_9s r 0 h10)
    (cut1_2_z_7s r 0 h6)
    (cut9_0_z_up r 1 2 h21)
    (cut9_1_z_up r 1 0 h22)
    (cut9_7_z_up r 1 9 h24)
    (cut9_2_z_up r 1 7 h23)
    (cut7_0_9_us r 2 h11)
    (cut7_1_9_us r 0 h8)
    (cut7_9_z_us r 9 1 h16)
    (cut7_2_9_us r 7 h7)
    (cut2_0_7_us r 2 h14)
    (cut2_1_7_us r 0 h5)
    (cut2_9_7_us r 1 h12)
    (cut2_7_z_9s r 7 h9)

theorem seed23015 (r : Model) : Yes (asgn r) (seeds 23015) :=
  moveClause r 23015 (sparseMask 0x6901aa01c0020102c202d4051b05da05ec087308f609130921096e09e109fd0a4930c330c53197319b31b731ef32df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h15)
    (cut0_9_z_us r 4 1 h14)
    (cut0_8_z_9s r 4 h8)
    (cut0_4_z_8s r 4 h12)
    (cut1_0_z_us r 0 4 h16)
    (cut1_9_z_us r 0 1 h13)
    (cut1_8_z_9s r 0 h7)
    (cut1_4_z_8s r 0 h10)
    (cut9_0_z_up r 1 4 h18)
    (cut9_1_z_up r 1 0 h20)
    (cut9_8_z_up r 1 9 h23)
    (cut9_4_z_up r 1 8 h22)
    (cut8_0_9_up r 4 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_9_z_up r 9 1 h24)
    (cut8_4_9_up r 8 h21)
    (cut4_0_8_us r 4 h11)
    (cut4_1_8_us r 0 h9)
    (cut4_9_8_us r 1 h6)
    (cut4_8_z_9s r 8 h5)

theorem seed23016 (r : Model) : Yes (asgn r) (seeds 23016) :=
  moveClause r 23016 (sparseMask 0x3301aa01c002c202d4061506c006d0087308f60921096e09e10a49306f307530f330fb30ff319f31a331ef336d336f3383) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6893 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6882 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 9 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_9_5_us r 1 h11)
    (cut0_8_5_9s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut1_0_z_5s r 0 h14)
    (cut1_9_z_us r 0 1 h16)
    (cut1_8_z_9s r 0 h8)
    (cut1_5_z_8s r 0 h10)
    (cut9_0_z_up r 1 5 h18)
    (cut9_1_z_up r 1 0 h20)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut8_0_9_up r 5 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_9_z_up r 9 1 h24)
    (cut8_5_9_up r 8 h21)
    (cut5_0_8_us r 5 h12)
    (cut5_1_8_us r 0 h9)
    (cut5_9_8_us r 1 h6)
    (cut5_8_z_9s r 8 h5)

theorem seed23018 (r : Model) : Yes (asgn r) (seeds 23018) :=
  moveClause r 23018 (sparseMask 0x6901c0020102d4052709130921098109e109fd0a4930cb30cd31f531f73203320732f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTest r.q 0 1 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h15)
    (cut0_9_z_us r 4 1 h14)
    (cut0_10_z_9s r 4 h10)
    (cut0_4_z_10s r 4 h12)
    (cut1_0_z_us r 0 4 h16)
    (cut1_9_z_us r 0 1 h13)
    (cut1_10_z_9s r 0 h9)
    (cut1_4_z_10s r 0 h8)
    (cut9_0_z_up r 1 4 h17)
    (cut9_1_z_up r 1 0 h18)
    (cut9_10_z_up r 1 9)
    (cut9_4_z_10p r 1)
    (cut10_0_z_up r 9 4)
    (cut10_1_z_up r 9 0)
    (cut10_9_z_up r 9 1)
    (cut10_4_z_up r 9 10)
    (cut4_0_10_us r 4 h11)
    (cut4_1_10_us r 0 h7)
    (cut4_9_10_us r 1 h5)
    (cut4_10_z_9s r 10 h6)

theorem seed23019 (r : Model) : Yes (asgn r) (seeds 23019) :=
  moveClause r 23019 (sparseMask 0x3301c002d406210921098109e10a49306f307530ff3107310f31f7320b320f33873399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTest r.q 0 1 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_9_5_us r 1 h13)
    (cut0_10_5_9s r h6)
    (cut0_5_z_10s r 5 h12)
    (cut1_0_z_5s r 0 h14)
    (cut1_9_z_us r 0 1 h16)
    (cut1_10_z_9s r 0 h10)
    (cut1_5_z_10s r 0 h9)
    (cut9_0_z_up r 1 5 h17)
    (cut9_1_z_up r 1 0 h18)
    (cut9_10_z_up r 1 9)
    (cut9_5_z_10p r 1)
    (cut10_0_z_up r 9 5)
    (cut10_1_z_up r 9 0)
    (cut10_9_z_up r 9 1)
    (cut10_5_z_up r 9 10)
    (cut5_0_10_us r 5 h11)
    (cut5_1_10_us r 0 h8)
    (cut5_9_10_us r 1 h5)
    (cut5_10_z_9s r 10 h7)

theorem seed23020 (r : Model) : Yes (asgn r) (seeds 23020) :=
  moveClause r 23020 (sparseMask 0x5101a601c002c002d408790921098109e10a493093309931b931bf31f732233489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq363 r) rfl
  fiveTest r.q 0 1 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h11)
    (cut0_9_8_us r 1 h9)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h8)
    (cut1_0_z_8s r 0 h10)
    (cut1_9_z_us r 0 1 h12)
    (cut1_10_z_9s r 0 h7)
    (cut1_8_z_10s r 0 h6)
    (cut9_0_z_up r 1 8 h14)
    (cut9_1_z_up r 1 0 h16)
    (cut9_10_z_up r 1 9)
    (cut9_8_z_10p r 1)
    (cut10_0_z_up r 9 8)
    (cut10_1_z_up r 9 0)
    (cut10_9_z_up r 9 1)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h13)
    (cut8_1_10_up r 0 h15)
    (cut8_9_10_up r 1)
    (cut8_10_z_9p r 10)

theorem seed23021 (r : Model) : Yes (asgn r) (seeds 23021) :=
  moveClause r 23021 (sparseMask 0x6900a30201022303150331052709850991099d09b509d109e10a4d0b3330cb30cd3203320532073209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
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
  fiveTest r.q 0 1 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h18)
    (cut0_10_z_us r 2 1 h14)
    (cut0_4_z_10s r 2 h10)
    (cut0_2_z_us r 2 4 h16)
    (cut1_0_z_us r 0 2 h20)
    (cut1_10_z_us r 0 1 h13)
    (cut1_4_z_10s r 0 h8)
    (cut1_2_z_us r 0 4 h15)
    (cut10_0_z_up r 1 2)
    (cut10_1_z_up r 1 0)
    (cut10_4_z_up r 1 10)
    (cut10_2_z_up r 1 4)
    (cut4_0_10_us r 2 h9)
    (cut4_1_10_us r 0 h6)
    (cut4_10_z_us r 10 1 h11)
    (cut4_2_10_us r 4 h5)
    (cut2_0_z_us r 4 2 h19)
    (cut2_1_z_us r 4 0 h17)
    (cut2_10_z_us r 4 1 h12)
    (cut2_4_z_10s r 4 h7)

theorem seed23022 (r : Model) : Yes (asgn r) (seeds 23022) :=
  moveClause r 23022 (sparseMask 0x5101ab02c3052705d8087d088f099109b509d009e10a4d0b6b3093309931c13203320732ff346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_10_8_us r 1 h10)
    (cut0_4_8_10s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut1_0_z_8s r 0 h11)
    (cut1_10_z_us r 0 1 h14)
    (cut1_4_z_10s r 0 h9)
    (cut1_8_z_us r 0 4 h15)
    (cut10_0_z_up r 1 8)
    (cut10_1_z_up r 1 0)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut4_0_10_8s r h5)
    (cut4_1_10_us r 0 h8)
    (cut4_10_z_us r 10 1 h13)
    (cut4_8_10_us r 4 h7)
    (cut8_0_z_us r 4 8 h18)
    (cut8_1_z_us r 4 0 h17)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed23023 (r : Model) : Yes (asgn r) (seeds 23023) :=
  moveClause r 23023 (sparseMask 0x5b01c002d4052709130921099109b509e10a4d0b71309f30a531f532033207330134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTest r.q 0 1 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_10_9_us r 1 h10)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut1_0_z_9s r 0 h11)
    (cut1_10_z_us r 0 1 h14)
    (cut1_4_z_10s r 0 h9)
    (cut1_9_z_us r 0 4 h15)
    (cut10_0_z_up r 1 9)
    (cut10_1_z_up r 1 0)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut4_0_10_9s r h5)
    (cut4_1_10_us r 0 h8)
    (cut4_10_z_us r 10 1 h13)
    (cut4_9_10_us r 4 h7)
    (cut9_0_z_up r 4 9 h17)
    (cut9_1_z_up r 4 0 h18)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)

theorem seed23024 (r : Model) : Yes (asgn r) (seeds 23024) :=
  moveClause r 23024 (sparseMask 0x69020102f306210985099109bf09d109e10a4d307130773107310d310f320b320d320f3211322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h19)
    (cut0_10_z_us r 2 1 h18)
    (cut0_5_z_10s r 2 h13)
    (cut0_2_z_5s r 2 h15)
    (cut1_0_z_us r 0 2 h20)
    (cut1_10_z_us r 0 1 h17)
    (cut1_5_z_10s r 0 h10)
    (cut1_2_z_5s r 0 h6)
    (cut10_0_z_up r 1 2)
    (cut10_1_z_up r 1 0)
    (cut10_5_z_up r 1 10)
    (cut10_2_z_up r 1 5)
    (cut5_0_10_us r 2 h11)
    (cut5_1_10_us r 0 h8)
    (cut5_10_z_us r 10 1 h16)
    (cut5_2_10_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_1_5_us r 0 h5)
    (cut2_10_5_us r 1 h12)
    (cut2_5_z_10s r 5 h9)

theorem seed23025 (r : Model) : Yes (asgn r) (seeds 23025) :=
  moveClause r 23025 (sparseMask 0x690201040106210985099109bf09e109e90a4d3073307930cf30d33107310f320b320f323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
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
  fiveTest r.q 0 1 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 3 0 h19)
    (cut0_10_z_us r 3 1 h18)
    (cut0_5_z_10s r 3 h11)
    (cut0_3_z_5s r 3 h15)
    (cut1_0_z_us r 0 3 h20)
    (cut1_10_z_us r 0 1 h17)
    (cut1_5_z_10s r 0 h9)
    (cut1_3_z_5s r 0 h13)
    (cut10_0_z_up r 1 3)
    (cut10_1_z_up r 1 0)
    (cut10_5_z_up r 1 10)
    (cut10_3_z_up r 1 5)
    (cut5_0_10_us r 3 h10)
    (cut5_1_10_us r 0 h8)
    (cut5_10_z_us r 10 1 h16)
    (cut5_3_10_us r 5 h5)
    (cut3_0_5_us r 3 h14)
    (cut3_1_5_us r 0 h12)
    (cut3_10_5_us r 1 h7)
    (cut3_5_z_10s r 5 h6)

theorem seed23026 (r : Model) : Yes (asgn r) (seeds 23026) :=
  moveClause r 23026 (sparseMask 0x51018a01ab02c307c70848086d08ec099109cd09d009e10a4d309330993173317531c1321b321f3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6715 r) rfl
  let h7 := neg h (eq6713 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_10_8_us r 1 h8)
    (cut0_7_8_10s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut1_0_z_8s r 0 h11)
    (cut1_10_z_us r 0 1 h14)
    (cut1_7_z_10s r 0 h7)
    (cut1_8_z_7s r 0 h9)
    (cut10_0_z_up r 1 8)
    (cut10_1_z_up r 1 0)
    (cut10_7_z_up r 1 10)
    (cut10_8_z_up r 1 7)
    (cut7_0_10_8p r h17)
    (cut7_1_10_us r 0 h6)
    (cut7_10_z_us r 10 1 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_0_z_us r 7 8 h16)
    (cut8_1_z_us r 7 0 h15)
    (cut8_10_z_up r 7 1 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed23027 (r : Model) : Yes (asgn r) (seeds 23027) :=
  moveClause r 23027 (sparseMask 0x5b018601c002d407c709050966099109cd09e10a4d309f30a5317d317f31f5321b321f349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6715 r) rfl
  let h7 := neg h (eq6713 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 1 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_10_9_us r 1 h8)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut1_0_z_9s r 0 h11)
    (cut1_10_z_us r 0 1 h14)
    (cut1_7_z_10s r 0 h7)
    (cut1_9_z_7s r 0 h9)
    (cut10_0_z_up r 1 9)
    (cut10_1_z_up r 1 0)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut7_0_10_9p r h15)
    (cut7_1_10_us r 0 h6)
    (cut7_10_z_us r 10 1 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_0_z_up r 7 9 h16)
    (cut9_1_z_up r 7 0 h17)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)

theorem seed23028 (r : Model) : Yes (asgn r) (seeds 23028) :=
  moveClause r 23028 (sparseMask 0x6901a6020102c0051b05d808790985099109d009e109fd0a4d30c330c53197319b31bf322332e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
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
  fiveTest r.q 0 1 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h15)
    (cut0_10_z_us r 4 1 h14)
    (cut0_8_z_10s r 4 h8)
    (cut0_4_z_8s r 4 h12)
    (cut1_0_z_us r 0 4 h16)
    (cut1_10_z_us r 0 1 h13)
    (cut1_8_z_10s r 0 h7)
    (cut1_4_z_8s r 0 h10)
    (cut10_0_z_up r 1 4)
    (cut10_1_z_up r 1 0)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut8_0_10_up r 4 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_10_z_up r 10 1 h20)
    (cut8_4_10_up r 8 h19)
    (cut4_0_8_us r 4 h11)
    (cut4_1_8_us r 0 h9)
    (cut4_10_8_us r 1 h6)
    (cut4_8_z_10s r 8 h5)

theorem seed23029 (r : Model) : Yes (asgn r) (seeds 23029) :=
  moveClause r 23029 (sparseMask 0x5b01c002c002d408790909099109d009e10a4d309f30a531b931bb31f5322334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h11)
    (cut0_10_9_us r 1 h7)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut1_0_z_9s r 0 h10)
    (cut1_10_z_us r 0 1 h12)
    (cut1_8_z_10s r 0 h6)
    (cut1_9_z_8s r 0 h8)
    (cut10_0_z_up r 1 9)
    (cut10_1_z_up r 1 0)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut8_0_10_9p r )
    (cut8_1_10_up r 0 h14)
    (cut8_10_z_up r 10 1 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_1_z_up r 8 0 h15)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)

theorem seed23030 (r : Model) : Yes (asgn r) (seeds 23030) :=
  moveClause r 23030 (sparseMask 0x6902010521090f0985099109e109fd0a4d30c730c931cf31d331f3322732f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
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
  fiveTest r.q 0 1 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h15)
    (cut0_10_z_us r 4 1 h14)
    (cut0_9_z_10s r 4 h8)
    (cut0_4_z_9s r 4 h12)
    (cut1_0_z_us r 0 4 h16)
    (cut1_10_z_us r 0 1 h13)
    (cut1_9_z_10s r 0 h7)
    (cut1_4_z_9s r 0 h10)
    (cut10_0_z_up r 1 4)
    (cut10_1_z_up r 1 0)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut9_0_10_up r 4)
    (cut9_1_10_up r 0)
    (cut9_10_z_up r 10 1)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h11)
    (cut4_1_9_us r 0 h9)
    (cut4_10_9_us r 1 h6)
    (cut4_9_z_10s r 9 h5)

theorem seed23031 (r : Model) : Yes (asgn r) (seeds 23031) :=
  moveClause r 23031 (sparseMask 0x3d016d0223028102990331038f03a7063d0655069b06e7076f0a1d0a5d0a5f307b307d3081308330df30e130e330e530e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6559 r) rfl
  let h6 := neg h (eq6558 r) rfl
  let h7 := neg h (eq6557 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6509 r) rfl
  let h11 := neg h (eq6508 r) rfl
  let h12 := neg h (eq6506 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 2 1 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_6_us r 0 h12)
    (cut0_1_6_us r 2 h13)
    (cut0_5_6_us r 1 h9)
    (cut0_6_z_5s r 6 h8)
    (cut2_0_z_6s r 0 h10)
    (cut2_1_z_us r 0 2 h23)
    (cut2_5_z_us r 0 1 h16)
    (cut2_6_z_5s r 0 h6)
    (cut1_0_z_6s r 2 h11)
    (cut1_2_z_us r 2 0 h20)
    (cut1_5_z_us r 2 1 h17)
    (cut1_6_z_5s r 2 h7)
    (cut5_0_z_6s r 1 h5)
    (cut5_2_z_us r 1 0 h19)
    (cut5_1_z_us r 1 2 h22)
    (cut5_6_z_us r 1 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_2_z_us r 5 0 h18)
    (cut6_1_z_us r 5 2 h21)
    (cut6_5_z_us r 5 1 h15)

theorem seed23032 (r : Model) : Yes (asgn r) (seeds 23032) :=
  moveClause r 23032 (sparseMask 0x47018f0223028102af0331038f03bd063d065506af07b1082d0a1d0a5d0a5f30873089308d308f30e930eb30ed30ef30f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6564 r) rfl
  let h6 := neg h (eq6563 r) rfl
  let h7 := neg h (eq6562 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6514 r) rfl
  let h12 := neg h (eq6512 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 2 1 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h12)
    (cut0_1_7_us r 2 h13)
    (cut0_5_7_us r 1 h9)
    (cut0_7_z_5s r 7 h8)
    (cut2_0_z_7s r 0 h10)
    (cut2_1_z_us r 0 2 h23)
    (cut2_5_z_us r 0 1 h16)
    (cut2_7_z_5s r 0 h6)
    (cut1_0_z_7s r 2 h11)
    (cut1_2_z_us r 2 0 h20)
    (cut1_5_z_us r 2 1 h17)
    (cut1_7_z_5s r 2 h7)
    (cut5_0_z_7s r 1 h5)
    (cut5_2_z_us r 1 0 h19)
    (cut5_1_z_us r 1 2 h22)
    (cut5_7_z_us r 1 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_2_z_us r 5 0 h18)
    (cut7_1_z_us r 5 2 h21)
    (cut7_5_z_us r 5 1 h15)

theorem seed23033 (r : Model) : Yes (asgn r) (seeds 23033) :=
  moveClause r 23033 (sparseMask 0x5b01c00223028102d40331038f03e2063d065506d008fd09570a1d0a5d0a5f309f30a130a530a730fd30ff310131033105) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6574 r) rfl
  let h6 := neg h (eq6573 r) rfl
  let h7 := neg h (eq6572 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 2 1 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_1_9_us r 2 h13)
    (cut0_5_9_us r 1 h9)
    (cut0_9_z_5s r 9 h8)
    (cut2_0_z_9s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_5_z_us r 0 1 h15)
    (cut2_9_z_5s r 0 h6)
    (cut1_0_z_9s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_5_z_us r 2 1 h16)
    (cut1_9_z_5s r 2 h7)
    (cut5_0_z_9s r 1 h5)
    (cut5_2_z_us r 1 0 h17)
    (cut5_1_z_us r 1 2 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_2_z_up r 5 0 h23)
    (cut9_1_z_up r 5 2 h22)
    (cut9_5_z_up r 5 1 h24)

theorem seed23034 (r : Model) : Yes (asgn r) (seeds 23034) :=
  moveClause r 23034 (sparseMask 0x65022302810331038f063d0655097109bf0a1d0a5d0a5f30ab30ad30b130b331073109310b310d310f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6579 r) rfl
  let h6 := neg h (eq6578 r) rfl
  let h7 := neg h (eq6577 r) rfl
  let h8 := neg h (eq6576 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 0 2 1 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_1_10_us r 2 h13)
    (cut0_5_10_us r 1 h9)
    (cut0_10_z_5s r 10 h8)
    (cut2_0_z_10s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_5_z_us r 0 1 h15)
    (cut2_10_z_5s r 0 h6)
    (cut1_0_z_10s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_5_z_us r 2 1 h16)
    (cut1_10_z_5s r 2 h7)
    (cut5_0_z_10s r 1 h5)
    (cut5_2_z_us r 1 0 h17)
    (cut5_1_z_us r 1 2 h19)
    (cut5_10_z_us r 1 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_1_z_up r 5 2)
    (cut10_5_z_up r 5 1)

theorem seed23035 (r : Model) : Yes (asgn r) (seeds 23035) :=
  moveClause r 23035 (sparseMask 0x33016d02230299033103a70609069b0719072f076f0a2b0a5d0a5f306f30713075307730df30e130e73121312331253127) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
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
  fiveTest r.q 0 2 1 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_2_5_us r 0 h14)
    (cut0_1_5_us r 2 h15)
    (cut0_6_5_us r 1 h10)
    (cut0_5_z_6s r 5 h11)
    (cut2_0_z_5s r 0 h12)
    (cut2_1_z_us r 0 2 h23)
    (cut2_6_z_us r 0 1 h17)
    (cut2_5_z_6s r 0 h7)
    (cut1_0_z_5s r 2 h13)
    (cut1_2_z_us r 2 0 h21)
    (cut1_6_z_us r 2 1 h18)
    (cut1_5_z_6s r 2 h8)
    (cut6_0_z_us r 1 5 h24)
    (cut6_2_z_us r 1 0 h20)
    (cut6_1_z_us r 1 2 h22)
    (cut6_5_z_us r 1 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_2_6_us r 0 h5)
    (cut5_1_6_us r 2 h6)
    (cut5_6_z_us r 6 1 h16)

theorem seed23036 (r : Model) : Yes (asgn r) (seeds 23036) :=
  moveClause r 23036 (sparseMask 0x47018f0223029902af033103a703bd0719072f078107b5083d0a2b0a5d0a5f30873089308d308f3129312b312d312f3131) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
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
  fiveTest r.q 0 2 1 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_7_us r 0 h12)
    (cut0_1_7_us r 2 h13)
    (cut0_6_7_us r 1 h9)
    (cut0_7_z_6s r 7 h8)
    (cut2_0_z_7s r 0 h10)
    (cut2_1_z_us r 0 2 h23)
    (cut2_6_z_us r 0 1 h16)
    (cut2_7_z_6s r 0 h6)
    (cut1_0_z_7s r 2 h11)
    (cut1_2_z_us r 2 0 h20)
    (cut1_6_z_us r 2 1 h17)
    (cut1_7_z_6s r 2 h7)
    (cut6_0_z_7s r 1 h5)
    (cut6_2_z_us r 1 0 h19)
    (cut6_1_z_us r 1 2 h22)
    (cut6_7_z_us r 1 6 h14)
    (cut7_0_z_us r 6 7 h24)
    (cut7_2_z_us r 6 0 h18)
    (cut7_1_z_us r 6 2 h21)
    (cut7_6_z_us r 6 1 h15)

theorem seed23037 (r : Model) : Yes (asgn r) (seeds 23037) :=
  moveClause r 23037 (sparseMask 0x5101ab0223029902c3033103a703d10719072f0791086908e30a2b0a5d0a5f309330953099309b3133313531373139313b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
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
  fiveTest r.q 0 2 1 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_8_us r 0 h12)
    (cut0_1_8_us r 2 h13)
    (cut0_6_8_us r 1 h9)
    (cut0_8_z_6s r 8 h8)
    (cut2_0_z_8s r 0 h10)
    (cut2_1_z_us r 0 2 h23)
    (cut2_6_z_us r 0 1 h16)
    (cut2_8_z_6s r 0 h6)
    (cut1_0_z_8s r 2 h11)
    (cut1_2_z_us r 2 0 h20)
    (cut1_6_z_us r 2 1 h17)
    (cut1_8_z_6s r 2 h7)
    (cut6_0_z_8s r 1 h5)
    (cut6_2_z_us r 1 0 h19)
    (cut6_1_z_us r 1 2 h22)
    (cut6_8_z_us r 1 6 h14)
    (cut8_0_z_us r 6 8 h24)
    (cut8_2_z_us r 6 0 h18)
    (cut8_1_z_us r 6 2 h21)
    (cut8_6_z_us r 6 1 h15)

theorem seed23038 (r : Model) : Yes (asgn r) (seeds 23038) :=
  moveClause r 23038 (sparseMask 0x5b01c00223029902d4033103a703e20719072f079e090109610a2b0a5d0a5f309f30a130a530a7313d313f314131433145) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6606 r) rfl
  let h6 := neg h (eq6605 r) rfl
  let h7 := neg h (eq6604 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 2 1 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_9_us r 0 h12)
    (cut0_1_9_us r 2 h13)
    (cut0_6_9_us r 1 h9)
    (cut0_9_z_6s r 9 h8)
    (cut2_0_z_9s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_6_z_us r 0 1 h15)
    (cut2_9_z_6s r 0 h6)
    (cut1_0_z_9s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_6_z_us r 2 1 h16)
    (cut1_9_z_6s r 2 h7)
    (cut6_0_z_9s r 1 h5)
    (cut6_2_z_us r 1 0 h17)
    (cut6_1_z_us r 1 2 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_2_z_up r 6 0 h23)
    (cut9_1_z_up r 6 2 h22)
    (cut9_6_z_up r 6 1 h24)

theorem seed23039 (r : Model) : Yes (asgn r) (seeds 23039) :=
  moveClause r 23039 (sparseMask 0x6502230299033103a70719072f097509c70a2b0a5d0a5f30ab30ad30b130b331473149314b314d314f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6611 r) rfl
  let h6 := neg h (eq6610 r) rfl
  let h7 := neg h (eq6609 r) rfl
  let h8 := neg h (eq6608 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 0 2 1 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_2_10_us r 0 h12)
    (cut0_1_10_us r 2 h13)
    (cut0_6_10_us r 1 h9)
    (cut0_10_z_6s r 10 h8)
    (cut2_0_z_10s r 0 h10)
    (cut2_1_z_us r 0 2 h20)
    (cut2_6_z_us r 0 1 h15)
    (cut2_10_z_6s r 0 h6)
    (cut1_0_z_10s r 2 h11)
    (cut1_2_z_us r 2 0 h18)
    (cut1_6_z_us r 2 1 h16)
    (cut1_10_z_6s r 2 h7)
    (cut6_0_z_10s r 1 h5)
    (cut6_2_z_us r 1 0 h17)
    (cut6_1_z_us r 1 2 h19)
    (cut6_10_z_us r 1 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)

end ElevenFiveSAT
