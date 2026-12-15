import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27680 (r : Model) : Yes (asgn r) (seeds 27680) :=
  moveClause r 27680 (sparseMask 0x9300d903bd03d104d607f3084b08ef097d09cc09d00aa90b033177327d32a732a932ab3769377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7392 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 7 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h10)
    (cut3_2_10_7s r h5)
    (cut3_8_10_us r 2 h8)
    (cut3_10_z_8s r 10 h11)
    (cut7_3_z_10s r 3 h9)
    (cut7_2_z_us r 3 7 h17)
    (cut7_8_z_us r 3 2 h13)
    (cut7_10_z_8p r 3 h19)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut2_8_7_us r 2 h12)
    (cut2_10_7_8s r h7)
    (cut8_3_z_10p r 2 h18)
    (cut8_7_z_us r 2 3 h14)
    (cut8_2_z_us r 2 7 h16)
    (cut8_10_z_up r 2 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_7_z_up r 8 3)
    (cut10_2_z_up r 8 7)
    (cut10_8_z_up r 8 2)

theorem seed27681 (r : Model) : Yes (asgn r) (seeds 27681) :=
  moveClause r 27681 (sparseMask 0x9300c503bd03e204c504ea061b06d007f30856095709690aaf0b0331813235323932873289337d337f3553355537733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7126 r) rfl
  let h8 := neg h (eq7125 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 7 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h14)
    (cut3_2_5_7s r h7)
    (cut3_9_5_us r 2 h13)
    (cut3_5_z_9s r 5 h12)
    (cut7_3_z_us r 3 5 h19)
    (cut7_2_z_us r 3 7 h20)
    (cut7_9_z_us r 3 2 h16)
    (cut7_5_z_9s r 3 h9)
    (cut2_3_7_5s r h8)
    (cut2_7_z_us r 7 3 h18)
    (cut2_9_7_us r 2 h15)
    (cut2_5_7_9s r h6)
    (cut9_3_z_up r 2 5 h22)
    (cut9_7_z_up r 2 3 h24)
    (cut9_2_z_up r 2 7 h21)
    (cut9_5_z_up r 2 9 h23)
    (cut5_3_9_us r 5 h11)
    (cut5_7_9_us r 3 h10)
    (cut5_2_9_7s r h5)
    (cut5_9_z_us r 9 2 h17)

theorem seed27682 (r : Model) : Yes (asgn r) (seeds 27682) :=
  moveClause r 27682 (sparseMask 0x9300c903bd03e204c504ea06f9079e07f30856096109690aaf0b0331813249324d328b328d33f933fb364f365137773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7252 r) rfl
  let h8 := neg h (eq7251 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 7 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_2_6_7s r h7)
    (cut3_9_6_us r 2 h13)
    (cut3_6_z_9s r 6 h12)
    (cut7_3_z_us r 3 6 h19)
    (cut7_2_z_us r 3 7 h20)
    (cut7_9_z_us r 3 2 h16)
    (cut7_6_z_9s r 3 h9)
    (cut2_3_7_6s r h8)
    (cut2_7_z_us r 7 3 h18)
    (cut2_9_7_us r 2 h15)
    (cut2_6_7_9s r h6)
    (cut9_3_z_up r 2 6 h22)
    (cut9_7_z_up r 2 3 h24)
    (cut9_2_z_up r 2 7 h21)
    (cut9_6_z_up r 2 9 h23)
    (cut6_3_9_us r 6 h11)
    (cut6_7_9_us r 3 h10)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h17)

theorem seed27683 (r : Model) : Yes (asgn r) (seeds 27683) :=
  moveClause r 27683 (sparseMask 0x9300d103bd03d003e204d804ea07f3084a0856087308ee08f60969096e0aaf0b03318132773279327b329337573759377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 7 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_8_us r 3 h11)
    (cut3_2_8_7s r h6)
    (cut3_9_8_us r 2 h9)
    (cut3_8_z_9s r 8 h8)
    (cut7_3_z_8s r 3 h10)
    (cut7_2_z_us r 3 7 h15)
    (cut7_9_z_us r 3 2 h13)
    (cut7_8_z_9p r 3 h22)
    (cut2_3_7_8s r h7)
    (cut2_7_z_us r 7 3 h14)
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut9_3_z_up r 2 8 h19)
    (cut9_7_z_up r 2 3 h21)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut8_3_9_up r 8 h18)
    (cut8_7_9_up r 3 h20)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)

theorem seed27684 (r : Model) : Yes (asgn r) (seeds 27684) :=
  moveClause r 27684 (sparseMask 0x9300d903bd03e207f308560969098109ca0aaf0b033181329532a732a932ad377d377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 3 7 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h10)
    (cut3_2_10_7s r h5)
    (cut3_9_10_us r 2 h8)
    (cut3_10_z_9s r 10 h11)
    (cut7_3_z_10s r 3 h9)
    (cut7_2_z_us r 3 7 h15)
    (cut7_9_z_us r 3 2 h13)
    (cut7_10_z_9p r 3 h18)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h14)
    (cut2_9_7_us r 2 h12)
    (cut2_10_7_9s r h7)
    (cut9_3_z_10p r 2)
    (cut9_7_z_up r 2 3 h17)
    (cut9_2_z_up r 2 7 h16)
    (cut9_10_z_up r 2 9)
    (cut10_3_z_up r 9 10)
    (cut10_7_z_up r 9 3)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)

theorem seed27685 (r : Model) : Yes (asgn r) (seeds 27685) :=
  moveClause r 27685 (sparseMask 0x9300c503bd04c5062107f309bf09cd0ab30b03318b3235323b329f32a1339133933553355537873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7126 r) rfl
  let h8 := neg h (eq7125 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 7 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h14)
    (cut3_2_5_7s r h7)
    (cut3_10_5_us r 2 h13)
    (cut3_5_z_10s r 5 h12)
    (cut7_3_z_us r 3 5 h19)
    (cut7_2_z_us r 3 7 h20)
    (cut7_10_z_us r 3 2 h16)
    (cut7_5_z_10s r 3 h9)
    (cut2_3_7_5s r h8)
    (cut2_7_z_us r 7 3 h18)
    (cut2_10_7_us r 2 h15)
    (cut2_5_7_10s r h6)
    (cut10_3_z_up r 2 5)
    (cut10_7_z_up r 2 3)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut5_3_10_us r 5 h11)
    (cut5_7_10_us r 3 h10)
    (cut5_2_10_7s r h5)
    (cut5_10_z_us r 10 2 h17)

theorem seed27686 (r : Model) : Yes (asgn r) (seeds 27686) :=
  moveClause r 27686 (sparseMask 0x9300c903bd04c506ff07f309c709cd0ab30b03318b3249324f32a332a534073409364f3651378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7252 r) rfl
  let h8 := neg h (eq7251 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 7 2 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_2_6_7s r h7)
    (cut3_10_6_us r 2 h13)
    (cut3_6_z_10s r 6 h12)
    (cut7_3_z_us r 3 6 h19)
    (cut7_2_z_us r 3 7 h20)
    (cut7_10_z_us r 3 2 h16)
    (cut7_6_z_10s r 3 h9)
    (cut2_3_7_6s r h8)
    (cut2_7_z_us r 7 3 h18)
    (cut2_10_7_us r 2 h15)
    (cut2_6_7_10s r h6)
    (cut10_3_z_up r 2 6)
    (cut10_7_z_up r 2 3)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut6_3_10_us r 6 h11)
    (cut6_7_10_us r 3 h10)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h17)

theorem seed27687 (r : Model) : Yes (asgn r) (seeds 27687) :=
  moveClause r 27687 (sparseMask 0xc501070145018f049704c505c70625066d06af07cb081b082d09fd0b030b813073307930bf30c1323532c532c7359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 7 4 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h9)
    (cut3_4_5_7s r h6)
    (cut3_0_5_us r 4 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut7_3_z_us r 3 5 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut7_0_z_us r 3 4 h23)
    (cut7_5_z_us r 3 0 h17)
    (cut4_3_7_5s r h5)
    (cut4_7_z_us r 7 3 h15)
    (cut4_0_7_us r 4 h10)
    (cut4_5_7_us r 0 h8)
    (cut0_3_z_5s r 4 h13)
    (cut0_7_z_us r 4 3 h16)
    (cut0_4_z_7s r 4 h11)
    (cut0_5_z_us r 4 0 h19)
    (cut5_3_z_us r 0 5 h22)
    (cut5_7_z_us r 0 3 h14)
    (cut5_4_z_7s r 0 h7)
    (cut5_0_z_us r 0 4 h24)

theorem seed27688 (r : Model) : Yes (asgn r) (seeds 27688) :=
  moveClause r 27688 (sparseMask 0xc90107016d018f04af04c505c707030745078107cb081b083d09fd0b030bc7307f308530bf30c1324932c932cb36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7288 r) rfl
  let h6 := neg h (eq7287 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 7 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h9)
    (cut3_4_6_7s r h6)
    (cut3_0_6_us r 4 h12)
    (cut3_6_z_us r 6 0 h18)
    (cut7_3_z_us r 3 6 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut7_0_z_us r 3 4 h23)
    (cut7_6_z_us r 3 0 h17)
    (cut4_3_7_6s r h5)
    (cut4_7_z_us r 7 3 h15)
    (cut4_0_7_us r 4 h10)
    (cut4_6_7_us r 0 h8)
    (cut0_3_z_6s r 4 h13)
    (cut0_7_z_us r 4 3 h16)
    (cut0_4_z_7s r 4 h11)
    (cut0_6_z_us r 4 0 h19)
    (cut6_3_z_us r 0 6 h22)
    (cut6_7_z_us r 0 3 h14)
    (cut6_4_z_7s r 0 h7)
    (cut6_0_z_us r 0 4 h24)

theorem seed27689 (r : Model) : Yes (asgn r) (seeds 27689) :=
  moveClause r 27689 (sparseMask 0xc90107029902af04af04c505c707190745078107df081b083d0a2b0b030b25311131153159315d324932c932cb36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7288 r) rfl
  let h6 := neg h (eq7287 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 7 4 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h9)
    (cut3_4_6_7s r h6)
    (cut3_1_6_us r 4 h12)
    (cut3_6_z_us r 6 1 h18)
    (cut7_3_z_us r 3 6 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut7_1_z_us r 3 4 h23)
    (cut7_6_z_us r 3 1 h17)
    (cut4_3_7_6s r h5)
    (cut4_7_z_us r 7 3 h15)
    (cut4_1_7_us r 4 h10)
    (cut4_6_7_us r 1 h8)
    (cut1_3_z_6s r 4 h13)
    (cut1_7_z_us r 4 3 h16)
    (cut1_4_z_7s r 4 h11)
    (cut1_6_z_us r 4 1 h19)
    (cut6_3_z_us r 1 6 h22)
    (cut6_7_z_us r 1 3 h14)
    (cut6_4_z_7s r 1 h7)
    (cut6_1_z_us r 1 4 h24)

theorem seed27690 (r : Model) : Yes (asgn r) (seeds 27690) :=
  moveClause r 27690 (sparseMask 0x41304d9051505c705db06af06c1081b082d084b086508d508ef0b030b4d3237326f32713277327932c532c735d937933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 7 4 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h11)
    (cut3_4_8_7s r h6)
    (cut3_5_8_us r 4 h13)
    (cut3_8_z_5s r 8 h14)
    (cut7_3_z_8s r 3 h10)
    (cut7_4_z_us r 3 7 h23)
    (cut7_5_z_us r 3 4 h21)
    (cut7_8_z_us r 3 5 h15)
    (cut4_3_7_8s r h5)
    (cut4_7_z_us r 7 3 h19)
    (cut4_5_7_us r 4 h9)
    (cut4_8_7_5s r h7)
    (cut5_3_z_8s r 4 h12)
    (cut5_7_z_us r 4 3 h18)
    (cut5_4_z_7s r 4 h8)
    (cut5_8_z_us r 4 5 h16)
    (cut8_3_z_us r 5 8 h24)
    (cut8_7_z_us r 5 3 h17)
    (cut8_4_z_us r 5 7 h22)
    (cut8_5_z_us r 5 4 h20)

theorem seed27691 (r : Model) : Yes (asgn r) (seeds 27691) :=
  moveClause r 27691 (sparseMask 0x41904ea051505c705ec06af06d0081b082d085608fd095709690b030b4d323932873289328f329132c532c735db37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h11)
    (cut3_4_9_7s r h6)
    (cut3_5_9_us r 4 h13)
    (cut3_9_z_5s r 9 h14)
    (cut7_3_z_9s r 3 h10)
    (cut7_4_z_us r 3 7 h20)
    (cut7_5_z_us r 3 4 h19)
    (cut7_9_z_us r 3 5 h15)
    (cut4_3_7_9s r h5)
    (cut4_7_z_us r 7 3 h18)
    (cut4_5_7_us r 4 h9)
    (cut4_9_7_5s r h7)
    (cut5_3_z_9s r 4 h12)
    (cut5_7_z_us r 4 3 h17)
    (cut5_4_z_7s r 4 h8)
    (cut5_9_z_us r 4 5 h16)
    (cut9_3_z_up r 5 9 h21)
    (cut9_7_z_up r 5 3 h24)
    (cut9_4_z_up r 5 7 h22)
    (cut9_5_z_up r 5 4 h23)

theorem seed27692 (r : Model) : Yes (asgn r) (seeds 27692) :=
  moveClause r 27692 (sparseMask 0x41f051505c706af081b082d097109bf09cd0b030b4d323b329f32a132a732a932c532c735dd37b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 7 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_4_10_7s r h6)
    (cut3_5_10_us r 4 h13)
    (cut3_10_z_5s r 10 h14)
    (cut7_3_z_10s r 3 h10)
    (cut7_4_z_us r 3 7 h20)
    (cut7_5_z_us r 3 4 h19)
    (cut7_10_z_us r 3 5 h15)
    (cut4_3_7_10s r h5)
    (cut4_7_z_us r 7 3 h18)
    (cut4_5_7_us r 4 h9)
    (cut4_10_7_5s r h7)
    (cut5_3_z_10s r 4 h12)
    (cut5_7_z_us r 4 3 h17)
    (cut5_4_z_7s r 4 h8)
    (cut5_10_z_us r 4 5 h16)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut10_4_z_up r 5 7)
    (cut10_5_z_up r 5 4)

theorem seed27693 (r : Model) : Yes (asgn r) (seeds 27693) :=
  moveClause r 27693 (sparseMask 0x41304d9051505c705db07810791081b083d084b086908e308ef0b030b59324b327332753277327932c932cb36d337933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq7317 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 7 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h11)
    (cut3_4_8_7s r h6)
    (cut3_6_8_us r 4 h13)
    (cut3_8_z_6s r 8 h14)
    (cut7_3_z_8s r 3 h10)
    (cut7_4_z_us r 3 7 h23)
    (cut7_6_z_us r 3 4 h21)
    (cut7_8_z_us r 3 6 h15)
    (cut4_3_7_8s r h5)
    (cut4_7_z_us r 7 3 h19)
    (cut4_6_7_us r 4 h9)
    (cut4_8_7_6s r h7)
    (cut6_3_z_8s r 4 h12)
    (cut6_7_z_us r 4 3 h18)
    (cut6_4_z_7s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_3_z_us r 6 8 h24)
    (cut8_7_z_us r 6 3 h17)
    (cut8_4_z_us r 6 7 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed27694 (r : Model) : Yes (asgn r) (seeds 27694) :=
  moveClause r 27694 (sparseMask 0x41904ea051505c705ec0781079e081b083d08560901096109690b030b59324d328b328d328f329132c932cb36d537a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7318 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h11)
    (cut3_4_9_7s r h6)
    (cut3_6_9_us r 4 h13)
    (cut3_9_z_6s r 9 h14)
    (cut7_3_z_9s r 3 h10)
    (cut7_4_z_us r 3 7 h20)
    (cut7_6_z_us r 3 4 h19)
    (cut7_9_z_us r 3 6 h15)
    (cut4_3_7_9s r h5)
    (cut4_7_z_us r 7 3 h18)
    (cut4_6_7_us r 4 h9)
    (cut4_9_7_6s r h7)
    (cut6_3_z_9s r 4 h12)
    (cut6_7_z_us r 4 3 h17)
    (cut6_4_z_7s r 4 h8)
    (cut6_9_z_us r 4 6 h16)
    (cut9_3_z_up r 6 9 h21)
    (cut9_7_z_up r 6 3 h24)
    (cut9_4_z_up r 6 7 h22)
    (cut9_6_z_up r 6 4 h23)

theorem seed27695 (r : Model) : Yes (asgn r) (seeds 27695) :=
  moveClause r 27695 (sparseMask 0x41f051505c70781081b083d097509c709cd0b030b59324f32a332a532a732a932c932cb36d737b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 7 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_4_10_7s r h6)
    (cut3_6_10_us r 4 h13)
    (cut3_10_z_6s r 10 h14)
    (cut7_3_z_10s r 3 h10)
    (cut7_4_z_us r 3 7 h20)
    (cut7_6_z_us r 3 4 h19)
    (cut7_10_z_us r 3 6 h15)
    (cut4_3_7_10s r h5)
    (cut4_7_z_us r 7 3 h18)
    (cut4_6_7_us r 4 h9)
    (cut4_10_7_6s r h7)
    (cut6_3_z_10s r 4 h12)
    (cut6_7_z_us r 4 3 h17)
    (cut6_4_z_7s r 4 h8)
    (cut6_10_z_us r 4 6 h16)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)

theorem seed27696 (r : Model) : Yes (asgn r) (seeds 27696) :=
  moveClause r 27696 (sparseMask 0xc5010704c504d905c705db061506c1081b084b08d508ef0b030b6b32353237326f327132cd3369336b359f35a137c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq7164 r) rfl
  let h8 := neg h (eq7163 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 7 4 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h15)
    (cut3_4_5_7s r h8)
    (cut3_8_5_us r 4 h14)
    (cut3_5_z_8s r 5 h13)
    (cut7_3_z_us r 3 5 h24)
    (cut7_4_z_us r 3 7 h22)
    (cut7_8_z_us r 3 4 h16)
    (cut7_5_z_8s r 3 h9)
    (cut4_3_7_5s r h7)
    (cut4_7_z_us r 7 3 h19)
    (cut4_8_7_us r 4 h11)
    (cut4_5_7_8s r h6)
    (cut8_3_z_us r 4 5 h23)
    (cut8_7_z_us r 4 3 h18)
    (cut8_4_z_us r 4 7 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut5_3_8_us r 5 h12)
    (cut5_7_8_us r 3 h10)
    (cut5_4_8_7s r h5)
    (cut5_8_z_us r 8 4 h17)

theorem seed27697 (r : Model) : Yes (asgn r) (seeds 27697) :=
  moveClause r 27697 (sparseMask 0xc9010704c504d905c705db06f30791081b084b08e308ef0b030b6b3249324b3273327532cd33eb33ed3697369937c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7288 r) rfl
  let h8 := neg h (eq7287 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 7 4 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_6_us r 3 h15)
    (cut3_4_6_7s r h8)
    (cut3_8_6_us r 4 h14)
    (cut3_6_z_8s r 6 h13)
    (cut7_3_z_us r 3 6 h24)
    (cut7_4_z_us r 3 7 h22)
    (cut7_8_z_us r 3 4 h16)
    (cut7_6_z_8s r 3 h9)
    (cut4_3_7_6s r h7)
    (cut4_7_z_us r 7 3 h19)
    (cut4_8_7_us r 4 h11)
    (cut4_6_7_8s r h6)
    (cut8_3_z_us r 4 6 h23)
    (cut8_7_z_us r 4 3 h18)
    (cut8_4_z_us r 4 7 h21)
    (cut8_6_z_us r 4 8 h20)
    (cut6_3_8_us r 6 h12)
    (cut6_7_8_us r 3 h10)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h17)

theorem seed27698 (r : Model) : Yes (asgn r) (seeds 27698) :=
  moveClause r 27698 (sparseMask 0x41904d804ea051505c705db05ec081b084b085608ef08f609090968096e0b030b6b327b328f3291329332cd37a337a537cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h11)
    (cut3_4_9_7s r h7)
    (cut3_8_9_us r 4 h9)
    (cut3_9_z_8s r 9 h12)
    (cut7_3_z_9s r 3 h10)
    (cut7_4_z_us r 3 7 h17)
    (cut7_8_z_us r 3 4 h13)
    (cut7_9_z_8p r 3 h23)
    (cut4_3_7_9s r h6)
    (cut4_7_z_us r 7 3 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_9_7_8s r h5)
    (cut8_3_z_9p r 4 h18)
    (cut8_7_z_us r 4 3 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_9_z_up r 4 8 h24)
    (cut9_3_z_up r 8 9 h19)
    (cut9_7_z_up r 8 3 h21)
    (cut9_4_z_up r 8 7 h20)
    (cut9_8_z_up r 8 4 h22)

theorem seed27699 (r : Model) : Yes (asgn r) (seeds 27699) :=
  moveClause r 27699 (sparseMask 0x41f04d6051505c705db081b084b08ef097d09cc09d00b030b6b327d32a732a932ab32cd37b337b537cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_4_10_7s r h7)
    (cut3_8_10_us r 4 h9)
    (cut3_10_z_8s r 10 h12)
    (cut7_3_z_10s r 3 h10)
    (cut7_4_z_us r 3 7 h17)
    (cut7_8_z_us r 3 4 h13)
    (cut7_10_z_8p r 3 h19)
    (cut4_3_7_10s r h6)
    (cut4_7_z_us r 7 3 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_10_7_8s r h5)
    (cut8_3_z_10p r 4 h18)
    (cut8_7_z_us r 4 3 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_7_z_up r 8 3)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed27700 (r : Model) : Yes (asgn r) (seeds 27700) :=
  moveClause r 27700 (sparseMask 0x41304d804ea051505c705da05ec081b084a0856087308ee08f60969096e0b030b7132773279327b329332cf3793379537d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_8_us r 3 h12)
    (cut3_4_8_7s r h7)
    (cut3_9_8_us r 4 h10)
    (cut3_8_z_9s r 8 h9)
    (cut7_3_z_8s r 3 h11)
    (cut7_4_z_us r 3 7 h15)
    (cut7_9_z_us r 3 4 h13)
    (cut7_8_z_9p r 3 h22)
    (cut4_3_7_8s r h6)
    (cut4_7_z_us r 7 3 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_8_7_9s r h5)
    (cut9_3_z_up r 4 8 h17)
    (cut9_7_z_up r 4 3 h21)
    (cut9_4_z_up r 4 7 h19)
    (cut9_8_z_up r 4 9 h23)
    (cut8_3_9_up r 8 h16)
    (cut8_7_9_up r 3 h20)
    (cut8_4_9_up r 7 h18)
    (cut8_9_z_up r 9 4 h24)

theorem seed27701 (r : Model) : Yes (asgn r) (seeds 27701) :=
  moveClause r 27701 (sparseMask 0xd1010704d804ea05c705da05ec081b084a0856087308ee08f60969096e0b030b7132773279327b329332cf3793379537d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 7 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_8_us r 3 h12)
    (cut3_4_8_7s r h7)
    (cut3_9_8_us r 4 h10)
    (cut3_8_z_9s r 8 h9)
    (cut7_3_z_8s r 3 h11)
    (cut7_4_z_us r 3 7 h15)
    (cut7_9_z_us r 3 4 h13)
    (cut7_8_z_9p r 3 h22)
    (cut4_3_7_8s r h6)
    (cut4_7_z_us r 7 3 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_8_7_9s r h5)
    (cut9_3_z_up r 4 8 h17)
    (cut9_7_z_up r 4 3 h21)
    (cut9_4_z_up r 4 7 h19)
    (cut9_8_z_up r 4 9 h23)
    (cut8_3_9_up r 8 h16)
    (cut8_7_9_up r 3 h20)
    (cut8_4_9_up r 7 h18)
    (cut8_9_z_up r 9 4 h24)

theorem seed27702 (r : Model) : Yes (asgn r) (seeds 27702) :=
  moveClause r 27702 (sparseMask 0x41f051505c705ec081b08560969098109ca0b030b71329532a732a932ad32cf37b337b537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 7 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_4_10_7s r h7)
    (cut3_9_10_us r 4 h9)
    (cut3_10_z_9s r 10 h12)
    (cut7_3_z_10s r 3 h10)
    (cut7_4_z_us r 3 7 h15)
    (cut7_9_z_us r 3 4 h13)
    (cut7_10_z_9p r 3 h18)
    (cut4_3_7_10s r h6)
    (cut4_7_z_us r 7 3 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_10_7_9s r h5)
    (cut9_3_z_10p r 4)
    (cut9_7_z_up r 4 3 h17)
    (cut9_4_z_up r 4 7 h16)
    (cut9_10_z_up r 4 9)
    (cut10_3_z_up r 9 10)
    (cut10_7_z_up r 9 3)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

theorem seed27703 (r : Model) : Yes (asgn r) (seeds 27703) :=
  moveClause r 27703 (sparseMask 0x40104c5051505c70621081b09bf09cd0b030b753235323b329f32a132d133913393359f35a137db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7164 r) rfl
  let h8 := neg h (eq7163 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 7 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h15)
    (cut3_4_5_7s r h8)
    (cut3_10_5_us r 4 h14)
    (cut3_5_z_10s r 5 h13)
    (cut7_3_z_us r 3 5 h20)
    (cut7_4_z_us r 3 7 h19)
    (cut7_10_z_us r 3 4 h16)
    (cut7_5_z_10s r 3 h9)
    (cut4_3_7_5s r h7)
    (cut4_7_z_us r 7 3 h18)
    (cut4_10_7_us r 4 h11)
    (cut4_5_7_10s r h6)
    (cut10_3_z_up r 4 5)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h12)
    (cut5_7_10_us r 3 h10)
    (cut5_4_10_7s r h5)
    (cut5_10_z_us r 10 4 h17)

theorem seed27704 (r : Model) : Yes (asgn r) (seeds 27704) :=
  moveClause r 27704 (sparseMask 0x41304d6051505c705d8081b0848087908ec09cd09d00b030b7532773279327d32ab32d13793379537e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_8_us r 3 h12)
    (cut3_4_8_7s r h7)
    (cut3_10_8_us r 4 h10)
    (cut3_8_z_10s r 8 h9)
    (cut7_3_z_8s r 3 h11)
    (cut7_4_z_us r 3 7 h15)
    (cut7_10_z_us r 3 4 h13)
    (cut7_8_z_10p r 3 h19)
    (cut4_3_7_8s r h6)
    (cut4_7_z_us r 7 3 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_8_7_10s r h5)
    (cut10_3_z_up r 4 8)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h16)
    (cut8_7_10_up r 3 h18)
    (cut8_4_10_up r 7 h17)
    (cut8_10_z_up r 10 4 h20)

theorem seed27705 (r : Model) : Yes (asgn r) (seeds 27705) :=
  moveClause r 27705 (sparseMask 0x419051505c7081b090f096609cd0b030b75328f3291329532ad32d137a337a537e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6771 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 7 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_9_us r 3 h12)
    (cut3_4_9_7s r h7)
    (cut3_10_9_us r 4 h10)
    (cut3_9_z_10s r 9 h9)
    (cut7_3_z_9s r 3 h11)
    (cut7_4_z_us r 3 7 h15)
    (cut7_10_z_us r 3 4 h13)
    (cut7_9_z_10p r 3 h16)
    (cut4_3_7_9s r h6)
    (cut4_7_z_us r 7 3 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_9_7_10s r h5)
    (cut10_3_z_up r 4 9)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)

theorem seed27706 (r : Model) : Yes (asgn r) (seeds 27706) :=
  moveClause r 27706 (sparseMask 0x3300c90135016d018f04af04c506af07450781082d083d0b030bc730e130e930eb30f132493317331933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6840 r) rfl
  let h10 := neg h (eq6839 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 7 5 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h11)
    (cut3_5_6_7s r h6)
    (cut3_0_6_5s r h9)
    (cut3_6_z_us r 6 0 h19)
    (cut7_3_z_us r 3 6 h21)
    (cut7_5_z_us r 3 7 h20)
    (cut7_0_z_us r 3 5 h23)
    (cut7_6_z_us r 3 0 h18)
    (cut5_3_7_6s r h5)
    (cut5_7_z_us r 7 3 h17)
    (cut5_0_7_us r 5 h12)
    (cut5_6_7_us r 0 h8)
    (cut0_3_5_6s r h10)
    (cut0_7_5_us r 3 h13)
    (cut0_5_z_7s r 5 h14)
    (cut0_6_5_us r 0 h15)
    (cut6_3_z_us r 0 6 h22)
    (cut6_7_z_us r 0 3 h16)
    (cut6_5_z_7s r 0 h7)
    (cut6_0_z_us r 0 5 h24)

theorem seed27707 (r : Model) : Yes (asgn r) (seeds 27707) :=
  moveClause r 27707 (sparseMask 0xc9013501df029902af04af04c506af07450781082d083d0a2b0b0330e330ed3161316532493351335334e334e5369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq7070 r) rfl
  let h8 := neg h (eq7069 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 7 5 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h11)
    (cut3_5_6_7s r h6)
    (cut3_1_6_5s r h7)
    (cut3_6_z_us r 6 1 h19)
    (cut7_3_z_us r 3 6 h21)
    (cut7_5_z_us r 3 7 h20)
    (cut7_1_z_us r 3 5 h23)
    (cut7_6_z_us r 3 1 h18)
    (cut5_3_7_6s r h5)
    (cut5_7_z_us r 7 3 h17)
    (cut5_1_7_us r 5 h12)
    (cut5_6_7_us r 1 h10)
    (cut1_3_5_6s r h8)
    (cut1_7_5_us r 3 h14)
    (cut1_5_z_7s r 5 h13)
    (cut1_6_5_us r 1 h15)
    (cut6_3_z_us r 1 6 h22)
    (cut6_7_z_us r 1 3 h16)
    (cut6_5_z_7s r 1 h9)
    (cut6_1_z_us r 1 5 h24)

theorem seed27708 (r : Model) : Yes (asgn r) (seeds 27708) :=
  moveClause r 27708 (sparseMask 0x41f050905c7060f06af082d09a909cd0b030b7532a732a932b132b732c532c7335f35c335c537b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6783 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 7 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h15)
    (cut3_5_10_7s r h6)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h17)
    (cut7_3_z_10s r 3 h14)
    (cut7_5_z_us r 3 7 h19)
    (cut7_4_z_us r 3 5 h20)
    (cut7_10_z_us r 3 4 h16)
    (cut5_3_7_10s r h5)
    (cut5_7_z_us r 7 3 h18)
    (cut5_4_7_us r 5 h10)
    (cut5_10_7_us r 4 h9)
    (cut4_3_5_10s r h7)
    (cut4_7_5_us r 3 h13)
    (cut4_5_z_7s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_5_z_up r 4 7)
    (cut10_4_z_up r 4 5)

theorem seed27709 (r : Model) : Yes (asgn r) (seeds 27709) :=
  moveClause r 27709 (sparseMask 0x41f060f06af06e70781082d083d097509c709cd0b03324f32a532a732a93351335335c736fb37b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq7183 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6783 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 3 7 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h12)
    (cut3_5_10_7s r h6)
    (cut3_6_10_5s r h8)
    (cut3_10_z_6s r 10 h14)
    (cut7_3_z_10s r 3 h11)
    (cut7_5_z_us r 3 7 h20)
    (cut7_6_z_us r 3 5 h19)
    (cut7_10_z_us r 3 6 h15)
    (cut5_3_7_10s r h5)
    (cut5_7_z_us r 7 3 h18)
    (cut5_6_7_us r 5 h10)
    (cut5_10_7_6s r h7)
    (cut6_3_z_10s r 5 h13)
    (cut6_7_z_us r 5 3 h17)
    (cut6_5_z_7s r 5 h9)
    (cut6_10_z_us r 5 6 h16)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed27710 (r : Model) : Yes (asgn r) (seeds 27710) :=
  moveClause r 27710 (sparseMask 0x41904d804ea060f06af06c106d0082d084b0856086508ef08f609090968096e0b03327b328f3291335735bf37a737a937eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7179 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h11)
    (cut3_5_9_7s r h7)
    (cut3_8_9_5s r h8)
    (cut3_9_z_8s r 9 h12)
    (cut7_3_z_9s r 3 h10)
    (cut7_5_z_us r 3 7 h17)
    (cut7_8_z_us r 3 5 h13)
    (cut7_9_z_8p r 3 h23)
    (cut5_3_7_9s r h6)
    (cut5_7_z_us r 7 3 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_9_7_8s r h5)
    (cut8_3_z_9p r 5 h18)
    (cut8_7_z_us r 5 3 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_9_z_up r 5 8 h24)
    (cut9_3_z_up r 8 9 h19)
    (cut9_7_z_up r 8 3 h21)
    (cut9_5_z_up r 8 7 h20)
    (cut9_8_z_up r 8 5 h22)

theorem seed27711 (r : Model) : Yes (asgn r) (seeds 27711) :=
  moveClause r 27711 (sparseMask 0x41f04d6060f06af06c1082d084b086508ef097d09cc09d00b03327d32a732a9335735cb37b737b937ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq7185 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_5_10_7s r h7)
    (cut3_8_10_5s r h8)
    (cut3_10_z_8s r 10 h12)
    (cut7_3_z_10s r 3 h10)
    (cut7_5_z_us r 3 7 h17)
    (cut7_8_z_us r 3 5 h13)
    (cut7_10_z_8p r 3 h19)
    (cut5_3_7_10s r h6)
    (cut5_7_z_us r 7 3 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h5)
    (cut8_3_z_10p r 5 h18)
    (cut8_7_z_us r 5 3 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut10_3_z_up r 8 10)
    (cut10_7_z_up r 8 3)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed27712 (r : Model) : Yes (asgn r) (seeds 27712) :=
  moveClause r 27712 (sparseMask 0x41f060f06af06d0082d085608fd0969098109ca0b03329532a732a9335b35cd37b737b937f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq7186 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 7 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_5_10_7s r h7)
    (cut3_9_10_5s r h8)
    (cut3_10_z_9s r 10 h12)
    (cut7_3_z_10s r 3 h10)
    (cut7_5_z_us r 3 7 h15)
    (cut7_9_z_us r 3 5 h13)
    (cut7_10_z_9p r 3 h18)
    (cut5_3_7_10s r h6)
    (cut5_7_z_us r 7 3 h14)
    (cut5_9_7_us r 5 h9)
    (cut5_10_7_9s r h5)
    (cut9_3_z_10p r 5)
    (cut9_7_z_up r 5 3 h17)
    (cut9_5_z_up r 5 7 h16)
    (cut9_10_z_up r 5 9)
    (cut10_3_z_up r 9 10)
    (cut10_7_z_up r 9 3)
    (cut10_5_z_up r 9 7)
    (cut10_9_z_up r 9 5)

theorem seed27713 (r : Model) : Yes (asgn r) (seeds 27713) :=
  moveClause r 27713 (sparseMask 0x419060f06af082d090f0966097109cd0b03328f329132ad335f35c137a737a937fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7180 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6771 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 7 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_9_us r 3 h12)
    (cut3_5_9_7s r h7)
    (cut3_10_9_5s r h8)
    (cut3_9_z_10s r 9 h10)
    (cut7_3_z_9s r 3 h11)
    (cut7_5_z_us r 3 7 h15)
    (cut7_10_z_us r 3 5 h13)
    (cut7_9_z_10p r 3 h16)
    (cut5_3_7_9s r h6)
    (cut5_7_z_us r 7 3 h14)
    (cut5_10_7_us r 5 h9)
    (cut5_9_7_10s r h5)
    (cut10_3_z_up r 5 9)
    (cut10_7_z_up r 5 3)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)

theorem seed27714 (r : Model) : Yes (asgn r) (seeds 27714) :=
  moveClause r 27714 (sparseMask 0x3d00c5015d018f049704c5066d06af0781082d083d0b030b8130df30e73129312b31313235325f331733193351335335a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6840 r) rfl
  let h9 := neg h (eq6839 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 7 6 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h11)
    (cut3_6_5_7s r h5)
    (cut3_0_5_6s r h8)
    (cut3_5_z_us r 5 0 h21)
    (cut7_3_z_us r 3 5 h22)
    (cut7_6_z_us r 3 7 h19)
    (cut7_0_z_us r 3 6 h24)
    (cut7_5_z_us r 3 0 h20)
    (cut6_3_7_us r 5 h10)
    (cut6_7_z_us r 7 3 h17)
    (cut6_0_7_us r 6 h12)
    (cut6_5_7_us r 0 h6)
    (cut0_3_6_5s r h9)
    (cut0_7_6_us r 3 h13)
    (cut0_6_z_7s r 6 h14)
    (cut0_5_6_us r 0 h16)
    (cut5_3_z_us r 0 5 h23)
    (cut5_7_z_us r 0 3 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_0_z_6s r 0 h15)

theorem seed27715 (r : Model) : Yes (asgn r) (seeds 27715) :=
  moveClause r 27715 (sparseMask 0x3d00d1015d018f01ab04d907810791083d084b08b308ef0b030c4d3129312b313131353277327933b133b333df379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6917 r) rfl
  let h9 := neg h (eq6916 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 7 6 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h11)
    (cut3_6_8_7s r h6)
    (cut3_0_8_6s r h8)
    (cut3_8_z_us r 8 0 h17)
    (cut7_3_z_8s r 3 h10)
    (cut7_6_z_us r 3 7 h21)
    (cut7_0_z_us r 3 6 h24)
    (cut7_8_z_us r 3 0 h16)
    (cut6_3_7_8s r h5)
    (cut6_7_z_us r 7 3 h19)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut0_3_6_8s r h9)
    (cut0_7_6_us r 3 h14)
    (cut0_6_z_7s r 6 h15)
    (cut0_8_6_us r 0 h12)
    (cut8_3_z_us r 0 8 h22)
    (cut8_7_z_us r 0 3 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut8_0_z_us r 0 6 h23)

theorem seed27716 (r : Model) : Yes (asgn r) (seeds 27716) :=
  moveClause r 27716 (sparseMask 0xc5015d01e502af049704c5066d06af0781082d083d0a1d0b0331213125312d3169316d3235325f3351335334e334e535a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq7070 r) rfl
  let h7 := neg h (eq7069 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 6 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_5_us r 3 h11)
    (cut3_6_5_7s r h5)
    (cut3_1_5_6s r h6)
    (cut3_5_z_us r 5 1 h21)
    (cut7_3_z_us r 3 5 h22)
    (cut7_6_z_us r 3 7 h19)
    (cut7_1_z_us r 3 6 h24)
    (cut7_5_z_us r 3 1 h20)
    (cut6_3_7_us r 5 h10)
    (cut6_7_z_us r 7 3 h17)
    (cut6_1_7_us r 6 h12)
    (cut6_5_7_us r 1 h8)
    (cut1_3_6_5s r h7)
    (cut1_7_6_us r 3 h14)
    (cut1_6_z_7s r 6 h13)
    (cut1_5_6_us r 1 h16)
    (cut5_3_z_us r 1 5 h23)
    (cut5_7_z_us r 1 3 h18)
    (cut5_6_z_7s r 1 h9)
    (cut5_1_z_6s r 1 h15)

theorem seed27717 (r : Model) : Yes (asgn r) (seeds 27717) :=
  moveClause r 27717 (sparseMask 0xd9015d01e502af0781083d09a909cd0a4d0b03312d314b3169316d32a732a933e7363d363f37bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7243 r) rfl
  let h8 := neg h (eq7242 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 7 6 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h11)
    (cut3_6_10_7s r h6)
    (cut3_1_10_6s r h7)
    (cut3_10_z_us r 10 1 h17)
    (cut7_3_z_10s r 3 h10)
    (cut7_6_z_us r 3 7 h19)
    (cut7_1_z_us r 3 6 h20)
    (cut7_10_z_us r 3 1 h16)
    (cut6_3_7_10s r h5)
    (cut6_7_z_us r 7 3 h18)
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut1_3_6_10s r h8)
    (cut1_7_6_us r 3 h15)
    (cut1_6_z_7s r 6 h13)
    (cut1_10_6_us r 1 h14)
    (cut10_3_z_up r 1 10)
    (cut10_7_z_up r 1 3)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)

theorem seed27718 (r : Model) : Yes (asgn r) (seeds 27718) :=
  moveClause r 27718 (sparseMask 0x41304d9050f05c705db06ed07810791083d084b08b308ef0b030b6b3277327932bd32bf32c932cb33df36a536a7379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6760 r) rfl
  let h15 := neg h (eq6759 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 7 6 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h15)
    (cut3_6_8_7s r h6)
    (cut3_4_8_6s r h8)
    (cut3_8_z_us r 8 4 h17)
    (cut7_3_z_8s r 3 h14)
    (cut7_6_z_us r 3 7 h21)
    (cut7_4_z_us r 3 6 h23)
    (cut7_8_z_us r 3 4 h16)
    (cut6_3_7_8s r h5)
    (cut6_7_z_us r 7 3 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_8_7_us r 4 h9)
    (cut4_3_6_8s r h7)
    (cut4_7_6_us r 3 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_8_6_us r 4 h12)
    (cut8_3_z_us r 4 8 h24)
    (cut8_7_z_us r 4 3 h18)
    (cut8_6_z_us r 4 7 h20)
    (cut8_4_z_us r 4 6 h22)

theorem seed27719 (r : Model) : Yes (asgn r) (seeds 27719) :=
  moveClause r 27719 (sparseMask 0x41904ea050f05c705ec06ed0781079e083d0856093d09690b030b71328f329132bd32c132c932cb33e336b336b537ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7302 r) rfl
  let h8 := neg h (eq7301 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6771 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h15)
    (cut3_6_9_7s r h6)
    (cut3_4_9_6s r h8)
    (cut3_9_z_us r 9 4 h17)
    (cut7_3_z_9s r 3 h14)
    (cut7_6_z_us r 3 7 h19)
    (cut7_4_z_us r 3 6 h20)
    (cut7_9_z_us r 3 4 h16)
    (cut6_3_7_9s r h5)
    (cut6_7_z_us r 7 3 h18)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h9)
    (cut4_3_6_9s r h7)
    (cut4_7_6_us r 3 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_3_z_up r 4 9 h21)
    (cut9_7_z_up r 4 3 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut9_4_z_up r 4 6 h22)

theorem seed27720 (r : Model) : Yes (asgn r) (seeds 27720) :=
  moveClause r 27720 (sparseMask 0x41f050f05c706ed0781083d09a909cd0b030b7532a732a932bd32c332c932cb33e736c136c337bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6783 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 3 7 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h15)
    (cut3_6_10_7s r h6)
    (cut3_4_10_6s r h8)
    (cut3_10_z_us r 10 4 h17)
    (cut7_3_z_10s r 3 h14)
    (cut7_6_z_us r 3 7 h19)
    (cut7_4_z_us r 3 6 h20)
    (cut7_10_z_us r 3 4 h16)
    (cut6_3_7_10s r h5)
    (cut6_7_z_us r 7 3 h18)
    (cut6_4_7_us r 6 h10)
    (cut6_10_7_us r 4 h9)
    (cut4_3_6_10s r h7)
    (cut4_7_6_us r 3 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_10_6_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_6_z_up r 4 7)
    (cut10_4_z_up r 4 6)

theorem seed27721 (r : Model) : Yes (asgn r) (seeds 27721) :=
  moveClause r 27721 (sparseMask 0x41f060906af06ed0781083d097109cd0b03323b32a732a93341334d3351335333e736c536c737bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7311 r) rfl
  let h8 := neg h (eq7310 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6783 r) rfl
  let h16 := neg h (eq6729 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 3 7 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h15)
    (cut3_6_10_7s r h6)
    (cut3_5_10_6s r h8)
    (cut3_10_z_5s r 10 h16)
    (cut7_3_z_10s r 3 h14)
    (cut7_6_z_us r 3 7 h19)
    (cut7_5_z_us r 3 6 h20)
    (cut7_10_z_us r 3 5 h17)
    (cut6_3_7_10s r h5)
    (cut6_7_z_us r 7 3 h18)
    (cut6_5_7_us r 6 h10)
    (cut6_10_7_us r 5 h9)
    (cut5_3_6_10s r h7)
    (cut5_7_6_us r 3 h13)
    (cut5_6_z_7s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)

theorem seed27722 (r : Model) : Yes (asgn r) (seeds 27722) :=
  moveClause r 27722 (sparseMask 0x4c504d9051b05db06ed078107910807083d084b086908ef0b030b41324b325d325f326b326d32bf32db32dd33df37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 7 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_z_us r 4 3 h19)
    (cut3_6_z_7s r 4 h14)
    (cut3_8_z_6s r 4 h15)
    (cut3_4_z_8s r 4 h12)
    (cut7_3_z_us r 3 4 h24)
    (cut7_6_z_us r 3 7 h21)
    (cut7_8_z_us r 3 6 h16)
    (cut7_4_z_8s r 3 h8)
    (cut6_3_7_us r 4 h13)
    (cut6_7_z_us r 7 3 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_4_7_8s r h5)
    (cut8_3_z_us r 6 4 h23)
    (cut8_7_z_us r 6 3 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_4_z_us r 6 8 h22)
    (cut4_3_8_us r 4 h11)
    (cut4_7_8_us r 3 h9)
    (cut4_6_8_7s r h6)
    (cut4_8_z_6s r 8 h10)

theorem seed27723 (r : Model) : Yes (asgn r) (seeds 27723) :=
  moveClause r 27723 (sparseMask 0x41904d804ea06ed07810791079e083d084b0856086908ef08f6090909600968096e0b03327b328f329133df36bd37ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7306 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h10)
    (cut3_6_9_7s r h6)
    (cut3_8_9_6s r h7)
    (cut3_9_z_8s r 9 h11)
    (cut7_3_z_9s r 3 h9)
    (cut7_6_z_us r 3 7 h16)
    (cut7_8_z_us r 3 6 h12)
    (cut7_9_z_8p r 3 h23)
    (cut6_3_7_9s r h5)
    (cut6_7_z_us r 7 3 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_9_7_8p r h22)
    (cut8_3_z_9p r 6 h17)
    (cut8_7_z_us r 6 3 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_3_z_up r 8 9 h18)
    (cut9_7_z_up r 8 3 h20)
    (cut9_6_z_up r 8 7 h19)
    (cut9_8_z_up r 8 6 h21)

theorem seed27724 (r : Model) : Yes (asgn r) (seeds 27724) :=
  moveClause r 27724 (sparseMask 0x4c504ea052105ec06ed0781079e0807083d0856090109690b030b41324d325d325f3283328532c132eb32ed33e337d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_z_us r 4 3 h18)
    (cut3_6_z_7s r 4 h14)
    (cut3_9_z_6s r 4 h15)
    (cut3_4_z_9s r 4 h12)
    (cut7_3_z_us r 3 4 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_9_z_us r 3 6 h16)
    (cut7_4_z_9s r 3 h8)
    (cut6_3_7_us r 4 h13)
    (cut6_7_z_us r 7 3 h17)
    (cut6_9_7_us r 6 h7)
    (cut6_4_7_9s r h5)
    (cut9_3_z_up r 6 4 h21)
    (cut9_7_z_up r 6 3 h24)
    (cut9_6_z_up r 6 7 h23)
    (cut9_4_z_up r 6 9 h22)
    (cut4_3_9_us r 4 h11)
    (cut4_7_9_us r 3 h9)
    (cut4_6_9_7s r h6)
    (cut4_9_z_6s r 9 h10)

theorem seed27725 (r : Model) : Yes (asgn r) (seeds 27725) :=
  moveClause r 27725 (sparseMask 0xd1015d04d804ea07810790079e083d084a0856087308e208ee08f609010969096e0b0332773279329333e336af379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 7 6 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_8_us r 3 h11)
    (cut3_6_8_7s r h6)
    (cut3_9_8_6s r h7)
    (cut3_8_z_9s r 8 h9)
    (cut7_3_z_8s r 3 h10)
    (cut7_6_z_us r 3 7 h14)
    (cut7_9_z_us r 3 6 h12)
    (cut7_8_z_9p r 3 h22)
    (cut6_3_7_8s r h5)
    (cut6_7_z_us r 7 3 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut9_3_z_up r 6 8 h16)
    (cut9_7_z_up r 6 3 h20)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut8_3_9_up r 8 h15)
    (cut8_7_9_up r 3 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)

theorem seed27726 (r : Model) : Yes (asgn r) (seeds 27726) :=
  moveClause r 27726 (sparseMask 0x4c5052706ed07810807083d097509cd0b030b41324f325d325f329b329d32c332fb32fd33e737df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 7 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_z_us r 4 3 h18)
    (cut3_6_z_7s r 4 h14)
    (cut3_10_z_6s r 4 h15)
    (cut3_4_z_10s r 4 h12)
    (cut7_3_z_us r 3 4 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_10_z_us r 3 6 h16)
    (cut7_4_z_10s r 3 h8)
    (cut6_3_7_us r 4 h13)
    (cut6_7_z_us r 7 3 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_4_7_10s r h5)
    (cut10_3_z_up r 6 4)
    (cut10_7_z_up r 6 3)
    (cut10_6_z_up r 6 7)
    (cut10_4_z_up r 6 10)
    (cut4_3_10_us r 4 h11)
    (cut4_7_10_us r 3 h9)
    (cut4_6_10_7s r h6)
    (cut4_10_z_6s r 10 h10)

theorem seed27727 (r : Model) : Yes (asgn r) (seeds 27727) :=
  moveClause r 27727 (sparseMask 0xc5015d04c506210781083d097509cd0b033235325f329f32a1334d3391339333e7359d35a337f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7165 r) rfl
  let h8 := neg h (eq7162 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 7 6 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h16)
    (cut3_6_5_7s r h7)
    (cut3_10_5_6s r h8)
    (cut3_5_z_10s r 5 h14)
    (cut7_3_z_us r 3 5 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_10_z_us r 3 6 h17)
    (cut7_5_z_10s r 3 h10)
    (cut6_3_7_us r 5 h15)
    (cut6_7_z_us r 7 3 h18)
    (cut6_10_7_us r 6 h9)
    (cut6_5_7_10s r h5)
    (cut10_3_z_up r 6 5)
    (cut10_7_z_up r 6 3)
    (cut10_6_z_up r 6 7)
    (cut10_5_z_up r 6 10)
    (cut5_3_10_us r 5 h13)
    (cut5_7_10_us r 3 h11)
    (cut5_6_10_7s r h6)
    (cut5_10_z_6s r 10 h12)

theorem seed27728 (r : Model) : Yes (asgn r) (seeds 27728) :=
  moveClause r 27728 (sparseMask 0x41906ed0781083d090f095e0966097509cd0b03328f329132ad33e736bf37ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 7 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_9_us r 3 h11)
    (cut3_6_9_7s r h6)
    (cut3_10_9_6s r h7)
    (cut3_9_z_10s r 9 h9)
    (cut7_3_z_9s r 3 h10)
    (cut7_6_z_us r 3 7 h14)
    (cut7_10_z_us r 3 6 h12)
    (cut7_9_z_10p r 3 h16)
    (cut6_3_7_9s r h5)
    (cut6_7_z_us r 7 3 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_9_7_10p r h15)
    (cut10_3_z_up r 6 9)
    (cut10_7_z_up r 6 3)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)

theorem seed27729 (r : Model) : Yes (asgn r) (seeds 27729) :=
  moveClause r 27729 (sparseMask 0x40704af04c504d9051b05db074507810791083d084b086d08ef0b030b59324932cd32d732d932db32dd33df369f36a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6802 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq932 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTest r.q 3 7 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_8_6_7s r h7)
    (cut3_4_6_8s r h6)
    (cut3_6_z_us r 6 4 h20)
    (cut7_3_z_us r 3 6 h23)
    (cut7_8_z_us r 3 7 h15)
    (cut7_4_z_8s r 3 h9)
    (cut7_6_z_us r 3 4 h19)
    (cut8_3_z_us r 7 6 h22)
    (cut8_7_z_us r 7 3 h16)
    (cut8_4_z_us r 7 8 h21)
    (cut8_6_z_us r 7 4 h18)
    (cut4_3_8_6s r h5)
    (cut4_7_8_us r 3 h10)
    (cut4_8_z_7s r 8 h13)
    (cut4_6_8_us r 4 h12)
    (cut6_3_z_us r 4 6 h24)
    (cut6_7_z_us r 4 3 h17)
    (cut6_8_z_7s r 4 h8)
    (cut6_4_z_8s r 4 h11)

theorem seed27730 (r : Model) : Yes (asgn r) (seeds 27730) :=
  moveClause r 27730 (sparseMask 0x41904d804ea051b05db05ec084b0856086d08ef08f6093d0969096e0b030b71328f329132cd32db32dd32df37af38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7427 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h13)
    (cut3_8_9_7s r h7)
    (cut3_4_9_8s r h6)
    (cut3_9_z_us r 9 4 h15)
    (cut7_3_z_9s r 3 h12)
    (cut7_8_z_us r 3 7 h16)
    (cut7_4_z_8s r 3 h9)
    (cut7_9_z_us r 3 4 h14)
    (cut8_3_z_9p r 7 h19)
    (cut8_7_z_us r 7 3 h17)
    (cut8_4_z_us r 7 8 h18)
    (cut8_9_z_up r 7 4 h24)
    (cut4_3_8_9s r h5)
    (cut4_7_8_us r 3 h10)
    (cut4_8_z_7s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_3_z_up r 4 9 h20)
    (cut9_7_z_up r 4 3 h22)
    (cut9_8_z_up r 4 7 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed27731 (r : Model) : Yes (asgn r) (seeds 27731) :=
  moveClause r 27731 (sparseMask 0x41f04d6051b05db084b086d08ef09a909cd09d00b030b7532a732a932cd32db32dd32e137bf38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7435 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h13)
    (cut3_8_10_7s r h7)
    (cut3_4_10_8s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut7_3_z_10s r 3 h12)
    (cut7_8_z_us r 3 7 h16)
    (cut7_4_z_8s r 3 h9)
    (cut7_10_z_us r 3 4 h14)
    (cut8_3_z_10p r 7 h19)
    (cut8_7_z_us r 7 3 h17)
    (cut8_4_z_us r 7 8 h18)
    (cut8_10_z_up r 7 4 h20)
    (cut4_3_8_10s r h5)
    (cut4_7_8_us r 3 h10)
    (cut4_8_z_7s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_8_z_up r 4 7)
    (cut10_4_z_up r 4 8)

theorem seed27732 (r : Model) : Yes (asgn r) (seeds 27732) :=
  moveClause r 27732 (sparseMask 0x41f04d606f30791084b086d08ef097509cd09d00b03324f32a732a933df33eb33ed33f537bf386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7435 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h13)
    (cut3_8_10_7s r h7)
    (cut3_6_10_8s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut7_3_z_10s r 3 h12)
    (cut7_8_z_us r 3 7 h16)
    (cut7_6_z_8s r 3 h9)
    (cut7_10_z_us r 3 6 h15)
    (cut8_3_z_10p r 7 h19)
    (cut8_7_z_us r 7 3 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_10_z_up r 7 6 h20)
    (cut6_3_8_10s r h5)
    (cut6_7_8_us r 3 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut10_8_z_up r 6 7)
    (cut10_6_z_up r 6 8)

theorem seed27733 (r : Model) : Yes (asgn r) (seeds 27733) :=
  moveClause r 27733 (sparseMask 0x40704af04c504ea052105ec07450781079e083d0856090509690b030b59324932cf32e732e932eb32ed33e336a136b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_9_6_7s r h7)
    (cut3_4_6_9s r h6)
    (cut3_6_z_us r 6 4 h18)
    (cut7_3_z_us r 3 6 h19)
    (cut7_9_z_us r 3 7 h15)
    (cut7_4_z_9s r 3 h9)
    (cut7_6_z_us r 3 4 h17)
    (cut9_3_z_up r 7 6 h21)
    (cut9_7_z_up r 7 3 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut9_6_z_up r 7 4 h23)
    (cut4_3_9_6s r h5)
    (cut4_7_9_us r 3 h10)
    (cut4_9_z_7s r 9 h13)
    (cut4_6_9_us r 4 h12)
    (cut6_3_z_us r 4 6 h20)
    (cut6_7_z_us r 4 3 h16)
    (cut6_9_z_7s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed27734 (r : Model) : Yes (asgn r) (seeds 27734) :=
  moveClause r 27734 (sparseMask 0x41304d904ea052105da05ec084b085608b308ef08f609050969096e0b030b6b3277327932cf32eb32ed32ef379f38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h13)
    (cut3_9_8_7s r h7)
    (cut3_4_8_9s r h6)
    (cut3_8_z_us r 8 4 h16)
    (cut7_3_z_8s r 3 h12)
    (cut7_9_z_us r 3 7 h14)
    (cut7_4_z_9s r 3 h9)
    (cut7_8_z_us r 3 4 h15)
    (cut9_3_z_up r 7 8 h19)
    (cut9_7_z_up r 7 3 h22)
    (cut9_4_z_up r 7 9 h21)
    (cut9_8_z_up r 7 4 h23)
    (cut4_3_9_8s r h5)
    (cut4_7_9_us r 3 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_3_z_us r 4 8 h18)
    (cut8_7_z_us r 4 3 h17)
    (cut8_9_z_up r 4 7 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed27735 (r : Model) : Yes (asgn r) (seeds 27735) :=
  moveClause r 27735 (sparseMask 0x41f052105ec08560905096909a909cd0b030b7532a732a932cf32eb32ed32f137c138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7436 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h13)
    (cut3_9_10_7s r h7)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut7_3_z_10s r 3 h12)
    (cut7_9_z_us r 3 7 h16)
    (cut7_4_z_9s r 3 h9)
    (cut7_10_z_us r 3 4 h14)
    (cut9_3_z_10p r 7)
    (cut9_7_z_up r 7 3 h18)
    (cut9_4_z_up r 7 9 h17)
    (cut9_10_z_up r 7 4)
    (cut4_3_9_10s r h5)
    (cut4_7_9_us r 3 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_9_z_up r 4 7)
    (cut10_4_z_up r 4 9)

theorem seed27736 (r : Model) : Yes (asgn r) (seeds 27736) :=
  moveClause r 27736 (sparseMask 0x41304d904ea061b06c006d0084b0856086508ef08f609050969096e0b03323732773279335b337d337f3383379f385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h13)
    (cut3_9_8_7s r h7)
    (cut3_5_8_9s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut7_3_z_8s r 3 h12)
    (cut7_9_z_us r 3 7 h15)
    (cut7_5_z_9s r 3 h9)
    (cut7_8_z_us r 3 5 h16)
    (cut9_3_z_up r 7 8 h19)
    (cut9_7_z_up r 7 3 h22)
    (cut9_5_z_up r 7 9 h21)
    (cut9_8_z_up r 7 5 h23)
    (cut5_3_9_8s r h5)
    (cut5_7_9_us r 3 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_8_9_us r 5 h8)
    (cut8_3_z_us r 5 8 h18)
    (cut8_7_z_us r 5 3 h17)
    (cut8_9_z_up r 5 7 h24)
    (cut8_5_z_9p r 5 h20)

theorem seed27737 (r : Model) : Yes (asgn r) (seeds 27737) :=
  moveClause r 27737 (sparseMask 0x41f061b06d0085609050969097109cd0b03323b32a732a9335b337d337f338737c138cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7436 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h13)
    (cut3_9_10_7s r h7)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h14)
    (cut7_3_z_10s r 3 h12)
    (cut7_9_z_us r 3 7 h16)
    (cut7_5_z_9s r 3 h9)
    (cut7_10_z_us r 3 5 h15)
    (cut9_3_z_10p r 7)
    (cut9_7_z_up r 7 3 h18)
    (cut9_5_z_up r 7 9 h17)
    (cut9_10_z_up r 7 5)
    (cut5_3_9_10s r h5)
    (cut5_7_9_us r 3 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut10_9_z_up r 5 7)
    (cut10_5_z_up r 5 9)

theorem seed27738 (r : Model) : Yes (asgn r) (seeds 27738) :=
  moveClause r 27738 (sparseMask 0x41f06f9079e085609050969097509cd0b03324f32a732a933e333f933fb340337c138d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7436 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h13)
    (cut3_9_10_7s r h7)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h14)
    (cut7_3_z_10s r 3 h12)
    (cut7_9_z_us r 3 7 h16)
    (cut7_6_z_9s r 3 h9)
    (cut7_10_z_us r 3 6 h15)
    (cut9_3_z_10p r 7)
    (cut9_7_z_up r 7 3 h18)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut6_3_9_10s r h5)
    (cut6_7_9_us r 3 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut10_9_z_up r 6 7)
    (cut10_6_z_up r 6 9)

theorem seed27739 (r : Model) : Yes (asgn r) (seeds 27739) :=
  moveClause r 27739 (sparseMask 0x40104c504d804ea061506c006d0084a0856087308ee08f609050969096e0b033235326f32713369336b338335a735bf37eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 7 9 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h13)
    (cut3_9_5_7s r h7)
    (cut3_8_5_9s r h6)
    (cut3_5_z_8s r 5 h12)
    (cut7_3_z_us r 3 5 h15)
    (cut7_9_z_us r 3 7 h14)
    (cut7_8_z_9p r 3 h22)
    (cut7_5_z_8s r 3 h9)
    (cut9_3_z_up r 7 5 h17)
    (cut9_7_z_up r 7 3 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_5_z_up r 7 8 h19)
    (cut8_3_9_up r 5 h16)
    (cut8_7_9_up r 3 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_5_9_up r 8 h18)
    (cut5_3_8_us r 5 h11)
    (cut5_7_8_us r 3 h10)
    (cut5_9_8_7s r h5)
    (cut5_8_z_9s r 8 h8)

theorem seed27740 (r : Model) : Yes (asgn r) (seeds 27740) :=
  moveClause r 27740 (sparseMask 0x41f084a0856087308ee08f609050969096e097d09cc0b03327d32a732a937c138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7436 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 3 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_10_us r 3 h8)
    (cut3_9_10_7s r h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h9)
    (cut7_3_z_10s r 3 h7)
    (cut7_9_z_us r 3 7 h10)
    (cut7_8_z_9p r 3 h13)
    (cut7_10_z_8p r 3 h16)
    (cut9_3_z_10p r 7)
    (cut9_7_z_up r 7 3 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_3_9_10p r )
    (cut8_7_9_up r 3 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_3_z_up r 8 10)
    (cut10_7_z_up r 8 3)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed27741 (r : Model) : Yes (asgn r) (seeds 27741) :=
  moveClause r 27741 (sparseMask 0x4c504ea05270807085609050969098109ca0b030b4132633295329b329d32f132fb32fd37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 7 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_z_us r 4 3 h14)
    (cut3_9_z_7s r 4 h12)
    (cut3_10_z_9s r 4 h11)
    (cut3_4_z_10s r 4 h10)
    (cut7_3_z_us r 3 4 h15)
    (cut7_9_z_us r 3 7 h13)
    (cut7_10_z_9p r 3 h18)
    (cut7_4_z_10s r 3 h6)
    (cut9_3_z_up r 7 4 h16)
    (cut9_7_z_up r 7 3 h17)
    (cut9_10_z_up r 7 9)
    (cut9_4_z_10p r 7)
    (cut10_3_z_up r 9 4)
    (cut10_7_z_up r 9 3)
    (cut10_9_z_up r 9 7)
    (cut10_4_z_up r 9 10)
    (cut4_3_10_us r 4 h9)
    (cut4_7_10_us r 3 h7)
    (cut4_9_10_7s r h5)
    (cut4_10_z_9s r 10 h8)

theorem seed27742 (r : Model) : Yes (asgn r) (seeds 27742) :=
  moveClause r 27742 (sparseMask 0x40104c504ea0621085609050969098109ca0b033235329f32a133873391339335a735c137fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7180 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 7 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h13)
    (cut3_9_5_7s r h7)
    (cut3_10_5_9s r h6)
    (cut3_5_z_10s r 5 h12)
    (cut7_3_z_us r 3 5 h15)
    (cut7_9_z_us r 3 7 h14)
    (cut7_10_z_9p r 3 h18)
    (cut7_5_z_10s r 3 h8)
    (cut9_3_z_up r 7 5 h16)
    (cut9_7_z_up r 7 3 h17)
    (cut9_10_z_up r 7 9)
    (cut9_5_z_10p r 7)
    (cut10_3_z_up r 9 5)
    (cut10_7_z_up r 9 3)
    (cut10_9_z_up r 9 7)
    (cut10_5_z_up r 9 10)
    (cut5_3_10_us r 5 h11)
    (cut5_7_10_us r 3 h9)
    (cut5_9_10_7s r h5)
    (cut5_10_z_9s r 10 h10)

theorem seed27743 (r : Model) : Yes (asgn r) (seeds 27743) :=
  moveClause r 27743 (sparseMask 0x40704af04c5052707450781083d097909cd0b030b59324932d132f732f932fb32fd33e736a336c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6824 r) rfl
  let h12 := neg h (eq6823 r) rfl
  let h13 := neg h (eq6804 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 3 7 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_6_us r 3 h14)
    (cut3_10_6_7s r h7)
    (cut3_4_6_10s r h6)
    (cut3_6_z_us r 6 4 h18)
    (cut7_3_z_us r 3 6 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut7_4_z_10s r 3 h9)
    (cut7_6_z_us r 3 4 h17)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut10_6_z_up r 7 4)
    (cut4_3_10_6s r h5)
    (cut4_7_10_us r 3 h10)
    (cut4_10_z_7s r 10 h13)
    (cut4_6_10_us r 4 h12)
    (cut6_3_z_us r 4 6 h20)
    (cut6_7_z_us r 4 3 h16)
    (cut6_10_z_7s r 4 h8)
    (cut6_4_z_10s r 4 h11)

theorem seed27744 (r : Model) : Yes (asgn r) (seeds 27744) :=
  moveClause r 27744 (sparseMask 0x41304d9052705d8084b08b308ef097909cd09d00b030b6b3277327932d132fb32fd32ff37a138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h13)
    (cut3_10_8_7s r h7)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h16)
    (cut7_3_z_8s r 3 h12)
    (cut7_10_z_us r 3 7 h14)
    (cut7_4_z_10s r 3 h9)
    (cut7_8_z_us r 3 4 h15)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut4_3_10_8s r h5)
    (cut4_7_10_us r 3 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_3_z_us r 4 8 h18)
    (cut8_7_z_us r 4 3 h17)
    (cut8_10_z_up r 4 7 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed27745 (r : Model) : Yes (asgn r) (seeds 27745) :=
  moveClause r 27745 (sparseMask 0x41904ea05270856093d0969097909cd0b030b71328f329132d132fb32fd330137b138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7428 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h13)
    (cut3_10_9_7s r h7)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h16)
    (cut7_3_z_9s r 3 h12)
    (cut7_10_z_us r 3 7 h14)
    (cut7_4_z_10s r 3 h9)
    (cut7_9_z_us r 3 4 h15)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut4_3_10_9s r h5)
    (cut4_7_10_us r 3 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_3_z_up r 4 9 h17)
    (cut9_7_z_up r 4 3 h18)
    (cut9_10_z_up r 4 7)
    (cut9_4_z_10p r 4)

theorem seed27746 (r : Model) : Yes (asgn r) (seeds 27746) :=
  moveClause r 27746 (sparseMask 0x41304d9062106be084b086508ef097909cd09d00b03323732773279335f33913393339737a1386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_8_us r 3 h13)
    (cut3_10_8_7s r h7)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h14)
    (cut7_3_z_8s r 3 h12)
    (cut7_10_z_us r 3 7 h15)
    (cut7_5_z_10s r 3 h9)
    (cut7_8_z_us r 3 5 h16)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut10_8_z_up r 7 5)
    (cut5_3_10_8s r h5)
    (cut5_7_10_us r 3 h10)
    (cut5_10_z_7s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_3_z_us r 5 8 h18)
    (cut8_7_z_us r 5 3 h17)
    (cut8_10_z_up r 5 7 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed27747 (r : Model) : Yes (asgn r) (seeds 27747) :=
  moveClause r 27747 (sparseMask 0x41904ea0621085608fd0969097909cd0b033239328f3291335f33913393339b37b138cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7428 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h13)
    (cut3_10_9_7s r h7)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h14)
    (cut7_3_z_9s r 3 h12)
    (cut7_10_z_us r 3 7 h15)
    (cut7_5_z_10s r 3 h9)
    (cut7_9_z_us r 3 5 h16)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut5_3_10_9s r h5)
    (cut5_7_10_us r 3 h10)
    (cut5_10_z_7s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_3_z_up r 5 9 h17)
    (cut9_7_z_up r 5 3 h18)
    (cut9_10_z_up r 5 7)
    (cut9_5_z_10p r 5)

theorem seed27748 (r : Model) : Yes (asgn r) (seeds 27748) :=
  moveClause r 27748 (sparseMask 0x40104c5060906af06ff097909cd0b0332353245324732a53341338b338d33e73407340935a935c736fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7183 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6782 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6726 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 7 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h17)
    (cut3_10_5_7s r h7)
    (cut3_6_5_10s r h6)
    (cut3_5_z_6s r 5 h16)
    (cut7_3_z_us r 3 5 h20)
    (cut7_10_z_us r 3 7 h18)
    (cut7_6_z_10s r 3 h8)
    (cut7_5_z_us r 3 6 h19)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)
    (cut10_6_z_up r 7 10)
    (cut10_5_z_up r 7 6)
    (cut6_3_10_us r 5 h14)
    (cut6_7_10_us r 3 h9)
    (cut6_10_z_7s r 10 h10)
    (cut6_5_10_us r 6 h11)
    (cut5_3_6_us r 5 h15)
    (cut5_7_6_us r 3 h13)
    (cut5_10_6_7s r h5)
    (cut5_6_z_10s r 6 h12)

theorem seed27749 (r : Model) : Yes (asgn r) (seeds 27749) :=
  moveClause r 27749 (sparseMask 0x41904ea06ff085609010969097909cd0b03324d328f329133e734073409341137b138d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7428 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 7 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h13)
    (cut3_10_9_7s r h7)
    (cut3_6_9_10s r h6)
    (cut3_9_z_6s r 9 h14)
    (cut7_3_z_9s r 3 h12)
    (cut7_10_z_us r 3 7 h15)
    (cut7_6_z_10s r 3 h9)
    (cut7_9_z_us r 3 6 h16)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut6_3_10_9s r h5)
    (cut6_7_10_us r 3 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_9_10_us r 6 h8)
    (cut9_3_z_up r 6 9 h17)
    (cut9_7_z_up r 6 3 h18)
    (cut9_10_z_up r 6 7)
    (cut9_6_z_10p r 6)

theorem seed27750 (r : Model) : Yes (asgn r) (seeds 27750) :=
  moveClause r 27750 (sparseMask 0x4c504d6051b05d808070848087908ec097909cd09d00b030b413265326b326d32ab32db32dd32ff37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_z_us r 4 3 h14)
    (cut3_10_z_7s r 4 h12)
    (cut3_8_z_10s r 4 h9)
    (cut3_4_z_8s r 4 h11)
    (cut7_3_z_us r 3 4 h15)
    (cut7_10_z_us r 3 7 h13)
    (cut7_8_z_10p r 3 h19)
    (cut7_4_z_8s r 3 h7)
    (cut10_3_z_up r 7 4)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut10_4_z_up r 7 8)
    (cut8_3_10_up r 4 h16)
    (cut8_7_10_up r 3 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_4_10_up r 8 h17)
    (cut4_3_8_us r 4 h10)
    (cut4_7_8_us r 3 h8)
    (cut4_10_8_7s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed27751 (r : Model) : Yes (asgn r) (seeds 27751) :=
  moveClause r 27751 (sparseMask 0x40104c504d6061506be0848087908ec097909cd09d00b033235326f32713369336b339735a935cb37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_7_5_us r 3 h13)
    (cut3_10_5_7s r h7)
    (cut3_8_5_10s r h6)
    (cut3_5_z_8s r 5 h12)
    (cut7_3_z_us r 3 5 h15)
    (cut7_10_z_us r 3 7 h14)
    (cut7_8_z_10p r 3 h19)
    (cut7_5_z_8s r 3 h9)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut10_5_z_up r 7 8)
    (cut8_3_10_up r 5 h16)
    (cut8_7_10_up r 3 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_5_10_up r 8 h17)
    (cut5_3_8_us r 5 h11)
    (cut5_7_8_us r 3 h10)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h8)

theorem seed27752 (r : Model) : Yes (asgn r) (seeds 27752) :=
  moveClause r 27752 (sparseMask 0x41904ea08480856087908ec09090968097909cd09d00b03327b328f329137b138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_7_9_us r 3 h8)
    (cut3_10_9_7s r h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h9)
    (cut7_3_z_9s r 3 h7)
    (cut7_10_z_us r 3 7 h10)
    (cut7_8_z_10p r 3 h14)
    (cut7_9_z_8p r 3 h15)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_3_10_9p r )
    (cut8_7_10_up r 3 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_3_z_up r 8 9 h11)
    (cut9_7_z_up r 8 3 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed27753 (r : Model) : Yes (asgn r) (seeds 27753) :=
  moveClause r 27753 (sparseMask 0x1900cd01ab02af02c304c504d907df0807084b087d088f08ef09e10a370b0b3093309931513155317131793261341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 3 8 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h7)
    (cut3_0_7_8s r h5)
    (cut3_1_7_us r 0 h10)
    (cut3_7_z_us r 7 1 h18)
    (cut8_3_z_us r 3 7 h20)
    (cut8_0_z_us r 3 8 h24)
    (cut8_1_z_us r 3 0 h22)
    (cut8_7_z_us r 3 1 h17)
    (cut0_3_8_7s r h6)
    (cut0_8_z_us r 8 3 h16)
    (cut0_1_8_us r 0 h13)
    (cut0_7_8_us r 1 h9)
    (cut1_3_z_7s r 0 h11)
    (cut1_8_z_us r 0 3 h15)
    (cut1_0_z_8s r 0 h12)
    (cut1_7_z_us r 0 1 h19)
    (cut7_3_z_us r 1 7 h21)
    (cut7_8_z_us r 1 3 h14)
    (cut7_0_z_8s r 1 h8)
    (cut7_1_z_us r 1 0 h23)

theorem seed27754 (r : Model) : Yes (asgn r) (seeds 27754) :=
  moveClause r 27754 (sparseMask 0x4b00c5014501ab02c3049704d90625066d06c1087d088f08d50a4f0b0b0b813073307930933099319f31a33237350b350d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7090 r) rfl
  let h6 := neg h (eq7089 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 8 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h7)
    (cut3_1_5_8s r h5)
    (cut3_0_5_us r 1 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut8_3_z_us r 3 5 h20)
    (cut8_1_z_us r 3 8 h22)
    (cut8_0_z_us r 3 1 h23)
    (cut8_5_z_us r 3 0 h17)
    (cut1_3_8_5s r h6)
    (cut1_8_z_us r 8 3 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_5_8_us r 0 h9)
    (cut0_3_z_5s r 1 h13)
    (cut0_8_z_us r 1 3 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_8_z_us r 0 3 h14)
    (cut5_1_z_8s r 0 h8)
    (cut5_0_z_us r 0 1 h24)

theorem seed27755 (r : Model) : Yes (asgn r) (seeds 27755) :=
  moveClause r 27755 (sparseMask 0x4b00c9016d01ab02c304af04d9070307450791087d088f08e30a4f0b0b0bc7307f30853093309931a731ab324b36113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 8 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h7)
    (cut3_1_6_8s r h5)
    (cut3_0_6_us r 1 h12)
    (cut3_6_z_us r 6 0 h18)
    (cut8_3_z_us r 3 6 h20)
    (cut8_1_z_us r 3 8 h22)
    (cut8_0_z_us r 3 1 h23)
    (cut8_6_z_us r 3 0 h17)
    (cut1_3_8_6s r h6)
    (cut1_8_z_us r 8 3 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_6_8_us r 0 h9)
    (cut0_3_z_6s r 1 h13)
    (cut0_8_z_us r 1 3 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_6_z_us r 1 0 h19)
    (cut6_3_z_us r 0 6 h21)
    (cut6_8_z_us r 0 3 h14)
    (cut6_1_z_8s r 0 h8)
    (cut6_0_z_us r 0 1 h24)

theorem seed27756 (r : Model) : Yes (asgn r) (seeds 27756) :=
  moveClause r 27756 (sparseMask 0x4b00cd018f01ab02c304c504d907cb0807084b087d088f08ef0a4f0b0b0c0b308b30913093309931af31b3326137133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 8 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h7)
    (cut3_1_7_8s r h5)
    (cut3_0_7_us r 1 h12)
    (cut3_7_z_us r 7 0 h18)
    (cut8_3_z_us r 3 7 h20)
    (cut8_1_z_us r 3 8 h22)
    (cut8_0_z_us r 3 1 h23)
    (cut8_7_z_us r 3 0 h17)
    (cut1_3_8_7s r h6)
    (cut1_8_z_us r 8 3 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_7_8_us r 0 h9)
    (cut0_3_z_7s r 1 h13)
    (cut0_8_z_us r 1 3 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_7_z_us r 1 0 h19)
    (cut7_3_z_us r 0 7 h21)
    (cut7_8_z_us r 0 3 h14)
    (cut7_1_z_8s r 0 h8)
    (cut7_0_z_us r 0 1 h24)

theorem seed27757 (r : Model) : Yes (asgn r) (seeds 27757) :=
  moveClause r 27757 (sparseMask 0x4b00c502c3038f03d1049704d90655066d06c1088f08a108d509e30a8b0b0b30d130d5319f31a3323732673269350b350d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7090 r) rfl
  let h6 := neg h (eq7089 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h9)
    (cut3_1_5_8s r h5)
    (cut3_2_5_us r 1 h12)
    (cut3_5_z_us r 5 2 h18)
    (cut8_3_z_us r 3 5 h20)
    (cut8_1_z_us r 3 8 h24)
    (cut8_2_z_us r 3 1 h22)
    (cut8_5_z_us r 3 2 h17)
    (cut1_3_8_5s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut1_2_8_us r 1 h8)
    (cut1_5_8_us r 2 h11)
    (cut2_3_z_5s r 1 h13)
    (cut2_8_z_us r 1 3 h15)
    (cut2_1_z_8s r 1 h7)
    (cut2_5_z_us r 1 2 h19)
    (cut5_3_z_us r 2 5 h21)
    (cut5_8_z_us r 2 3 h14)
    (cut5_1_z_8s r 2 h10)
    (cut5_2_z_us r 2 1 h23)

theorem seed27758 (r : Model) : Yes (asgn r) (seeds 27758) :=
  moveClause r 27758 (sparseMask 0x4b00c902c303a703d104af04d9072f07450791088f08a108e309e30a970b0b3113311731a731ab324b3267326936113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h9)
    (cut3_1_6_8s r h5)
    (cut3_2_6_us r 1 h12)
    (cut3_6_z_us r 6 2 h18)
    (cut8_3_z_us r 3 6 h20)
    (cut8_1_z_us r 3 8 h24)
    (cut8_2_z_us r 3 1 h22)
    (cut8_6_z_us r 3 2 h17)
    (cut1_3_8_6s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut1_2_8_us r 1 h8)
    (cut1_6_8_us r 2 h11)
    (cut2_3_z_6s r 1 h13)
    (cut2_8_z_us r 1 3 h15)
    (cut2_1_z_8s r 1 h7)
    (cut2_6_z_us r 1 2 h19)
    (cut6_3_z_us r 2 6 h21)
    (cut6_8_z_us r 2 3 h14)
    (cut6_1_z_8s r 2 h10)
    (cut6_2_z_us r 2 1 h23)

theorem seed27759 (r : Model) : Yes (asgn r) (seeds 27759) :=
  moveClause r 27759 (sparseMask 0x4b00d502c302d403d103e204d804ea088f08a108f6092f093d096e09e30aaf0b0b31bb31c931cd32673269329338033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h7)
    (cut3_1_9_8s r h5)
    (cut3_2_9_us r 1 h10)
    (cut3_9_z_us r 9 2 h13)
    (cut8_3_z_9p r 3 h21)
    (cut8_1_z_us r 3 8 h18)
    (cut8_2_z_us r 3 1 h17)
    (cut8_9_z_up r 3 2 h24)
    (cut1_3_8_9s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut1_2_8_us r 1 h9)
    (cut1_9_8_us r 2 h12)
    (cut2_3_z_9s r 1 h11)
    (cut2_8_z_us r 1 3 h15)
    (cut2_1_z_8s r 1 h8)
    (cut2_9_z_us r 1 2 h14)
    (cut9_3_z_up r 2 9 h22)
    (cut9_8_z_up r 2 3 h23)
    (cut9_1_z_up r 2 8 h19)
    (cut9_2_z_up r 2 1 h20)

theorem seed27760 (r : Model) : Yes (asgn r) (seeds 27760) :=
  moveClause r 27760 (sparseMask 0x4b00c902c304af04d905b105db0745075b0791088f08c508e30a0d0b0b0b593197319b31a731ab32413243324b36113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6649 r) rfl
  let h13 := neg h (eq6647 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h7)
    (cut3_1_6_8s r h5)
    (cut3_4_6_us r 1 h9)
    (cut3_6_z_us r 6 4 h19)
    (cut8_3_z_us r 3 6 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_4_z_us r 3 1 h20)
    (cut8_6_z_us r 3 4 h17)
    (cut1_3_8_6s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut1_4_8_us r 1 h13)
    (cut1_6_8_us r 4 h11)
    (cut4_3_z_6s r 1 h8)
    (cut4_8_z_us r 1 3 h15)
    (cut4_1_z_8s r 1 h12)
    (cut4_6_z_us r 1 4 h18)
    (cut6_3_z_us r 4 6 h23)
    (cut6_8_z_us r 4 3 h14)
    (cut6_1_z_8s r 4 h10)
    (cut6_4_z_us r 4 1 h21)

theorem seed27761 (r : Model) : Yes (asgn r) (seeds 27761) :=
  moveClause r 27761 (sparseMask 0x4b00d902c304d605db088f08c509a909b509d00a0d0b0b0b753197319b31c3329b329d32ab381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h7)
    (cut3_1_10_8s r h5)
    (cut3_4_10_us r 1 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut8_3_z_10p r 3 h19)
    (cut8_1_z_us r 3 8 h18)
    (cut8_4_z_us r 3 1 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut1_3_8_10s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut1_4_8_us r 1 h12)
    (cut1_10_8_us r 4 h10)
    (cut4_3_z_10s r 1 h8)
    (cut4_8_z_us r 1 3 h15)
    (cut4_1_z_8s r 1 h11)
    (cut4_10_z_us r 1 4 h13)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)

theorem seed27762 (r : Model) : Yes (asgn r) (seeds 27762) :=
  moveClause r 27762 (sparseMask 0x4b00c902c304af04d9069b06c106e7076f0791088f08d508e30a1d0b0b319f31a331ab323332453247324b351336113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq7093 r) rfl
  let h8 := neg h (eq6737 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h8)
    (cut3_1_6_8s r h5)
    (cut3_5_6_us r 1 h10)
    (cut3_6_z_5s r 6 h11)
    (cut8_3_z_us r 3 6 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_5_z_us r 3 1 h20)
    (cut8_6_z_us r 3 5 h18)
    (cut1_3_8_6s r h6)
    (cut1_8_z_us r 8 3 h17)
    (cut1_5_8_us r 1 h14)
    (cut1_6_8_5s r h7)
    (cut5_3_z_6s r 1 h9)
    (cut5_8_z_us r 1 3 h16)
    (cut5_1_z_8s r 1 h13)
    (cut5_6_z_us r 1 5 h19)
    (cut6_3_z_us r 5 6 h23)
    (cut6_8_z_us r 5 3 h15)
    (cut6_1_z_8s r 5 h12)
    (cut6_5_z_us r 5 1 h21)

theorem seed27763 (r : Model) : Yes (asgn r) (seeds 27763) :=
  moveClause r 27763 (sparseMask 0x4b00cd02c304c504d90781079107b5083d084b088f08e308ef0a2b0b0b31a731ab31b33249325d325f3261361d37133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq7226 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h8)
    (cut3_1_7_8s r h5)
    (cut3_6_7_us r 1 h10)
    (cut3_7_z_6s r 7 h11)
    (cut8_3_z_us r 3 7 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_6_z_us r 3 1 h20)
    (cut8_7_z_us r 3 6 h18)
    (cut1_3_8_7s r h6)
    (cut1_8_z_us r 8 3 h17)
    (cut1_6_8_us r 1 h14)
    (cut1_7_8_6s r h7)
    (cut6_3_z_7s r 1 h9)
    (cut6_8_z_us r 1 3 h16)
    (cut6_1_z_8s r 1 h13)
    (cut6_7_z_us r 1 6 h19)
    (cut7_3_z_us r 6 7 h23)
    (cut7_8_z_us r 6 3 h15)
    (cut7_1_z_8s r 6 h12)
    (cut7_6_z_us r 6 1 h21)

theorem seed27764 (r : Model) : Yes (asgn r) (seeds 27764) :=
  moveClause r 27764 (sparseMask 0x4b00c502c304c504d9060f06af06c1082d084b088f08ef0a370b0b31af31b3323532373259325b3357350b350d371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7090 r) rfl
  let h8 := neg h (eq7089 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h12)
    (cut3_1_5_8s r h7)
    (cut3_7_5_us r 1 h13)
    (cut3_5_z_7s r 5 h11)
    (cut8_3_z_us r 3 5 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_7_z_us r 3 1 h18)
    (cut8_5_z_us r 3 7 h20)
    (cut1_3_8_5s r h8)
    (cut1_8_z_us r 8 3 h17)
    (cut1_7_8_us r 1 h15)
    (cut1_5_8_7s r h6)
    (cut7_3_z_us r 1 5 h23)
    (cut7_8_z_us r 1 3 h16)
    (cut7_1_z_8s r 1 h14)
    (cut7_5_z_us r 1 7 h21)
    (cut5_3_7_us r 5 h10)
    (cut5_8_7_us r 3 h9)
    (cut5_1_7_8s r h5)
    (cut5_7_z_us r 7 1 h19)

theorem seed27765 (r : Model) : Yes (asgn r) (seeds 27765) :=
  moveClause r 27765 (sparseMask 0x4b00c902c304c504d906ed07810791083d084b088f08ef0a370b0b31af31b33249324b325d325f33df36113613371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h12)
    (cut3_1_6_8s r h7)
    (cut3_7_6_us r 1 h13)
    (cut3_6_z_7s r 6 h11)
    (cut8_3_z_us r 3 6 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_7_z_us r 3 1 h18)
    (cut8_6_z_us r 3 7 h20)
    (cut1_3_8_6s r h8)
    (cut1_8_z_us r 8 3 h17)
    (cut1_7_8_us r 1 h15)
    (cut1_6_8_7s r h6)
    (cut7_3_z_us r 1 6 h23)
    (cut7_8_z_us r 1 3 h16)
    (cut7_1_z_8s r 1 h14)
    (cut7_6_z_us r 1 7 h21)
    (cut6_3_7_us r 6 h10)
    (cut6_8_7_us r 3 h9)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h19)

theorem seed27766 (r : Model) : Yes (asgn r) (seeds 27766) :=
  moveClause r 27766 (sparseMask 0x4b00c902c302d404d904ea06f90790079e088f08f60961096e0a490b0b31bb324b324d328b328d33ff36113613380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 1 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_1_6_8s r h7)
    (cut3_9_6_us r 1 h12)
    (cut3_6_z_9s r 6 h11)
    (cut8_3_z_us r 3 6 h17)
    (cut8_1_z_us r 3 8 h18)
    (cut8_9_z_up r 3 1 h24)
    (cut8_6_z_9p r 3 h21)
    (cut1_3_8_6s r h8)
    (cut1_8_z_us r 8 3 h16)
    (cut1_9_8_us r 1 h14)
    (cut1_6_8_9s r h6)
    (cut9_3_z_up r 1 6 h20)
    (cut9_8_z_up r 1 3 h23)
    (cut9_1_z_up r 1 8 h19)
    (cut9_6_z_up r 1 9 h22)
    (cut6_3_9_us r 6 h10)
    (cut6_8_9_us r 3 h9)
    (cut6_1_9_8s r h5)
    (cut6_9_z_us r 9 1 h15)

theorem seed27767 (r : Model) : Yes (asgn r) (seeds 27767) :=
  moveClause r 27767 (sparseMask 0x4b00cd02ae02c302d404d904ea07c1084a0856088f08ee08f60969096e0a490b0b31bb32613263328f3291371337153813) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_1_7_8s r h6)
    (cut3_9_7_us r 1 h10)
    (cut3_7_z_9s r 7 h9)
    (cut8_3_z_us r 3 7 h15)
    (cut8_1_z_us r 3 8 h16)
    (cut8_9_z_up r 3 1 h24)
    (cut8_7_z_9p r 3 h20)
    (cut1_3_8_7s r h7)
    (cut1_8_z_us r 8 3 h14)
    (cut1_9_8_us r 1 h12)
    (cut1_7_8_9s r h5)
    (cut9_3_z_up r 1 7 h19)
    (cut9_8_z_up r 1 3 h23)
    (cut9_1_z_up r 1 8 h18)
    (cut9_7_z_up r 1 9 h21)
    (cut7_3_9_us r 7 h8)
    (cut7_8_9_up r 3 h22)
    (cut7_1_9_8p r h17)
    (cut7_9_z_us r 9 1 h13)

theorem seed27768 (r : Model) : Yes (asgn r) (seeds 27768) :=
  moveClause r 27768 (sparseMask 0x4b00c502c304d9062106be088f09bf09d00a4d0b0b31c33237323b329f32a13397350b350d38233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7090 r) rfl
  let h8 := neg h (eq7089 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h13)
    (cut3_1_5_8s r h7)
    (cut3_10_5_us r 1 h12)
    (cut3_5_z_10s r 5 h11)
    (cut8_3_z_us r 3 5 h17)
    (cut8_1_z_us r 3 8 h18)
    (cut8_10_z_up r 3 1 h20)
    (cut8_5_z_10p r 3 h19)
    (cut1_3_8_5s r h8)
    (cut1_8_z_us r 8 3 h16)
    (cut1_10_8_us r 1 h14)
    (cut1_5_8_10s r h6)
    (cut10_3_z_up r 1 5)
    (cut10_8_z_up r 1 3)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h9)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)

theorem seed27769 (r : Model) : Yes (asgn r) (seeds 27769) :=
  moveClause r 27769 (sparseMask 0x4b00c902c304d906ff078e088f09c709d00a4d0b0b31c3324b324f32a332a5340d3611361338273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_1_6_8s r h7)
    (cut3_10_6_us r 1 h12)
    (cut3_6_z_10s r 6 h11)
    (cut8_3_z_us r 3 6 h17)
    (cut8_1_z_us r 3 8 h18)
    (cut8_10_z_up r 3 1 h20)
    (cut8_6_z_10p r 3 h19)
    (cut1_3_8_6s r h8)
    (cut1_8_z_us r 8 3 h16)
    (cut1_10_8_us r 1 h14)
    (cut1_6_8_10s r h6)
    (cut10_3_z_up r 1 6)
    (cut10_8_z_up r 1 3)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut6_3_10_us r 6 h10)
    (cut6_8_10_us r 3 h9)
    (cut6_1_10_8s r h5)
    (cut6_10_z_us r 10 1 h15)

theorem seed27770 (r : Model) : Yes (asgn r) (seeds 27770) :=
  moveClause r 27770 (sparseMask 0x4b00cd02ac02c304d907c70848088f08ec09cd09d00a4d0b0b31c33261326532a732a937133715382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_1_7_8s r h6)
    (cut3_10_7_us r 1 h10)
    (cut3_7_z_10s r 7 h9)
    (cut8_3_z_us r 3 7 h15)
    (cut8_1_z_us r 3 8 h16)
    (cut8_10_z_up r 3 1 h20)
    (cut8_7_z_10p r 3 h18)
    (cut1_3_8_7s r h7)
    (cut1_8_z_us r 8 3 h14)
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut10_3_z_up r 1 7)
    (cut10_8_z_up r 1 3)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut7_3_10_us r 7 h8)
    (cut7_8_10_up r 3 h19)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)

theorem seed27771 (r : Model) : Yes (asgn r) (seeds 27771) :=
  moveClause r 27771 (sparseMask 0x9700c5014501ab03d1049704d90625066d06c1087d08a108d509d10b0b0b81307330793095309b31a131a5323735633565) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7134 r) rfl
  let h6 := neg h (eq7133 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 8 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h7)
    (cut3_2_5_8s r h5)
    (cut3_0_5_us r 2 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut8_3_z_us r 3 5 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_0_z_us r 3 2 h23)
    (cut8_5_z_us r 3 0 h17)
    (cut2_3_8_5s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_0_8_us r 2 h10)
    (cut2_5_8_us r 0 h9)
    (cut0_3_z_5s r 2 h13)
    (cut0_8_z_us r 2 3 h16)
    (cut0_2_z_8s r 2 h11)
    (cut0_5_z_us r 2 0 h19)
    (cut5_3_z_us r 0 5 h21)
    (cut5_8_z_us r 0 3 h14)
    (cut5_2_z_8s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed27772 (r : Model) : Yes (asgn r) (seeds 27772) :=
  moveClause r 27772 (sparseMask 0x9700c9016d01ab03d104af04d9070307450791087d08a108e309d10b0b0bc7307f30853095309b31a931ad324b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 8 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h7)
    (cut3_2_6_8s r h5)
    (cut3_0_6_us r 2 h12)
    (cut3_6_z_us r 6 0 h18)
    (cut8_3_z_us r 3 6 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_0_z_us r 3 2 h23)
    (cut8_6_z_us r 3 0 h17)
    (cut2_3_8_6s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_0_8_us r 2 h10)
    (cut2_6_8_us r 0 h9)
    (cut0_3_z_6s r 2 h13)
    (cut0_8_z_us r 2 3 h16)
    (cut0_2_z_8s r 2 h11)
    (cut0_6_z_us r 2 0 h19)
    (cut6_3_z_us r 0 6 h21)
    (cut6_8_z_us r 0 3 h14)
    (cut6_2_z_8s r 0 h8)
    (cut6_0_z_us r 0 2 h24)

theorem seed27773 (r : Model) : Yes (asgn r) (seeds 27773) :=
  moveClause r 27773 (sparseMask 0x9700cd018f01ab03d104c504d907cb0807084b087d08a108ef09d10b0b0c0b308b30913095309b31b131b5326137573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 8 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h7)
    (cut3_2_7_8s r h5)
    (cut3_0_7_us r 2 h12)
    (cut3_7_z_us r 7 0 h18)
    (cut8_3_z_us r 3 7 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_0_z_us r 3 2 h23)
    (cut8_7_z_us r 3 0 h17)
    (cut2_3_8_7s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_0_8_us r 2 h10)
    (cut2_7_8_us r 0 h9)
    (cut0_3_z_7s r 2 h13)
    (cut0_8_z_us r 2 3 h16)
    (cut0_2_z_8s r 2 h11)
    (cut0_7_z_us r 2 0 h19)
    (cut7_3_z_us r 0 7 h21)
    (cut7_8_z_us r 0 3 h14)
    (cut7_2_z_8s r 0 h8)
    (cut7_0_z_us r 0 2 h24)

theorem seed27774 (r : Model) : Yes (asgn r) (seeds 27774) :=
  moveClause r 27774 (sparseMask 0x9700c5028102c303d1049704d9063d066d06c1088f08a108d50a1d0a5f0b0b30cf30d331a131a532373267326935633565) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7134 r) rfl
  let h6 := neg h (eq7133 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 8 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h9)
    (cut3_2_5_8s r h5)
    (cut3_1_5_us r 2 h12)
    (cut3_5_z_us r 5 1 h18)
    (cut8_3_z_us r 3 5 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_1_z_us r 3 2 h23)
    (cut8_5_z_us r 3 1 h17)
    (cut2_3_8_5s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_1_8_us r 2 h7)
    (cut2_5_8_us r 1 h11)
    (cut1_3_z_5s r 2 h13)
    (cut1_8_z_us r 2 3 h16)
    (cut1_2_z_8s r 2 h8)
    (cut1_5_z_us r 2 1 h19)
    (cut5_3_z_us r 1 5 h21)
    (cut5_8_z_us r 1 3 h14)
    (cut5_2_z_8s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed27775 (r : Model) : Yes (asgn r) (seeds 27775) :=
  moveClause r 27775 (sparseMask 0x9700c9029902c303d104af04d9071907450791088f08a108e30a2b0a5f0b0b3111311531a931ad324b3267326936613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 8 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h9)
    (cut3_2_6_8s r h5)
    (cut3_1_6_us r 2 h12)
    (cut3_6_z_us r 6 1 h18)
    (cut8_3_z_us r 3 6 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_1_z_us r 3 2 h23)
    (cut8_6_z_us r 3 1 h17)
    (cut2_3_8_6s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_1_8_us r 2 h7)
    (cut2_6_8_us r 1 h11)
    (cut1_3_z_6s r 2 h13)
    (cut1_8_z_us r 2 3 h16)
    (cut1_2_z_8s r 2 h8)
    (cut1_6_z_us r 2 1 h19)
    (cut6_3_z_us r 1 6 h21)
    (cut6_8_z_us r 1 3 h14)
    (cut6_2_z_8s r 1 h10)
    (cut6_1_z_us r 1 2 h24)

theorem seed27776 (r : Model) : Yes (asgn r) (seeds 27776) :=
  moveClause r 27776 (sparseMask 0x9700cd02af02c303d104c504d907df0807084b088f08a108ef0a370a5f0b0b3151315531b131b532613267326937573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 8 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h9)
    (cut3_2_7_8s r h5)
    (cut3_1_7_us r 2 h12)
    (cut3_7_z_us r 7 1 h18)
    (cut8_3_z_us r 3 7 h20)
    (cut8_2_z_us r 3 8 h22)
    (cut8_1_z_us r 3 2 h23)
    (cut8_7_z_us r 3 1 h17)
    (cut2_3_8_7s r h6)
    (cut2_8_z_us r 8 3 h15)
    (cut2_1_8_us r 2 h7)
    (cut2_7_8_us r 1 h11)
    (cut1_3_z_7s r 2 h13)
    (cut1_8_z_us r 2 3 h16)
    (cut1_2_z_8s r 2 h8)
    (cut1_7_z_us r 2 1 h19)
    (cut7_3_z_us r 1 7 h21)
    (cut7_8_z_us r 1 3 h14)
    (cut7_2_z_8s r 1 h10)
    (cut7_1_z_us r 1 2 h24)

theorem seed27777 (r : Model) : Yes (asgn r) (seeds 27777) :=
  moveClause r 27777 (sparseMask 0x9700c903d104af04d905b105db0745075b079108a108c508e30a7d0b0b0b593199319d31a931ad32413243324b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 2 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h7)
    (cut3_2_6_8s r h5)
    (cut3_4_6_us r 2 h9)
    (cut3_6_z_us r 6 4 h19)
    (cut8_3_z_us r 3 6 h22)
    (cut8_2_z_us r 3 8 h24)
    (cut8_4_z_us r 3 2 h20)
    (cut8_6_z_us r 3 4 h17)
    (cut2_3_8_6s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut2_4_8_us r 2 h13)
    (cut2_6_8_us r 4 h11)
    (cut4_3_z_6s r 2 h8)
    (cut4_8_z_us r 2 3 h15)
    (cut4_2_z_8s r 2 h12)
    (cut4_6_z_us r 2 4 h18)
    (cut6_3_z_us r 4 6 h23)
    (cut6_8_z_us r 4 3 h14)
    (cut6_2_z_8s r 4 h10)
    (cut6_4_z_us r 4 2 h21)

theorem seed27778 (r : Model) : Yes (asgn r) (seeds 27778) :=
  moveClause r 27778 (sparseMask 0x9700cd03d104c504d905c705db0807081b084b08a108c508ef0a7d0b0b0b633199319d31b131b532553257326137573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 2 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h7)
    (cut3_2_7_8s r h5)
    (cut3_4_7_us r 2 h9)
    (cut3_7_z_us r 7 4 h19)
    (cut8_3_z_us r 3 7 h22)
    (cut8_2_z_us r 3 8 h24)
    (cut8_4_z_us r 3 2 h20)
    (cut8_7_z_us r 3 4 h17)
    (cut2_3_8_7s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut2_4_8_us r 2 h13)
    (cut2_7_8_us r 4 h11)
    (cut4_3_z_7s r 2 h8)
    (cut4_8_z_us r 2 3 h15)
    (cut4_2_z_8s r 2 h12)
    (cut4_7_z_us r 2 4 h18)
    (cut7_3_z_us r 4 7 h23)
    (cut7_8_z_us r 4 3 h14)
    (cut7_2_z_8s r 4 h10)
    (cut7_4_z_us r 4 2 h21)

theorem seed27779 (r : Model) : Yes (asgn r) (seeds 27779) :=
  moveClause r 27779 (sparseMask 0x9700d903d104d605db08a108c509a909b509d00a7d0b0b0b753199319d31c5329b329d32ab38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h7)
    (cut3_2_10_8s r h5)
    (cut3_4_10_us r 2 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut8_3_z_10p r 3 h19)
    (cut8_2_z_us r 3 8 h18)
    (cut8_4_z_us r 3 2 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut2_4_8_us r 2 h12)
    (cut2_10_8_us r 4 h10)
    (cut4_3_z_10s r 2 h8)
    (cut4_8_z_us r 2 3 h15)
    (cut4_2_z_8s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

theorem seed27780 (r : Model) : Yes (asgn r) (seeds 27780) :=
  moveClause r 27780 (sparseMask 0x9700c903d104af04d9069b06c106e7076f079108a108d508e30a8b0b0b31a131a531ad323332453247324b356b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq7137 r) rfl
  let h8 := neg h (eq6737 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 2 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h8)
    (cut3_2_6_8s r h5)
    (cut3_5_6_us r 2 h10)
    (cut3_6_z_5s r 6 h11)
    (cut8_3_z_us r 3 6 h22)
    (cut8_2_z_us r 3 8 h24)
    (cut8_5_z_us r 3 2 h20)
    (cut8_6_z_us r 3 5 h18)
    (cut2_3_8_6s r h6)
    (cut2_8_z_us r 8 3 h17)
    (cut2_5_8_us r 2 h14)
    (cut2_6_8_5s r h7)
    (cut5_3_z_6s r 2 h9)
    (cut5_8_z_us r 2 3 h16)
    (cut5_2_z_8s r 2 h13)
    (cut5_6_z_us r 2 5 h19)
    (cut6_3_z_us r 5 6 h23)
    (cut6_8_z_us r 5 3 h15)
    (cut6_2_z_8s r 5 h12)
    (cut6_5_z_us r 5 2 h21)

theorem seed27781 (r : Model) : Yes (asgn r) (seeds 27781) :=
  moveClause r 27781 (sparseMask 0x9700cd03d104c504d906af06c107b1082d084b08a108d508ef0a8b0b0b31a131a531b532353259325b3261356d37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7138 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 2 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h8)
    (cut3_2_7_8s r h5)
    (cut3_5_7_us r 2 h10)
    (cut3_7_z_5s r 7 h11)
    (cut8_3_z_us r 3 7 h22)
    (cut8_2_z_us r 3 8 h24)
    (cut8_5_z_us r 3 2 h20)
    (cut8_7_z_us r 3 5 h18)
    (cut2_3_8_7s r h6)
    (cut2_8_z_us r 8 3 h17)
    (cut2_5_8_us r 2 h14)
    (cut2_7_8_5s r h7)
    (cut5_3_z_7s r 2 h9)
    (cut5_8_z_us r 2 3 h16)
    (cut5_2_z_8s r 2 h13)
    (cut5_7_z_us r 2 5 h19)
    (cut7_3_z_us r 5 7 h23)
    (cut7_8_z_us r 5 3 h15)
    (cut7_2_z_8s r 5 h12)
    (cut7_5_z_us r 5 2 h21)

theorem seed27782 (r : Model) : Yes (asgn r) (seeds 27782) :=
  moveClause r 27782 (sparseMask 0x9700cd03d104c504d90781079107b5083d084b08a108e308ef0a970b0b31a931ad31b53249325d325f3261366d37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7266 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 2 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h8)
    (cut3_2_7_8s r h5)
    (cut3_6_7_us r 2 h10)
    (cut3_7_z_6s r 7 h11)
    (cut8_3_z_us r 3 7 h22)
    (cut8_2_z_us r 3 8 h24)
    (cut8_6_z_us r 3 2 h20)
    (cut8_7_z_us r 3 6 h18)
    (cut2_3_8_7s r h6)
    (cut2_8_z_us r 8 3 h17)
    (cut2_6_8_us r 2 h14)
    (cut2_7_8_6s r h7)
    (cut6_3_z_7s r 2 h9)
    (cut6_8_z_us r 2 3 h16)
    (cut6_2_z_8s r 2 h13)
    (cut6_7_z_us r 2 6 h19)
    (cut7_3_z_us r 6 7 h23)
    (cut7_8_z_us r 6 3 h15)
    (cut7_2_z_8s r 6 h12)
    (cut7_6_z_us r 6 2 h21)

theorem seed27783 (r : Model) : Yes (asgn r) (seeds 27783) :=
  moveClause r 27783 (sparseMask 0x9700c503d103e204d904ea061b06c006d008a108f60957096e0aaf0b0b31bd323732393287328933833563356538373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h13)
    (cut3_2_5_8s r h7)
    (cut3_9_5_us r 2 h12)
    (cut3_5_z_9s r 5 h11)
    (cut8_3_z_us r 3 5 h17)
    (cut8_2_z_us r 3 8 h18)
    (cut8_9_z_up r 3 2 h24)
    (cut8_5_z_9p r 3 h21)
    (cut2_3_8_5s r h8)
    (cut2_8_z_us r 8 3 h16)
    (cut2_9_8_us r 2 h14)
    (cut2_5_8_9s r h6)
    (cut9_3_z_up r 2 5 h20)
    (cut9_8_z_up r 2 3 h23)
    (cut9_2_z_up r 2 8 h19)
    (cut9_5_z_up r 2 9 h22)
    (cut5_3_9_us r 5 h10)
    (cut5_8_9_us r 3 h9)
    (cut5_2_9_8s r h5)
    (cut5_9_z_us r 9 2 h15)

theorem seed27784 (r : Model) : Yes (asgn r) (seeds 27784) :=
  moveClause r 27784 (sparseMask 0x9700c903d103e204d904ea06f90790079e08a108f60961096e0aaf0b0b31bd324b324d328b328d33ff36613663383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7261 r) rfl
  let h8 := neg h (eq7260 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_2_6_8s r h7)
    (cut3_9_6_us r 2 h12)
    (cut3_6_z_9s r 6 h11)
    (cut8_3_z_us r 3 6 h17)
    (cut8_2_z_us r 3 8 h18)
    (cut8_9_z_up r 3 2 h24)
    (cut8_6_z_9p r 3 h21)
    (cut2_3_8_6s r h8)
    (cut2_8_z_us r 8 3 h16)
    (cut2_9_8_us r 2 h14)
    (cut2_6_8_9s r h6)
    (cut9_3_z_up r 2 6 h20)
    (cut9_8_z_up r 2 3 h23)
    (cut9_2_z_up r 2 8 h19)
    (cut9_6_z_up r 2 9 h22)
    (cut6_3_9_us r 6 h10)
    (cut6_8_9_us r 3 h9)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h15)

theorem seed27785 (r : Model) : Yes (asgn r) (seeds 27785) :=
  moveClause r 27785 (sparseMask 0x9700cd03bc03d103e204d904ea07c1084a085608a108ee08f60969096e0aaf0b0b31bd32613263328f329137573759383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 2 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_2_7_8s r h6)
    (cut3_9_7_us r 2 h10)
    (cut3_7_z_9s r 7 h9)
    (cut8_3_z_us r 3 7 h15)
    (cut8_2_z_us r 3 8 h16)
    (cut8_9_z_up r 3 2 h24)
    (cut8_7_z_9p r 3 h20)
    (cut2_3_8_7s r h7)
    (cut2_8_z_us r 8 3 h14)
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut9_3_z_up r 2 7 h19)
    (cut9_8_z_up r 2 3 h23)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut7_3_9_us r 7 h8)
    (cut7_8_9_up r 3 h22)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h13)

theorem seed27786 (r : Model) : Yes (asgn r) (seeds 27786) :=
  moveClause r 27786 (sparseMask 0x9700d903d103e204d608a108f6096e09810aaf0b0b31bd329532ab32ad384138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h9)
    (cut3_2_10_8s r h5)
    (cut3_9_10_us r 2 h8)
    (cut3_10_z_9s r 10 h10)
    (cut8_3_z_10p r 3 h15)
    (cut8_2_z_us r 3 8 h13)
    (cut8_9_z_up r 3 2 h17)
    (cut8_10_z_9p r 3)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h12)
    (cut2_9_8_us r 2 h11)
    (cut2_10_8_9s r h7)
    (cut9_3_z_10p r 2)
    (cut9_8_z_up r 2 3 h16)
    (cut9_2_z_up r 2 8 h14)
    (cut9_10_z_up r 2 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)

theorem seed27787 (r : Model) : Yes (asgn r) (seeds 27787) :=
  moveClause r 27787 (sparseMask 0x9700c903d104d906ff078e08a109c709d00ab30b0b31c5324b324f32a332a5340d36613663384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7261 r) rfl
  let h8 := neg h (eq7260 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 2 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_2_6_8s r h7)
    (cut3_10_6_us r 2 h12)
    (cut3_6_z_10s r 6 h11)
    (cut8_3_z_us r 3 6 h17)
    (cut8_2_z_us r 3 8 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_6_z_10p r 3 h19)
    (cut2_3_8_6s r h8)
    (cut2_8_z_us r 8 3 h16)
    (cut2_10_8_us r 2 h14)
    (cut2_6_8_10s r h6)
    (cut10_3_z_up r 2 6)
    (cut10_8_z_up r 2 3)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut6_3_10_us r 6 h10)
    (cut6_8_10_us r 3 h9)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h15)

theorem seed27788 (r : Model) : Yes (asgn r) (seeds 27788) :=
  moveClause r 27788 (sparseMask 0x9700cd03ba03d104d907c7084808a108ec09cd09d00ab30b0b31c53261326532a732a9375737593853) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 2 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_2_7_8s r h6)
    (cut3_10_7_us r 2 h10)
    (cut3_7_z_10s r 7 h9)
    (cut8_3_z_us r 3 7 h15)
    (cut8_2_z_us r 3 8 h16)
    (cut8_10_z_up r 3 2 h20)
    (cut8_7_z_10p r 3 h18)
    (cut2_3_8_7s r h7)
    (cut2_8_z_us r 8 3 h14)
    (cut2_10_8_us r 2 h12)
    (cut2_7_8_10s r h5)
    (cut10_3_z_up r 2 7)
    (cut10_8_z_up r 2 3)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut7_3_10_us r 7 h8)
    (cut7_8_10_up r 3 h19)
    (cut7_2_10_8p r h17)
    (cut7_10_z_us r 10 2 h13)

theorem seed27789 (r : Model) : Yes (asgn r) (seeds 27789) :=
  moveClause r 27789 (sparseMask 0x9700d503d104d808a1090f09d00ab30b0b31c53293329532ad382f38313855) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_9_us r 3 h10)
    (cut3_2_9_8s r h6)
    (cut3_10_9_us r 2 h9)
    (cut3_9_z_10s r 9 h8)
    (cut8_3_z_9p r 3 h14)
    (cut8_2_z_us r 3 8 h13)
    (cut8_10_z_up r 3 2 h15)
    (cut8_9_z_10p r 3)
    (cut2_3_8_9s r h7)
    (cut2_8_z_us r 8 3 h12)
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut10_3_z_up r 2 9)
    (cut10_8_z_up r 2 3)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed27790 (r : Model) : Yes (asgn r) (seeds 27790) :=
  moveClause r 27790 (sparseMask 0x41904d804ea051b05db05ec06c106d008c508d508f608fd0957096e0b0b0b4d323932873289329332d332d535e338573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7197 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1197 r) rfl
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
  fiveTest r.q 3 8 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h10)
    (cut3_4_9_8s r h6)
    (cut3_5_9_us r 4 h12)
    (cut3_9_z_5s r 9 h13)
    (cut8_3_z_9p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_5_z_us r 3 4 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut4_3_8_9s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_5_8_us r 4 h9)
    (cut4_9_8_5s r h7)
    (cut5_3_z_9s r 4 h11)
    (cut5_8_z_us r 4 3 h15)
    (cut5_4_z_8s r 4 h8)
    (cut5_9_z_us r 4 5 h14)
    (cut9_3_z_up r 5 9 h20)
    (cut9_8_z_up r 5 3 h23)
    (cut9_4_z_up r 5 8 h21)
    (cut9_5_z_up r 5 4 h22)

theorem seed27791 (r : Model) : Yes (asgn r) (seeds 27791) :=
  moveClause r 27791 (sparseMask 0x41f04d6051b05db06c108c508d5097109bf09d00b0b0b4d323b329f32a132ab32d332d535e538673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_4_10_8s r h6)
    (cut3_5_10_us r 4 h12)
    (cut3_10_z_5s r 10 h13)
    (cut8_3_z_10p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_5_z_us r 3 4 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut4_3_8_10s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_5_8_us r 4 h9)
    (cut4_10_8_5s r h7)
    (cut5_3_z_10s r 4 h11)
    (cut5_8_z_us r 4 3 h15)
    (cut5_4_z_8s r 4 h8)
    (cut5_10_z_us r 4 5 h14)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut10_4_z_up r 5 8)
    (cut10_5_z_up r 5 4)

theorem seed27792 (r : Model) : Yes (asgn r) (seeds 27792) :=
  moveClause r 27792 (sparseMask 0x40d04c504d9051b05db0781079107b5083d084b08c508e308ef0b0b0b593249325d325f326132d732d932dd36dd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq7322 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 8 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_4_7_8s r h6)
    (cut3_6_7_us r 4 h13)
    (cut3_7_z_6s r 7 h14)
    (cut8_3_z_us r 3 7 h23)
    (cut8_4_z_us r 3 8 h22)
    (cut8_6_z_us r 3 4 h20)
    (cut8_7_z_us r 3 6 h18)
    (cut4_3_8_7s r h5)
    (cut4_8_z_us r 8 3 h17)
    (cut4_6_8_us r 4 h10)
    (cut4_7_8_6s r h7)
    (cut6_3_z_7s r 4 h12)
    (cut6_8_z_us r 4 3 h16)
    (cut6_4_z_8s r 4 h9)
    (cut6_7_z_us r 4 6 h19)
    (cut7_3_z_us r 6 7 h24)
    (cut7_8_z_us r 6 3 h15)
    (cut7_4_z_8s r 6 h8)
    (cut7_6_z_us r 6 4 h21)

theorem seed27793 (r : Model) : Yes (asgn r) (seeds 27793) :=
  moveClause r 27793 (sparseMask 0x41904d804ea051b05db05ec0791079e08c508e308f609010961096e0b0b0b59324d328b328d329332d732d936df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7323 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq1202 r) rfl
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
  fiveTest r.q 3 8 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h10)
    (cut3_4_9_8s r h6)
    (cut3_6_9_us r 4 h12)
    (cut3_9_z_6s r 9 h13)
    (cut8_3_z_9p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_6_z_us r 3 4 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut4_3_8_9s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_6_8_us r 4 h9)
    (cut4_9_8_6s r h7)
    (cut6_3_z_9s r 4 h11)
    (cut6_8_z_us r 4 3 h15)
    (cut6_4_z_8s r 4 h8)
    (cut6_9_z_us r 4 6 h14)
    (cut9_3_z_up r 6 9 h20)
    (cut9_8_z_up r 6 3 h23)
    (cut9_4_z_up r 6 8 h21)
    (cut9_6_z_up r 6 4 h22)

theorem seed27794 (r : Model) : Yes (asgn r) (seeds 27794) :=
  moveClause r 27794 (sparseMask 0x41f04d6051b05db079108c508e3097509c709d00b0b0b59324f32a332a532ab32d732d936e138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7324 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_4_10_8s r h6)
    (cut3_6_10_us r 4 h12)
    (cut3_10_z_6s r 10 h13)
    (cut8_3_z_10p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_6_z_us r 3 4 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut4_3_8_10s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_6_8_us r 4 h9)
    (cut4_10_8_6s r h7)
    (cut6_3_z_10s r 4 h11)
    (cut6_8_z_us r 4 3 h15)
    (cut6_4_z_8s r 4 h8)
    (cut6_10_z_us r 4 6 h14)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut10_4_z_up r 6 8)
    (cut10_6_z_up r 6 4)

theorem seed27795 (r : Model) : Yes (asgn r) (seeds 27795) :=
  moveClause r 27795 (sparseMask 0x41904d804ea051b05db05ec084b085608c508ef08f609050969096e0b0b0b633263328f3291329332db32dd37cb38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6771 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h10)
    (cut3_4_9_8s r h6)
    (cut3_7_9_us r 4 h12)
    (cut3_9_z_7s r 9 h13)
    (cut8_3_z_9p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_7_z_us r 3 4 h17)
    (cut8_9_z_up r 3 7 h24)
    (cut4_3_8_9s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h7)
    (cut7_3_z_9s r 4 h11)
    (cut7_8_z_us r 4 3 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h14)
    (cut9_3_z_up r 7 9 h20)
    (cut9_8_z_up r 7 3 h23)
    (cut9_4_z_up r 7 8 h21)
    (cut9_7_z_up r 7 4 h22)

theorem seed27796 (r : Model) : Yes (asgn r) (seeds 27796) :=
  moveClause r 27796 (sparseMask 0x41f04d6051b05db084b08c508ef097909cd09d00b0b0b63326532a732a932ab32db32dd37cd38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6783 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_4_10_8s r h6)
    (cut3_7_10_us r 4 h12)
    (cut3_10_z_7s r 10 h13)
    (cut8_3_z_10p r 3 h19)
    (cut8_4_z_us r 3 8 h18)
    (cut8_7_z_us r 3 4 h17)
    (cut8_10_z_up r 3 7 h20)
    (cut4_3_8_10s r h5)
    (cut4_8_z_us r 8 3 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h7)
    (cut7_3_z_10s r 4 h11)
    (cut7_8_z_us r 4 3 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed27797 (r : Model) : Yes (asgn r) (seeds 27797) :=
  moveClause r 27797 (sparseMask 0x40704d904ea051b05db05ec06f90790079e08c508f60961096e0b0b0b71324b324d328b328d32df33ff36a536a7387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h14)
    (cut3_4_6_8s r h8)
    (cut3_9_6_us r 4 h13)
    (cut3_6_z_9s r 6 h12)
    (cut8_3_z_us r 3 6 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut8_6_z_9p r 3 h21)
    (cut4_3_8_6s r h7)
    (cut4_8_z_us r 8 3 h16)
    (cut4_9_8_us r 4 h10)
    (cut4_6_8_9s r h6)
    (cut9_3_z_up r 4 6 h19)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h20)
    (cut9_6_z_up r 4 9 h22)
    (cut6_3_9_us r 6 h11)
    (cut6_8_9_us r 3 h9)
    (cut6_4_9_8s r h5)
    (cut6_9_z_us r 9 4 h15)

theorem seed27798 (r : Model) : Yes (asgn r) (seeds 27798) :=
  moveClause r 27798 (sparseMask 0x40d04d904ea051b05c605db05ec07c1084a085608c508ee08f60969096e0b0b0b7132613263328f329132df37933795387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_4_7_8s r h7)
    (cut3_9_7_us r 4 h11)
    (cut3_7_z_9s r 7 h10)
    (cut8_3_z_us r 3 7 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut8_9_z_up r 3 4 h24)
    (cut8_7_z_9p r 3 h20)
    (cut4_3_8_7s r h6)
    (cut4_8_z_us r 8 3 h14)
    (cut4_9_8_us r 4 h8)
    (cut4_7_8_9s r h5)
    (cut9_3_z_up r 4 7 h17)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut7_3_9_us r 7 h9)
    (cut7_8_9_up r 3 h22)
    (cut7_4_9_8p r h18)
    (cut7_9_z_us r 9 4 h13)

theorem seed27799 (r : Model) : Yes (asgn r) (seeds 27799) :=
  moveClause r 27799 (sparseMask 0xcd010b04d904ea05c605db05ec07c1084a085608c508ee08f60969096e0b0b0b7132613263328f329132df37933795387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 4 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_4_7_8s r h7)
    (cut3_9_7_us r 4 h11)
    (cut3_7_z_9s r 7 h10)
    (cut8_3_z_us r 3 7 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut8_9_z_up r 3 4 h24)
    (cut8_7_z_9p r 3 h20)
    (cut4_3_8_7s r h6)
    (cut4_8_z_us r 8 3 h14)
    (cut4_9_8_us r 4 h8)
    (cut4_7_8_9s r h5)
    (cut9_3_z_up r 4 7 h17)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut7_3_9_us r 7 h9)
    (cut7_8_9_up r 3 h22)
    (cut7_4_9_8p r h18)
    (cut7_9_z_us r 9 4 h13)

theorem seed27800 (r : Model) : Yes (asgn r) (seeds 27800) :=
  moveClause r 27800 (sparseMask 0x41f04d6051b05db05ec08c508f6096e09810b0b0b71329532ab32ad32df386738693881) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7520 r) rfl
  let h7 := neg h (eq7519 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_4_10_8s r h7)
    (cut3_9_10_us r 4 h9)
    (cut3_10_z_9s r 10 h11)
    (cut8_3_z_10p r 3 h14)
    (cut8_4_z_us r 3 8 h13)
    (cut8_9_z_up r 3 4 h17)
    (cut8_10_z_9p r 3)
    (cut4_3_8_10s r h6)
    (cut4_8_z_us r 8 3 h12)
    (cut4_9_8_us r 4 h8)
    (cut4_10_8_9s r h5)
    (cut9_3_z_10p r 4)
    (cut9_8_z_up r 4 3 h16)
    (cut9_4_z_up r 4 8 h15)
    (cut9_10_z_up r 4 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed27801 (r : Model) : Yes (asgn r) (seeds 27801) :=
  moveClause r 27801 (sparseMask 0x40704d9051b05db06ff078e08c509c709d00b0b0b75324b324f32a332a532e1340d36a536a738873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h14)
    (cut3_4_6_8s r h8)
    (cut3_10_6_us r 4 h13)
    (cut3_6_z_10s r 6 h12)
    (cut8_3_z_us r 3 6 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut8_6_z_10p r 3 h19)
    (cut4_3_8_6s r h7)
    (cut4_8_z_us r 8 3 h16)
    (cut4_10_8_us r 4 h10)
    (cut4_6_8_10s r h6)
    (cut10_3_z_up r 4 6)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h11)
    (cut6_8_10_us r 3 h9)
    (cut6_4_10_8s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed27802 (r : Model) : Yes (asgn r) (seeds 27802) :=
  moveClause r 27802 (sparseMask 0xc9010b04d905db06ff078e08c509c709d00b0b0b75324b324f32a332a532e1340d36a536a738873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 4 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h14)
    (cut3_4_6_8s r h8)
    (cut3_10_6_us r 4 h13)
    (cut3_6_z_10s r 6 h12)
    (cut8_3_z_us r 3 6 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut8_6_z_10p r 3 h19)
    (cut4_3_8_6s r h7)
    (cut4_8_z_us r 8 3 h16)
    (cut4_10_8_us r 4 h10)
    (cut4_6_8_10s r h6)
    (cut10_3_z_up r 4 6)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h11)
    (cut6_8_10_us r 3 h9)
    (cut6_4_10_8s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed27803 (r : Model) : Yes (asgn r) (seeds 27803) :=
  moveClause r 27803 (sparseMask 0x40d04d9051b05c405db07c7084808c508ec09cd09d00b0b0b753261326532a732a932e137933795388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_4_7_8s r h7)
    (cut3_10_7_us r 4 h11)
    (cut3_7_z_10s r 7 h10)
    (cut8_3_z_us r 3 7 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut8_10_z_up r 3 4 h20)
    (cut8_7_z_10p r 3 h18)
    (cut4_3_8_7s r h6)
    (cut4_8_z_us r 8 3 h14)
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut10_3_z_up r 4 7)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h9)
    (cut7_8_10_up r 3 h19)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h13)

theorem seed27804 (r : Model) : Yes (asgn r) (seeds 27804) :=
  moveClause r 27804 (sparseMask 0xcd010b04d905c405db07c7084808c508ec09cd09d00b0b0b753261326532a732a932e137933795388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 4 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_4_7_8s r h7)
    (cut3_10_7_us r 4 h11)
    (cut3_7_z_10s r 7 h10)
    (cut8_3_z_us r 3 7 h16)
    (cut8_4_z_us r 3 8 h15)
    (cut8_10_z_up r 3 4 h20)
    (cut8_7_z_10p r 3 h18)
    (cut4_3_8_7s r h6)
    (cut4_8_z_us r 8 3 h14)
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut10_3_z_up r 4 7)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h9)
    (cut7_8_10_up r 3 h19)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h13)

theorem seed27805 (r : Model) : Yes (asgn r) (seeds 27805) :=
  moveClause r 27805 (sparseMask 0x41904d8051b05db08c5090f09d00b0b0b753293329532ad32e138573859388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7512 r) rfl
  let h7 := neg h (eq7511 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_9_us r 3 h11)
    (cut3_4_9_8s r h7)
    (cut3_10_9_us r 4 h10)
    (cut3_9_z_10s r 9 h9)
    (cut8_3_z_9p r 3 h14)
    (cut8_4_z_us r 3 8 h13)
    (cut8_10_z_up r 3 4 h15)
    (cut8_9_z_10p r 3)
    (cut4_3_8_9s r h6)
    (cut4_8_z_us r 8 3 h12)
    (cut4_10_8_us r 4 h8)
    (cut4_9_8_10s r h5)
    (cut10_3_z_up r 4 9)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed27806 (r : Model) : Yes (asgn r) (seeds 27806) :=
  moveClause r 27806 (sparseMask 0x3300c90139016d01ab04af04d906c10745079108d508e30b0b0bc730e130f330f530fb324b331733193363336536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6840 r) rfl
  let h10 := neg h (eq6839 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 8 5 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h11)
    (cut3_5_6_8s r h6)
    (cut3_0_6_5s r h9)
    (cut3_6_z_us r 6 0 h19)
    (cut8_3_z_us r 3 6 h21)
    (cut8_5_z_us r 3 8 h20)
    (cut8_0_z_us r 3 5 h23)
    (cut8_6_z_us r 3 0 h18)
    (cut5_3_8_6s r h5)
    (cut5_8_z_us r 8 3 h17)
    (cut5_0_8_us r 5 h12)
    (cut5_6_8_us r 0 h8)
    (cut0_3_5_6s r h10)
    (cut0_8_5_us r 3 h13)
    (cut0_5_z_8s r 5 h14)
    (cut0_6_5_us r 0 h15)
    (cut6_3_z_us r 0 6 h22)
    (cut6_8_z_us r 0 3 h16)
    (cut6_5_z_8s r 0 h7)
    (cut6_0_z_us r 0 5 h24)

theorem seed27807 (r : Model) : Yes (asgn r) (seeds 27807) :=
  moveClause r 27807 (sparseMask 0x41f04d6050905db061506c108d509a909d00b0b0b7532ab32b332b732d332d5337335c335c5386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6785 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h14)
    (cut3_5_10_8s r h6)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut8_3_z_10p r 3 h19)
    (cut8_5_z_us r 3 8 h17)
    (cut8_4_z_us r 3 5 h18)
    (cut8_10_z_up r 3 4 h20)
    (cut5_3_8_10s r h5)
    (cut5_8_z_us r 8 3 h16)
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h9)
    (cut4_3_5_10s r h7)
    (cut4_8_5_us r 3 h13)
    (cut4_5_z_8s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_5_z_up r 4 8)
    (cut10_4_z_up r 4 5)

theorem seed27808 (r : Model) : Yes (asgn r) (seeds 27808) :=
  moveClause r 27808 (sparseMask 0x40d04c504d9061506c106e70781079107b5083d084b08d508e308ef0b0b3249325f326133633365336b35a336fd37973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq7338 r) rfl
  let h8 := neg h (eq7165 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 8 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_5_7_8s r h6)
    (cut3_6_7_5s r h8)
    (cut3_7_z_6s r 7 h14)
    (cut8_3_z_us r 3 7 h23)
    (cut8_5_z_us r 3 8 h22)
    (cut8_6_z_us r 3 5 h20)
    (cut8_7_z_us r 3 6 h18)
    (cut5_3_8_7s r h5)
    (cut5_8_z_us r 8 3 h17)
    (cut5_6_8_us r 5 h11)
    (cut5_7_8_6s r h7)
    (cut6_3_z_7s r 5 h13)
    (cut6_8_z_us r 5 3 h16)
    (cut6_5_z_8s r 5 h10)
    (cut6_7_z_us r 5 6 h19)
    (cut7_3_z_us r 6 7 h24)
    (cut7_8_z_us r 6 3 h15)
    (cut7_5_z_8s r 6 h9)
    (cut7_6_z_us r 6 5 h21)

theorem seed27809 (r : Model) : Yes (asgn r) (seeds 27809) :=
  moveClause r 27809 (sparseMask 0x41f04d6061506c106e7079108d508e3097509c709d00b0b324f32a532ab3363336535c73701386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7340 r) rfl
  let h8 := neg h (eq7183 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h11)
    (cut3_5_10_8s r h6)
    (cut3_6_10_5s r h8)
    (cut3_10_z_6s r 10 h13)
    (cut8_3_z_10p r 3 h19)
    (cut8_5_z_us r 3 8 h18)
    (cut8_6_z_us r 3 5 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut5_3_8_10s r h5)
    (cut5_8_z_us r 8 3 h16)
    (cut5_6_8_us r 5 h10)
    (cut5_10_8_6s r h7)
    (cut6_3_z_10s r 5 h12)
    (cut6_8_z_us r 5 3 h15)
    (cut6_5_z_8s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)

theorem seed27810 (r : Model) : Yes (asgn r) (seeds 27810) :=
  moveClause r 27810 (sparseMask 0x41f04d6061506c107b1084b08d508ef097909cd09d00b0b326532a932ab3369336b35c937ed386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7458 r) rfl
  let h8 := neg h (eq7184 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h11)
    (cut3_5_10_8s r h6)
    (cut3_7_10_5s r h8)
    (cut3_10_z_7s r 10 h13)
    (cut8_3_z_10p r 3 h19)
    (cut8_5_z_us r 3 8 h18)
    (cut8_7_z_us r 3 5 h17)
    (cut8_10_z_up r 3 7 h20)
    (cut5_3_8_10s r h5)
    (cut5_8_z_us r 8 3 h16)
    (cut5_7_8_us r 5 h10)
    (cut5_10_8_7s r h7)
    (cut7_3_z_10s r 5 h12)
    (cut7_8_z_us r 5 3 h15)
    (cut7_5_z_8s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)

theorem seed27811 (r : Model) : Yes (asgn r) (seeds 27811) :=
  moveClause r 27811 (sparseMask 0x4d904ea052105da05ec061506c106d008b308d508f608fd096e0b0b0b413239326f32713283328532b532ef336f38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h16)
    (cut3_5_z_8s r 4 h13)
    (cut3_9_z_5s r 4 h14)
    (cut3_4_z_9s r 4 h11)
    (cut8_3_z_us r 3 4 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut8_4_z_9p r 3 h20)
    (cut5_3_8_us r 4 h12)
    (cut5_8_z_us r 8 3 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_4_8_9s r h5)
    (cut9_3_z_up r 5 4 h19)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut4_3_9_us r 4 h10)
    (cut4_8_9_us r 3 h8)
    (cut4_5_9_8s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed27812 (r : Model) : Yes (asgn r) (seeds 27812) :=
  moveClause r 27812 (sparseMask 0x40d04d904ea061506ae06c106d007c1084a085608d508ee08f608fd0969096e0b0b3261328f3291336f35a7379737993893) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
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
  fiveTest r.q 3 8 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_5_7_8s r h7)
    (cut3_9_7_5s r h8)
    (cut3_7_z_9s r 7 h11)
    (cut8_3_z_us r 3 7 h16)
    (cut8_5_z_us r 3 8 h15)
    (cut8_9_z_up r 3 5 h24)
    (cut8_7_z_9p r 3 h20)
    (cut5_3_8_7s r h6)
    (cut5_8_z_us r 8 3 h14)
    (cut5_9_8_us r 5 h9)
    (cut5_7_8_9s r h5)
    (cut9_3_z_up r 5 7 h17)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h19)
    (cut9_7_z_up r 5 9 h21)
    (cut7_3_9_us r 7 h10)
    (cut7_8_9_up r 3 h22)
    (cut7_5_9_8p r h18)
    (cut7_9_z_us r 9 5 h13)

theorem seed27813 (r : Model) : Yes (asgn r) (seeds 27813) :=
  moveClause r 27813 (sparseMask 0x41f04d6061506c106d008d508f608fd096e09810b0b329532ab336f35cd386b386d3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7522 r) rfl
  let h7 := neg h (eq7521 r) rfl
  let h8 := neg h (eq7186 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_5_10_8s r h7)
    (cut3_9_10_5s r h8)
    (cut3_10_z_9s r 10 h11)
    (cut8_3_z_10p r 3 h14)
    (cut8_5_z_us r 3 8 h13)
    (cut8_9_z_up r 3 5 h17)
    (cut8_10_z_9p r 3)
    (cut5_3_8_10s r h6)
    (cut5_8_z_us r 8 3 h12)
    (cut5_9_8_us r 5 h9)
    (cut5_10_8_9s r h5)
    (cut9_3_z_10p r 5)
    (cut9_8_z_up r 5 3 h16)
    (cut9_5_z_up r 5 8 h15)
    (cut9_10_z_up r 5 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)

theorem seed27814 (r : Model) : Yes (asgn r) (seeds 27814) :=
  moveClause r 27814 (sparseMask 0x40d04d9061506ac06c107c7084808d508ec097109cd09d00b0b326132a732a9337335a937973799389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTest r.q 3 8 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_5_7_8s r h7)
    (cut3_10_7_5s r h8)
    (cut3_7_z_10s r 7 h11)
    (cut8_3_z_us r 3 7 h16)
    (cut8_5_z_us r 3 8 h15)
    (cut8_10_z_up r 3 5 h20)
    (cut8_7_z_10p r 3 h18)
    (cut5_3_8_7s r h6)
    (cut5_8_z_us r 8 3 h14)
    (cut5_10_8_us r 5 h9)
    (cut5_7_8_10s r h5)
    (cut10_3_z_up r 5 7)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)
    (cut10_7_z_up r 5 10)
    (cut7_3_10_us r 7 h10)
    (cut7_8_10_up r 3 h19)
    (cut7_5_10_8p r h17)
    (cut7_10_z_us r 10 5 h13)

theorem seed27815 (r : Model) : Yes (asgn r) (seeds 27815) :=
  moveClause r 27815 (sparseMask 0x41904d8061506c108d5090f097109d00b0b329332ad337335c1385b385d389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7514 r) rfl
  let h7 := neg h (eq7513 r) rfl
  let h8 := neg h (eq7180 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_9_us r 3 h11)
    (cut3_5_9_8s r h7)
    (cut3_10_9_5s r h8)
    (cut3_9_z_10s r 9 h10)
    (cut8_3_z_9p r 3 h14)
    (cut8_5_z_us r 3 8 h13)
    (cut8_10_z_up r 3 5 h15)
    (cut8_9_z_10p r 3)
    (cut5_3_8_9s r h6)
    (cut5_8_z_us r 8 3 h12)
    (cut5_10_8_us r 5 h9)
    (cut5_9_8_10s r h5)
    (cut10_3_z_up r 5 9)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)

theorem seed27816 (r : Model) : Yes (asgn r) (seeds 27816) :=
  moveClause r 27816 (sparseMask 0xcd016101e502af02c304c504d907910807084b08e308ef0a370b0b312d313731a731ab326133eb33ed35fb35fd379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7210 r) rfl
  let h8 := neg h (eq7209 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 8 6 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_6_7_8s r h6)
    (cut3_1_7_6s r h7)
    (cut3_7_z_us r 7 1 h19)
    (cut8_3_z_us r 3 7 h21)
    (cut8_6_z_us r 3 8 h20)
    (cut8_1_z_us r 3 6 h23)
    (cut8_7_z_us r 3 1 h18)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h17)
    (cut6_1_8_us r 6 h12)
    (cut6_7_8_us r 1 h10)
    (cut1_3_6_7s r h8)
    (cut1_8_6_us r 3 h14)
    (cut1_6_z_8s r 6 h13)
    (cut1_7_6_us r 1 h15)
    (cut7_3_z_us r 1 7 h22)
    (cut7_8_z_us r 1 3 h16)
    (cut7_6_z_8s r 1 h9)
    (cut7_1_z_us r 1 6 h24)

theorem seed27817 (r : Model) : Yes (asgn r) (seeds 27817) :=
  moveClause r 27817 (sparseMask 0x41904d804ea050f05db05ec06f30791079e08e308f6093d096e0b0b0b71329332bf32c132d732d933f136b336b5385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7302 r) rfl
  let h8 := neg h (eq7301 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6773 r) rfl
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
  fiveTest r.q 3 8 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h14)
    (cut3_6_9_8s r h6)
    (cut3_4_9_6s r h8)
    (cut3_9_z_us r 9 4 h15)
    (cut8_3_z_9p r 3 h19)
    (cut8_6_z_us r 3 8 h17)
    (cut8_4_z_us r 3 6 h18)
    (cut8_9_z_up r 3 4 h24)
    (cut6_3_8_9s r h5)
    (cut6_8_z_us r 8 3 h16)
    (cut6_4_8_us r 6 h10)
    (cut6_9_8_us r 4 h9)
    (cut4_3_6_9s r h7)
    (cut4_8_6_us r 3 h13)
    (cut4_6_z_8s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_3_z_up r 4 9 h20)
    (cut9_8_z_up r 4 3 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut9_4_z_up r 4 6 h21)

theorem seed27818 (r : Model) : Yes (asgn r) (seeds 27818) :=
  moveClause r 27818 (sparseMask 0x41f04d6050f05db06f3079108e309a909d00b0b0b7532ab32bf32c332d732d933f536c136c3386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6785 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h14)
    (cut3_6_10_8s r h6)
    (cut3_4_10_6s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut8_3_z_10p r 3 h19)
    (cut8_6_z_us r 3 8 h17)
    (cut8_4_z_us r 3 6 h18)
    (cut8_10_z_up r 3 4 h20)
    (cut6_3_8_10s r h5)
    (cut6_8_z_us r 8 3 h16)
    (cut6_4_8_us r 6 h10)
    (cut6_10_8_us r 4 h9)
    (cut4_3_6_10s r h7)
    (cut4_8_6_us r 3 h13)
    (cut4_6_z_8s r 6 h11)
    (cut4_10_6_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_6_z_up r 4 8)
    (cut10_4_z_up r 4 6)

theorem seed27819 (r : Model) : Yes (asgn r) (seeds 27819) :=
  moveClause r 27819 (sparseMask 0x40d04c504d9060906af06c106f3079107b1084b08e308ef0b0b32353261334133453363336533eb33ed369b369d379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6748 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTest r.q 3 8 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h15)
    (cut3_6_7_8s r h6)
    (cut3_5_7_6s r h8)
    (cut3_7_z_5s r 7 h16)
    (cut8_3_z_us r 3 7 h23)
    (cut8_6_z_us r 3 8 h20)
    (cut8_5_z_us r 3 6 h21)
    (cut8_7_z_us r 3 5 h19)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h18)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h10)
    (cut5_3_6_7s r h7)
    (cut5_8_6_us r 3 h13)
    (cut5_6_z_8s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_3_z_us r 5 7 h24)
    (cut7_8_z_us r 5 3 h17)
    (cut7_6_z_8s r 5 h9)
    (cut7_5_z_us r 5 6 h22)

theorem seed27820 (r : Model) : Yes (asgn r) (seeds 27820) :=
  moveClause r 27820 (sparseMask 0xc5016104c504d9060f06af06c1079107b5084b08e308ef0b0b32373259325b32753341335733eb33ed359735af37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7171 r) rfl
  let h8 := neg h (eq7159 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6745 r) rfl
  let h15 := neg h (eq6744 r) rfl
  let h16 := neg h (eq6727 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 8 6 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h16)
    (cut3_6_5_8s r h7)
    (cut3_7_5_6s r h8)
    (cut3_5_z_7s r 5 h15)
    (cut8_3_z_us r 3 5 h23)
    (cut8_6_z_us r 3 8 h20)
    (cut8_7_z_us r 3 6 h19)
    (cut8_5_z_us r 3 7 h21)
    (cut6_3_8_us r 5 h13)
    (cut6_8_z_us r 8 3 h18)
    (cut6_7_8_us r 6 h10)
    (cut6_5_8_7s r h5)
    (cut7_3_z_us r 6 5 h24)
    (cut7_8_z_us r 6 3 h17)
    (cut7_6_z_8s r 6 h9)
    (cut7_5_z_us r 6 7 h22)
    (cut5_3_7_us r 5 h14)
    (cut5_8_7_us r 3 h11)
    (cut5_6_7_8s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed27821 (r : Model) : Yes (asgn r) (seeds 27821) :=
  moveClause r 27821 (sparseMask 0x41f04d606f3079107b5084b08e308ef097909c609cd09d00b0b326532a932ab33eb33ed36c9386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7312 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h10)
    (cut3_6_10_8s r h6)
    (cut3_7_10_6s r h7)
    (cut3_10_z_7s r 10 h12)
    (cut8_3_z_10p r 3 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_7_z_us r 3 6 h16)
    (cut8_10_z_up r 3 7 h20)
    (cut6_3_8_10s r h5)
    (cut6_8_z_us r 8 3 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_10_8_7p r h19)
    (cut7_3_z_10s r 6 h11)
    (cut7_8_z_us r 6 3 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed27822 (r : Model) : Yes (asgn r) (seeds 27822) :=
  moveClause r 27822 (sparseMask 0x4d904ea052105da05ec06f30791079e08b308e308f60901096e0b0b0b41324d327332753283328532c132ef33f1387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6738 r) rfl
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
  fiveTest r.q 3 8 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h16)
    (cut3_6_z_8s r 4 h13)
    (cut3_9_z_6s r 4 h14)
    (cut3_4_z_9s r 4 h11)
    (cut8_3_z_us r 3 4 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut8_4_z_9p r 3 h20)
    (cut6_3_8_us r 4 h12)
    (cut6_8_z_us r 8 3 h15)
    (cut6_9_8_us r 6 h7)
    (cut6_4_8_9s r h5)
    (cut9_3_z_up r 6 4 h19)
    (cut9_8_z_up r 6 3 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_4_z_up r 6 9 h21)
    (cut4_3_9_us r 4 h10)
    (cut4_8_9_us r 3 h8)
    (cut4_6_9_8s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed27823 (r : Model) : Yes (asgn r) (seeds 27823) :=
  moveClause r 27823 (sparseMask 0x41f04d606f30791079e08e308f60901096e098109c20b0b329532ab33f136cd386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7314 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  fiveTest r.q 3 8 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h9)
    (cut3_6_10_8s r h6)
    (cut3_9_10_6s r h7)
    (cut3_10_z_9s r 10 h10)
    (cut8_3_z_10p r 3 h13)
    (cut8_6_z_us r 3 8 h12)
    (cut8_9_z_up r 3 6 h16)
    (cut8_10_z_9p r 3)
    (cut6_3_8_10s r h5)
    (cut6_8_z_us r 8 3 h11)
    (cut6_9_8_us r 6 h8)
    (cut6_10_8_9p r h17)
    (cut9_3_z_10p r 6)
    (cut9_8_z_up r 6 3 h15)
    (cut9_6_z_up r 6 8 h14)
    (cut9_10_z_up r 6 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)

theorem seed27824 (r : Model) : Yes (asgn r) (seeds 27824) :=
  moveClause r 27824 (sparseMask 0x4d9052705d806f3079108b308e3097509d00b0b0b41324f32733275329b329d32c332ff33f538873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h16)
    (cut3_6_z_8s r 4 h13)
    (cut3_10_z_6s r 4 h14)
    (cut3_4_z_10s r 4 h11)
    (cut8_3_z_us r 3 4 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut8_4_z_10p r 3 h19)
    (cut6_3_8_us r 4 h12)
    (cut6_8_z_us r 8 3 h15)
    (cut6_10_8_us r 6 h7)
    (cut6_4_8_10s r h5)
    (cut10_3_z_up r 6 4)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)
    (cut10_4_z_up r 6 10)
    (cut4_3_10_us r 4 h10)
    (cut4_8_10_us r 3 h8)
    (cut4_6_10_8s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed27825 (r : Model) : Yes (asgn r) (seeds 27825) :=
  moveClause r 27825 (sparseMask 0xc5016104d9062106be079108e3097509d00b0b32373275329f32a1334d339733f5359d35af38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7171 r) rfl
  let h8 := neg h (eq7162 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6758 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 6 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h15)
    (cut3_6_5_8s r h7)
    (cut3_10_5_6s r h8)
    (cut3_5_z_10s r 5 h13)
    (cut8_3_z_us r 3 5 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut8_5_z_10p r 3 h19)
    (cut6_3_8_us r 5 h14)
    (cut6_8_z_us r 8 3 h16)
    (cut6_10_8_us r 6 h9)
    (cut6_5_8_10s r h5)
    (cut10_3_z_up r 6 5)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)
    (cut10_5_z_up r 6 10)
    (cut5_3_10_us r 5 h12)
    (cut5_8_10_us r 3 h10)
    (cut5_6_10_8s r h6)
    (cut5_10_z_6s r 10 h11)

theorem seed27826 (r : Model) : Yes (asgn r) (seeds 27826) :=
  moveClause r 27826 (sparseMask 0xcd016104d9077e079107c7083a084808e308ec097509cd09d00b0b326132a732a933f536a3379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 3 8 6 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h11)
    (cut3_6_7_8s r h6)
    (cut3_10_7_6s r h7)
    (cut3_7_z_10s r 7 h10)
    (cut8_3_z_us r 3 7 h15)
    (cut8_6_z_us r 3 8 h14)
    (cut8_10_z_up r 3 6 h20)
    (cut8_7_z_10p r 3 h18)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h13)
    (cut6_10_8_us r 6 h8)
    (cut6_7_8_10p r h17)
    (cut10_3_z_up r 6 7)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)
    (cut10_7_z_up r 6 10)
    (cut7_3_10_us r 7 h9)
    (cut7_8_10_up r 3 h19)
    (cut7_6_10_8p r h16)
    (cut7_10_z_us r 10 6 h12)

theorem seed27827 (r : Model) : Yes (asgn r) (seeds 27827) :=
  moveClause r 27827 (sparseMask 0x41904d806f3079108e3090f095c097509d00b0b329332ad33f536bf385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_9_us r 3 h10)
    (cut3_6_9_8s r h6)
    (cut3_10_9_6s r h7)
    (cut3_9_z_10s r 9 h9)
    (cut8_3_z_9p r 3 h13)
    (cut8_6_z_us r 3 8 h12)
    (cut8_10_z_up r 3 6 h15)
    (cut8_9_z_10p r 3)
    (cut6_3_8_9s r h5)
    (cut6_8_z_us r 8 3 h11)
    (cut6_10_8_us r 6 h8)
    (cut6_9_8_10p r h14)
    (cut10_3_z_up r 6 9)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)

theorem seed27828 (r : Model) : Yes (asgn r) (seeds 27828) :=
  moveClause r 27828 (sparseMask 0x4700c5018301ab049704d9066d06c1084b08d508ef0b0b0b8130e930f131713173317932373279331b331d3369336b35b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6842 r) rfl
  let h9 := neg h (eq6841 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 3 8 7 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h11)
    (cut3_7_5_8s r h5)
    (cut3_0_5_7s r h8)
    (cut3_5_z_us r 5 0 h21)
    (cut8_3_z_us r 3 5 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut8_0_z_us r 3 7 h24)
    (cut8_5_z_us r 3 0 h20)
    (cut7_3_8_us r 5 h10)
    (cut7_8_z_us r 8 3 h17)
    (cut7_0_8_us r 7 h12)
    (cut7_5_8_us r 0 h6)
    (cut0_3_7_5s r h9)
    (cut0_8_7_us r 3 h13)
    (cut0_7_z_8s r 7 h14)
    (cut0_5_7_us r 0 h16)
    (cut5_3_z_us r 0 5 h23)
    (cut5_8_z_us r 0 3 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_0_z_7s r 0 h15)

theorem seed27829 (r : Model) : Yes (asgn r) (seeds 27829) :=
  moveClause r 27829 (sparseMask 0x4700c9018301ab04af04d907450791084b08e308ef0b0b0bc731293131317131733179324b327933ad33af33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 3 8 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h11)
    (cut3_7_6_8s r h5)
    (cut3_0_6_7s r h8)
    (cut3_6_z_us r 6 0 h21)
    (cut8_3_z_us r 3 6 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut8_0_z_us r 3 7 h24)
    (cut8_6_z_us r 3 0 h20)
    (cut7_3_8_us r 6 h10)
    (cut7_8_z_us r 8 3 h17)
    (cut7_0_8_us r 7 h12)
    (cut7_6_8_us r 0 h6)
    (cut0_3_7_6s r h9)
    (cut0_8_7_us r 3 h13)
    (cut0_7_z_8s r 7 h14)
    (cut0_6_7_us r 0 h16)
    (cut6_3_z_us r 0 6 h23)
    (cut6_8_z_us r 0 3 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed27830 (r : Model) : Yes (asgn r) (seeds 27830) :=
  moveClause r 27830 (sparseMask 0xc9018301eb02c304af04d907450791084b08e308ef0a2b0b0b3169316d317531af31b3324b327933eb33ed35fb35fd36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7210 r) rfl
  let h7 := neg h (eq7209 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 3 8 7 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h11)
    (cut3_7_6_8s r h5)
    (cut3_1_6_7s r h6)
    (cut3_6_z_us r 6 1 h21)
    (cut8_3_z_us r 3 6 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut8_1_z_us r 3 7 h24)
    (cut8_6_z_us r 3 1 h20)
    (cut7_3_8_us r 6 h10)
    (cut7_8_z_us r 8 3 h17)
    (cut7_1_8_us r 7 h12)
    (cut7_6_8_us r 1 h8)
    (cut1_3_7_6s r h7)
    (cut1_8_7_us r 3 h14)
    (cut1_7_z_8s r 7 h13)
    (cut1_6_7_us r 1 h16)
    (cut6_3_z_us r 1 6 h23)
    (cut6_8_z_us r 1 3 h18)
    (cut6_7_z_8s r 1 h9)
    (cut6_1_z_7s r 1 h15)

theorem seed27831 (r : Model) : Yes (asgn r) (seeds 27831) :=
  moveClause r 27831 (sparseMask 0xc5018302ff03d1049704d9066d06c1084b08d508ef0a8b0b0b31633167317731b131b5323732793369336b3553355535b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq7126 r) rfl
  let h7 := neg h (eq7125 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 3 8 7 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h11)
    (cut3_7_5_8s r h5)
    (cut3_2_5_7s r h6)
    (cut3_5_z_us r 5 2 h21)
    (cut8_3_z_us r 3 5 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut8_2_z_us r 3 7 h24)
    (cut8_5_z_us r 3 2 h20)
    (cut7_3_8_us r 5 h10)
    (cut7_8_z_us r 8 3 h17)
    (cut7_2_8_us r 7 h12)
    (cut7_5_8_us r 2 h8)
    (cut2_3_7_5s r h7)
    (cut2_8_7_us r 3 h14)
    (cut2_7_z_8s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut5_3_z_us r 2 5 h23)
    (cut5_8_z_us r 2 3 h18)
    (cut5_7_z_8s r 2 h9)
    (cut5_2_z_7s r 2 h15)

theorem seed27832 (r : Model) : Yes (asgn r) (seeds 27832) :=
  moveClause r 27832 (sparseMask 0xc9018304af04d9051505db07450791084b08e308ef0b0b0b59324b327932c932cb32cd32db32dd33eb33ed3697369936ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6801 r) rfl
  let h14 := neg h (eq6800 r) rfl
  let h15 := neg h (eq6760 r) rfl
  let h16 := neg h (eq6737 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 8 7 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h16)
    (cut3_7_6_8s r h5)
    (cut3_4_6_7s r h7)
    (cut3_6_z_us r 6 4 h21)
    (cut8_3_z_us r 3 6 h23)
    (cut8_7_z_us r 3 8 h19)
    (cut8_4_z_us r 3 7 h22)
    (cut8_6_z_us r 3 4 h20)
    (cut7_3_8_us r 6 h15)
    (cut7_8_z_us r 8 3 h17)
    (cut7_4_8_us r 7 h10)
    (cut7_6_8_us r 4 h8)
    (cut4_3_7_6s r h6)
    (cut4_8_7_us r 3 h12)
    (cut4_7_z_8s r 7 h11)
    (cut4_6_7_us r 4 h14)
    (cut6_3_z_us r 4 6 h24)
    (cut6_8_z_us r 4 3 h18)
    (cut6_7_z_8s r 4 h9)
    (cut6_4_z_7s r 4 h13)

theorem seed27833 (r : Model) : Yes (asgn r) (seeds 27833) :=
  moveClause r 27833 (sparseMask 0x41904c404d804ea051505db05ec07bb084b085608ef08f6093d0968096e0b0b0b71329332cd32cf32db32dd37a337a53863) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6773 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTest r.q 3 8 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h12)
    (cut3_7_9_8s r h5)
    (cut3_4_9_7s r h7)
    (cut3_9_z_us r 9 4 h13)
    (cut8_3_z_9p r 3 h18)
    (cut8_7_z_us r 3 8 h15)
    (cut8_4_z_us r 3 7 h16)
    (cut8_9_z_up r 3 4 h24)
    (cut7_3_8_9p r h17)
    (cut7_8_z_us r 8 3 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut4_3_7_9s r h6)
    (cut4_8_7_us r 3 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_9_7_us r 4 h10)
    (cut9_3_z_up r 4 9 h19)
    (cut9_8_z_up r 4 3 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut9_4_z_up r 4 7 h20)

theorem seed27834 (r : Model) : Yes (asgn r) (seeds 27834) :=
  moveClause r 27834 (sparseMask 0x41f04c204d6051505db07bb084b08ef09a909cc09d00b0b0b7532ab32cd32d132db32dd37b337b53873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6785 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h12)
    (cut3_7_10_8s r h5)
    (cut3_4_10_7s r h7)
    (cut3_10_z_us r 10 4 h13)
    (cut8_3_z_10p r 3 h18)
    (cut8_7_z_us r 3 8 h15)
    (cut8_4_z_us r 3 7 h16)
    (cut8_10_z_up r 3 4 h20)
    (cut7_3_8_10p r h17)
    (cut7_8_z_us r 8 3 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_10_8_up r 4 h19)
    (cut4_3_7_10s r h6)
    (cut4_8_7_us r 3 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)

theorem seed27835 (r : Model) : Yes (asgn r) (seeds 27835) :=
  moveClause r 27835 (sparseMask 0xc9018304af04d9060f06c106e70791084b08e308ef0b0b3233324b32793351335333573369336b33eb33ed369b369d36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6760 r) rfl
  let h16 := neg h (eq6737 r) rfl
  let h17 := neg h (eq6725 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 8 7 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h16)
    (cut3_7_6_8s r h5)
    (cut3_5_6_7s r h7)
    (cut3_6_z_5s r 6 h17)
    (cut8_3_z_us r 3 6 h23)
    (cut8_7_z_us r 3 8 h20)
    (cut8_5_z_us r 3 7 h22)
    (cut8_6_z_us r 3 5 h21)
    (cut7_3_8_us r 6 h15)
    (cut7_8_z_us r 8 3 h18)
    (cut7_5_8_us r 7 h10)
    (cut7_6_8_us r 5 h8)
    (cut5_3_7_6s r h6)
    (cut5_8_7_us r 3 h12)
    (cut5_7_z_8s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_3_z_us r 5 6 h24)
    (cut6_8_z_us r 5 3 h19)
    (cut6_7_z_8s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed27836 (r : Model) : Yes (asgn r) (seeds 27836) :=
  moveClause r 27836 (sparseMask 0x41f04c204d6060f06c107bb084b08ef097109cc09d00b0b323b32ab3357335f3369336b37b737b93873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6785 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h12)
    (cut3_7_10_8s r h5)
    (cut3_5_10_7s r h7)
    (cut3_10_z_5s r 10 h13)
    (cut8_3_z_10p r 3 h18)
    (cut8_7_z_us r 3 8 h15)
    (cut8_5_z_us r 3 7 h16)
    (cut8_10_z_up r 3 5 h20)
    (cut7_3_8_10p r h17)
    (cut7_8_z_us r 8 3 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut5_3_7_10s r h6)
    (cut5_8_7_us r 3 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed27837 (r : Model) : Yes (asgn r) (seeds 27837) :=
  moveClause r 27837 (sparseMask 0x4d904ea052105c605da05ec07bb084b085608b308ef08f609050968096e0b0b0b413263327732793283328532cf32ef387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1115 r) rfl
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
  fiveTest r.q 3 8 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h14)
    (cut3_7_z_8s r 4 h11)
    (cut3_9_z_7s r 4 h12)
    (cut3_4_z_9s r 4 h9)
    (cut8_3_z_us r 3 4 h16)
    (cut8_7_z_us r 3 8 h15)
    (cut8_9_z_up r 3 7 h24)
    (cut8_4_z_9p r 3 h19)
    (cut7_3_8_us r 4 h10)
    (cut7_8_z_us r 8 3 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_4_8_9p r h18)
    (cut9_3_z_up r 7 4 h17)
    (cut9_8_z_up r 7 3 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_4_z_up r 7 9 h20)
    (cut4_3_9_us r 4 h8)
    (cut4_8_9_us r 3 h6)
    (cut4_7_9_8s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed27838 (r : Model) : Yes (asgn r) (seeds 27838) :=
  moveClause r 27838 (sparseMask 0xc9018304d904ea06f907800790079e083c084b085608ef08f609050968096e0b0b324b3279328b328d33e333ff36a136ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 8 7 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h12)
    (cut3_7_6_8s r h5)
    (cut3_9_6_7s r h6)
    (cut3_6_z_9s r 6 h10)
    (cut8_3_z_us r 3 6 h15)
    (cut8_7_z_us r 3 8 h14)
    (cut8_9_z_up r 3 7 h24)
    (cut8_6_z_9p r 3 h18)
    (cut7_3_8_us r 6 h11)
    (cut7_8_z_us r 8 3 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_6_8_9p r h17)
    (cut9_3_z_up r 7 6 h16)
    (cut9_8_z_up r 7 3 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_6_z_up r 7 9 h19)
    (cut6_3_9_us r 6 h9)
    (cut6_8_9_us r 3 h7)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h8)

theorem seed27839 (r : Model) : Yes (asgn r) (seeds 27839) :=
  moveClause r 27839 (sparseMask 0x41f04c204d607bb084b085608ef08f609050968096e09810b0b329532ab37c13873) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7436 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq610 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h7)
    (cut3_7_10_8s r h5)
    (cut3_9_10_7s r h6)
    (cut3_10_z_9s r 10 h8)
    (cut8_3_z_10p r 3 h12)
    (cut8_7_z_us r 3 8 h10)
    (cut8_9_z_up r 3 7 h16)
    (cut8_10_z_9p r 3)
    (cut7_3_8_10p r h11)
    (cut7_8_z_us r 8 3 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_3_z_10p r 7)
    (cut9_8_z_up r 7 3 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

end ElevenFiveSAT
