import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25920 (r : Model) : Yes (asgn r) (seeds 25920) :=
  moveClause r 25920 (sparseMask 0x1eb02c006be07bb0848087908ec097109bf09cc09d00a1d3161316531af31b33369336b339735053753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7086 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h13)
    (cut1_10_7_5s r h6)
    (cut1_8_7_10s r h5)
    (cut1_7_z_8s r 7 h11)
    (cut5_1_z_7s r 1 h12)
    (cut5_10_z_us r 1 5 h14)
    (cut5_8_z_10s r 1 h7)
    (cut5_7_z_8s r 1 h9)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_1_10_up r 7 h15)
    (cut8_5_10_up r 1 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_1_8_us r 7 h10)
    (cut7_5_8_us r 1 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed25921 (r : Model) : Yes (asgn r) (seeds 25921) :=
  moveClause r 25921 (sparseMask 0x2810419063d090f097109bf0a1d0ac3310b31c731cb32273287328932ad339b35c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h15)
    (cut1_10_z_5s r 3 h13)
    (cut1_9_z_10s r 3 h10)
    (cut1_3_z_9s r 3 h12)
    (cut5_1_z_us r 1 3 h16)
    (cut5_10_z_us r 1 5 h14)
    (cut5_9_z_10s r 1 h6)
    (cut5_3_z_9s r 1 h8)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)
    (cut10_9_z_up r 5 10)
    (cut10_3_z_up r 5 9)
    (cut9_1_10_up r 3)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)
    (cut9_3_10_up r 9)
    (cut3_1_9_us r 3 h11)
    (cut3_5_9_us r 1 h9)
    (cut3_10_9_5s r h5)
    (cut3_9_z_10s r 9 h7)

theorem seed25922 (r : Model) : Yes (asgn r) (seeds 25922) :=
  moveClause r 25922 (sparseMask 0x41008f016d018f02af03a703bd0703072f078107cb07df083d09d10a2b0c0b307d30833087308d312f3169316d35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h8)
    (cut1_2_7_6s r h6)
    (cut1_0_7_us r 2 h10)
    (cut1_7_z_us r 7 0 h15)
    (cut6_1_z_7s r 1 h7)
    (cut6_2_z_us r 1 6 h21)
    (cut6_0_z_us r 1 2 h24)
    (cut6_7_z_us r 1 0 h14)
    (cut2_1_6_7s r h5)
    (cut2_6_z_us r 6 1 h18)
    (cut2_0_6_us r 2 h12)
    (cut2_7_6_us r 0 h9)
    (cut0_1_z_7s r 2 h11)
    (cut0_6_z_us r 2 1 h19)
    (cut0_2_z_6s r 2 h13)
    (cut0_7_z_us r 2 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_6_z_us r 0 1 h17)
    (cut7_2_z_us r 0 6 h20)
    (cut7_0_z_us r 0 2 h23)

theorem seed25923 (r : Model) : Yes (asgn r) (seeds 25923) :=
  moveClause r 25923 (sparseMask 0x4b008f016d01ab02c303a703d10703072f0791087d088f08e309d10a2b0c4d307d308330933099313931a731ab360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h8)
    (cut1_2_8_6s r h6)
    (cut1_0_8_us r 2 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut6_1_z_8s r 1 h7)
    (cut6_2_z_us r 1 6 h21)
    (cut6_0_z_us r 1 2 h24)
    (cut6_8_z_us r 1 0 h14)
    (cut2_1_6_8s r h5)
    (cut2_6_z_us r 6 1 h18)
    (cut2_0_6_us r 2 h12)
    (cut2_8_6_us r 0 h9)
    (cut0_1_z_8s r 2 h11)
    (cut0_6_z_us r 2 1 h19)
    (cut0_2_z_6s r 2 h13)
    (cut0_8_z_us r 2 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_6_z_us r 0 1 h17)
    (cut8_2_z_us r 0 6 h20)
    (cut8_0_z_us r 0 2 h23)

theorem seed25924 (r : Model) : Yes (asgn r) (seeds 25924) :=
  moveClause r 25924 (sparseMask 0x55008f02d403a703e204af04ea072f0745079e0921093d09610a2b0a6d0b1131133117314331c731cb31df31e336233625) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7230 r) rfl
  let h6 := neg h (eq7229 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h8)
    (cut1_2_9_6s r h6)
    (cut1_3_9_us r 2 h10)
    (cut1_9_z_us r 9 3 h16)
    (cut6_1_z_9s r 1 h7)
    (cut6_2_z_us r 1 6 h20)
    (cut6_3_z_us r 1 2 h19)
    (cut6_9_z_us r 1 3 h14)
    (cut2_1_6_9s r h5)
    (cut2_6_z_us r 6 1 h18)
    (cut2_3_6_us r 2 h13)
    (cut2_9_6_us r 3 h11)
    (cut3_1_z_9s r 2 h9)
    (cut3_6_z_us r 2 1 h17)
    (cut3_2_z_6s r 2 h12)
    (cut3_9_z_us r 2 3 h15)
    (cut9_1_z_up r 3 9 h21)
    (cut9_6_z_up r 3 1 h24)
    (cut9_2_z_up r 3 6 h22)
    (cut9_3_z_up r 3 2 h23)

theorem seed25925 (r : Model) : Yes (asgn r) (seeds 25925) :=
  moveClause r 25925 (sparseMask 0x41008f02af03a703bd05b105c7072f075b078107df081b083d0a2b0a7d0b63311b311f312f3159315d3169316d35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 6 2 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h8)
    (cut1_2_7_6s r h6)
    (cut1_4_7_us r 2 h10)
    (cut1_7_z_us r 7 4 h16)
    (cut6_1_z_7s r 1 h7)
    (cut6_2_z_us r 1 6 h23)
    (cut6_4_z_us r 1 2 h21)
    (cut6_7_z_us r 1 4 h14)
    (cut2_1_6_7s r h5)
    (cut2_6_z_us r 6 1 h19)
    (cut2_4_6_us r 2 h13)
    (cut2_7_6_us r 4 h11)
    (cut4_1_z_7s r 2 h9)
    (cut4_6_z_us r 2 1 h18)
    (cut4_2_z_6s r 2 h12)
    (cut4_7_z_us r 2 4 h15)
    (cut7_1_z_us r 4 7 h24)
    (cut7_6_z_us r 4 1 h17)
    (cut7_2_z_us r 4 6 h22)
    (cut7_4_z_us r 4 2 h20)

theorem seed25926 (r : Model) : Yes (asgn r) (seeds 25926) :=
  moveClause r 25926 (sparseMask 0x41008f02af03a703bd069b06af072f076f078107b1082d083d0a2b0a8b30ed31233127316131653169316d354b35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq7121 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 6 2 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h9)
    (cut1_2_7_6s r h6)
    (cut1_5_7_us r 2 h11)
    (cut1_7_z_5s r 7 h14)
    (cut6_1_z_7s r 1 h8)
    (cut6_2_z_us r 1 6 h23)
    (cut6_5_z_us r 1 2 h21)
    (cut6_7_z_us r 1 5 h15)
    (cut2_1_6_7s r h5)
    (cut2_6_z_us r 6 1 h19)
    (cut2_5_6_us r 2 h13)
    (cut2_7_6_5s r h7)
    (cut5_1_z_7s r 2 h10)
    (cut5_6_z_us r 2 1 h18)
    (cut5_2_z_6s r 2 h12)
    (cut5_7_z_us r 2 5 h16)
    (cut7_1_z_us r 5 7 h24)
    (cut7_6_z_us r 5 1 h17)
    (cut7_2_z_us r 5 6 h22)
    (cut7_5_z_us r 5 2 h20)

theorem seed25927 (r : Model) : Yes (asgn r) (seeds 25927) :=
  moveClause r 25927 (sparseMask 0x4b008f02c303a703d1069b06c1072f076f0791086508d508e30a2b0a8b30f731233127319f31a331a731ab354d360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq7122 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 6 2 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h9)
    (cut1_2_8_6s r h6)
    (cut1_5_8_us r 2 h11)
    (cut1_8_z_5s r 8 h14)
    (cut6_1_z_8s r 1 h8)
    (cut6_2_z_us r 1 6 h23)
    (cut6_5_z_us r 1 2 h21)
    (cut6_8_z_us r 1 5 h15)
    (cut2_1_6_8s r h5)
    (cut2_6_z_us r 6 1 h19)
    (cut2_5_6_us r 2 h13)
    (cut2_8_6_5s r h7)
    (cut5_1_z_8s r 2 h10)
    (cut5_6_z_us r 2 1 h18)
    (cut5_2_z_6s r 2 h12)
    (cut5_8_z_us r 2 5 h16)
    (cut8_1_z_us r 5 8 h24)
    (cut8_6_z_us r 5 1 h17)
    (cut8_2_z_us r 5 6 h22)
    (cut8_5_z_us r 5 2 h20)

theorem seed25928 (r : Model) : Yes (asgn r) (seeds 25928) :=
  moveClause r 25928 (sparseMask 0x29902af02f903a703bd051505c70719072f078107df081b083d0a2b0aa10b25312f3159315d323d323f32c932cb36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6618 r) rfl
  let h12 := neg h (eq6616 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 2 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h19)
    (cut1_2_z_6s r 4 h10)
    (cut1_7_z_us r 4 2 h16)
    (cut1_4_z_7s r 4 h12)
    (cut6_1_z_us r 1 4 h24)
    (cut6_2_z_us r 1 6 h22)
    (cut6_7_z_us r 1 2 h14)
    (cut6_4_z_7s r 1 h7)
    (cut2_1_6_us r 4 h9)
    (cut2_6_z_us r 6 1 h18)
    (cut2_7_6_us r 2 h13)
    (cut2_4_6_7s r h6)
    (cut7_1_z_us r 2 4 h23)
    (cut7_6_z_us r 2 1 h17)
    (cut7_2_z_us r 2 6 h21)
    (cut7_4_z_us r 2 7 h20)
    (cut4_1_7_us r 4 h11)
    (cut4_6_7_us r 1 h8)
    (cut4_2_7_6s r h5)
    (cut4_7_z_us r 7 2 h15)

theorem seed25929 (r : Model) : Yes (asgn r) (seeds 25929) :=
  moveClause r 25929 (sparseMask 0x1df029902af02f903a703bd060f06af072f0781082d083d0a2b0aa130e330ed312f316131653351335334df34e136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq7068 r) rfl
  let h8 := neg h (eq7067 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_2_5_6s r h8)
    (cut1_7_5_us r 2 h14)
    (cut1_5_z_7s r 5 h12)
    (cut6_1_z_us r 1 5 h24)
    (cut6_2_z_us r 1 6 h22)
    (cut6_7_z_us r 1 2 h16)
    (cut6_5_z_7s r 1 h9)
    (cut2_1_6_5s r h7)
    (cut2_6_z_us r 6 1 h19)
    (cut2_7_6_us r 2 h13)
    (cut2_5_6_7s r h6)
    (cut7_1_z_us r 2 5 h23)
    (cut7_6_z_us r 2 1 h18)
    (cut7_2_z_us r 2 6 h21)
    (cut7_5_z_us r 2 7 h20)
    (cut5_1_7_us r 5 h11)
    (cut5_6_7_us r 1 h10)
    (cut5_2_7_6s r h5)
    (cut5_7_z_us r 7 2 h17)

theorem seed25930 (r : Model) : Yes (asgn r) (seeds 25930) :=
  moveClause r 25930 (sparseMask 0x1fd02f903a703bd072f0781083d097909cd0a2b0aa1312f318932133217321b321f33e73639363b365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq7241 r) rfl
  let h7 := neg h (eq7240 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 6 2 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_2_10_6s r h7)
    (cut1_7_10_us r 2 h10)
    (cut1_10_z_7s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_2_z_us r 1 6 h20)
    (cut6_7_z_us r 1 2 h16)
    (cut6_10_z_7s r 1 h8)
    (cut2_1_6_10s r h6)
    (cut2_6_z_us r 6 1 h18)
    (cut2_7_6_us r 2 h14)
    (cut2_10_6_7s r h5)
    (cut7_1_z_10s r 2 h9)
    (cut7_6_z_us r 2 1 h17)
    (cut7_2_z_us r 2 6 h19)
    (cut7_10_z_us r 2 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)

theorem seed25931 (r : Model) : Yes (asgn r) (seeds 25931) :=
  moveClause r 25931 (sparseMask 0x4b008f02c202d403a703d003e2072f0790079e087308f60961096e0a2b0aaf314331a731ab31bb31ef33ff360d360f3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq7219 r) rfl
  let h7 := neg h (eq7218 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 6 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h12)
    (cut1_2_8_6s r h7)
    (cut1_9_8_us r 2 h10)
    (cut1_8_z_9s r 8 h9)
    (cut6_1_z_8s r 1 h11)
    (cut6_2_z_us r 1 6 h16)
    (cut6_9_z_us r 1 2 h14)
    (cut6_8_z_9s r 1 h8)
    (cut2_1_6_8s r h6)
    (cut2_6_z_us r 6 1 h15)
    (cut2_9_6_us r 2 h13)
    (cut2_8_6_9s r h5)
    (cut9_1_z_up r 2 8 h18)
    (cut9_6_z_up r 2 1 h22)
    (cut9_2_z_up r 2 6 h20)
    (cut9_8_z_up r 2 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_6_9_up r 1 h21)
    (cut8_2_9_up r 6 h19)
    (cut8_9_z_up r 9 2 h24)

theorem seed25932 (r : Model) : Yes (asgn r) (seeds 25932) :=
  moveClause r 25932 (sparseMask 0x29902f903a705270719072f099109b509c70a2b0ab30b25314d32033207323d323f32f732f93689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 2 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_2_z_6s r 4 h10)
    (cut1_10_z_us r 4 2 h16)
    (cut1_4_z_10s r 4 h12)
    (cut6_1_z_us r 1 4 h20)
    (cut6_2_z_us r 1 6 h19)
    (cut6_10_z_us r 1 2 h14)
    (cut6_4_z_10s r 1 h7)
    (cut2_1_6_us r 4 h9)
    (cut2_6_z_us r 6 1 h17)
    (cut2_10_6_us r 2 h13)
    (cut2_4_6_10s r h6)
    (cut10_1_z_up r 2 4)
    (cut10_6_z_up r 2 1)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut4_1_10_us r 4 h11)
    (cut4_6_10_us r 1 h8)
    (cut4_2_10_6s r h5)
    (cut4_10_z_us r 10 2 h15)

theorem seed25933 (r : Model) : Yes (asgn r) (seeds 25933) :=
  moveClause r 25933 (sparseMask 0x1eb02f903a7072f07c709c709cd0a2b0ab3314d3169316d3189321b321f32213407340935f735f93691) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq7208 r) rfl
  let h7 := neg h (eq7207 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 6 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h15)
    (cut1_2_7_6s r h7)
    (cut1_10_7_us r 2 h13)
    (cut1_7_z_10s r 7 h12)
    (cut6_1_z_7s r 1 h14)
    (cut6_2_z_us r 1 6 h20)
    (cut6_10_z_us r 1 2 h18)
    (cut6_7_z_10s r 1 h9)
    (cut2_1_6_7s r h6)
    (cut2_6_z_us r 6 1 h19)
    (cut2_10_6_us r 2 h16)
    (cut2_7_6_10s r h5)
    (cut10_1_z_up r 2 7)
    (cut10_6_z_up r 2 1)
    (cut10_2_z_up r 2 6)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_us r 7 h11)
    (cut7_6_10_us r 1 h8)
    (cut7_2_10_us r 6 h10)
    (cut7_10_z_us r 10 2 h17)

theorem seed25934 (r : Model) : Yes (asgn r) (seeds 25934) :=
  moveClause r 25934 (sparseMask 0x4100c9016d018f02af04af04c507030745078107cb07df083d09e90a2b0c0b307f30853087308d3169316d324935fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 1 6 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h9)
    (cut1_3_7_6s r h6)
    (cut1_0_7_us r 3 h10)
    (cut1_7_z_us r 7 0 h15)
    (cut6_1_z_7s r 1 h8)
    (cut6_3_z_us r 1 6 h21)
    (cut6_0_z_us r 1 3 h24)
    (cut6_7_z_us r 1 0 h14)
    (cut3_1_6_7s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_7_6_us r 0 h7)
    (cut0_1_z_7s r 3 h11)
    (cut0_6_z_us r 3 1 h19)
    (cut0_3_z_6s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_6_z_us r 0 1 h17)
    (cut7_3_z_us r 0 6 h20)
    (cut7_0_z_us r 0 3 h23)

theorem seed25935 (r : Model) : Yes (asgn r) (seeds 25935) :=
  moveClause r 25935 (sparseMask 0x4b00c9016d01ab02c304af04d9070307450791087d088f08e309e90a2b0c4d307f30853093309931a731ab324b36113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 1 6 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h9)
    (cut1_3_8_6s r h6)
    (cut1_0_8_us r 3 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut6_1_z_8s r 1 h8)
    (cut6_3_z_us r 1 6 h21)
    (cut6_0_z_us r 1 3 h24)
    (cut6_8_z_us r 1 0 h14)
    (cut3_1_6_8s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_8_6_us r 0 h7)
    (cut0_1_z_8s r 3 h11)
    (cut0_6_z_us r 3 1 h19)
    (cut0_3_z_6s r 3 h13)
    (cut0_8_z_us r 3 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_6_z_us r 0 1 h17)
    (cut8_3_z_us r 0 6 h20)
    (cut8_0_z_us r 0 3 h23)

theorem seed25936 (r : Model) : Yes (asgn r) (seeds 25936) :=
  moveClause r 25936 (sparseMask 0x5500c9016d01c002d404af04ea07030745079e09130921096109e90a2b0c8d307f3085309f30a531df31e3324d36273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h9)
    (cut1_3_9_6s r h6)
    (cut1_0_9_us r 3 h10)
    (cut1_9_z_us r 9 0 h15)
    (cut6_1_z_9s r 1 h8)
    (cut6_3_z_us r 1 6 h19)
    (cut6_0_z_us r 1 3 h20)
    (cut6_9_z_us r 1 0 h14)
    (cut3_1_6_9s r h5)
    (cut3_6_z_us r 6 1 h17)
    (cut3_0_6_us r 3 h12)
    (cut3_9_6_us r 0 h7)
    (cut0_1_z_9s r 3 h11)
    (cut0_6_z_us r 3 1 h18)
    (cut0_3_z_6s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_1_z_up r 0 9 h22)
    (cut9_6_z_up r 0 1 h24)
    (cut9_3_z_up r 0 6 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed25937 (r : Model) : Yes (asgn r) (seeds 25937) :=
  moveClause r 25937 (sparseMask 0x5f00c9016d04af070307450985099109c709e90a2b0ccb307f308530ab30b132133217324f363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 3 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h9)
    (cut1_3_10_6s r h6)
    (cut1_0_10_us r 3 h10)
    (cut1_10_z_us r 10 0 h15)
    (cut6_1_z_10s r 1 h8)
    (cut6_3_z_us r 1 6 h19)
    (cut6_0_z_us r 1 3 h20)
    (cut6_10_z_us r 1 0 h14)
    (cut3_1_6_10s r h5)
    (cut3_6_z_us r 6 1 h17)
    (cut3_0_6_us r 3 h12)
    (cut3_10_6_us r 0 h7)
    (cut0_1_z_10s r 3 h11)
    (cut0_6_z_us r 3 1 h18)
    (cut0_3_z_6s r 3 h13)
    (cut0_10_z_us r 3 0 h16)
    (cut10_1_z_up r 0 10)
    (cut10_6_z_up r 0 1)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)

theorem seed25938 (r : Model) : Yes (asgn r) (seeds 25938) :=
  moveClause r 25938 (sparseMask 0x4b00c902c303a703d104af04d9072f07450791088f08a108e30a2b0aa90ad13113311731a731ab324b3267326936113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1366 r) rfl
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
  fiveTestAlt r.q 1 6 3 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h11)
    (cut1_3_8_6s r h6)
    (cut1_2_8_us r 3 h8)
    (cut1_8_z_us r 8 2 h16)
    (cut6_1_z_8s r 1 h10)
    (cut6_3_z_us r 1 6 h21)
    (cut6_2_z_us r 1 3 h23)
    (cut6_8_z_us r 1 2 h14)
    (cut3_1_6_8s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_2_6_us r 3 h12)
    (cut3_8_6_us r 2 h9)
    (cut2_1_z_8s r 3 h7)
    (cut2_6_z_us r 3 1 h19)
    (cut2_3_z_6s r 3 h13)
    (cut2_8_z_us r 3 2 h15)
    (cut8_1_z_us r 2 8 h24)
    (cut8_6_z_us r 2 1 h17)
    (cut8_3_z_us r 2 6 h20)
    (cut8_2_z_us r 2 3 h22)

theorem seed25939 (r : Model) : Yes (asgn r) (seeds 25939) :=
  moveClause r 25939 (sparseMask 0x5500c902d403a703e204af04ea072f0745079e0921092f09610a2b0aaf0ad13113311731df31e3324d327f328136273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_3_9_6s r h6)
    (cut1_2_9_us r 3 h8)
    (cut1_9_z_us r 9 2 h16)
    (cut6_1_z_9s r 1 h10)
    (cut6_3_z_us r 1 6 h19)
    (cut6_2_z_us r 1 3 h20)
    (cut6_9_z_us r 1 2 h14)
    (cut3_1_6_9s r h5)
    (cut3_6_z_us r 6 1 h17)
    (cut3_2_6_us r 3 h12)
    (cut3_9_6_us r 2 h9)
    (cut2_1_z_9s r 3 h7)
    (cut2_6_z_us r 3 1 h18)
    (cut2_3_z_6s r 3 h13)
    (cut2_9_z_us r 3 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_6_z_up r 2 1 h24)
    (cut9_3_z_up r 2 6 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed25940 (r : Model) : Yes (asgn r) (seeds 25940) :=
  moveClause r 25940 (sparseMask 0x5f00c903a704af072f07450991099d09c70a2b0ab30ad13113311732133217324f32973299363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 1 6 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_3_10_6s r h6)
    (cut1_2_10_us r 3 h8)
    (cut1_10_z_us r 10 2 h16)
    (cut6_1_z_10s r 1 h10)
    (cut6_3_z_us r 1 6 h19)
    (cut6_2_z_us r 1 3 h20)
    (cut6_10_z_us r 1 2 h14)
    (cut3_1_6_10s r h5)
    (cut3_6_z_us r 6 1 h17)
    (cut3_2_6_us r 3 h12)
    (cut3_10_6_us r 2 h9)
    (cut2_1_z_10s r 3 h7)
    (cut2_6_z_us r 3 1 h18)
    (cut2_3_z_6s r 3 h13)
    (cut2_10_z_us r 3 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed25941 (r : Model) : Yes (asgn r) (seeds 25941) :=
  moveClause r 25941 (sparseMask 0x4100c902af04af04c505b105c70745075b078107df081b083d0a2b0adf0b633159315d3169316d32413243324935fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 6 3 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h11)
    (cut1_3_7_6s r h6)
    (cut1_4_7_us r 3 h13)
    (cut1_7_z_us r 7 4 h16)
    (cut6_1_z_7s r 1 h10)
    (cut6_3_z_us r 1 6 h23)
    (cut6_4_z_us r 1 3 h21)
    (cut6_7_z_us r 1 4 h14)
    (cut3_1_6_7s r h5)
    (cut3_6_z_us r 6 1 h19)
    (cut3_4_6_us r 3 h9)
    (cut3_7_6_us r 4 h7)
    (cut4_1_z_7s r 3 h12)
    (cut4_6_z_us r 3 1 h18)
    (cut4_3_z_6s r 3 h8)
    (cut4_7_z_us r 3 4 h15)
    (cut7_1_z_us r 4 7 h24)
    (cut7_6_z_us r 4 1 h17)
    (cut7_3_z_us r 4 6 h22)
    (cut7_4_z_us r 4 3 h20)

theorem seed25942 (r : Model) : Yes (asgn r) (seeds 25942) :=
  moveClause r 25942 (sparseMask 0x5500c902d404af04ea05b105ec0745075b079e0921094b09610a2b0adf0b7131cf31d331df31e332413243324d36273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_3_9_6s r h6)
    (cut1_4_9_us r 3 h13)
    (cut1_9_z_us r 9 4 h16)
    (cut6_1_z_9s r 1 h10)
    (cut6_3_z_us r 1 6 h20)
    (cut6_4_z_us r 1 3 h19)
    (cut6_9_z_us r 1 4 h14)
    (cut3_1_6_9s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_4_6_us r 3 h9)
    (cut3_9_6_us r 4 h7)
    (cut4_1_z_9s r 3 h12)
    (cut4_6_z_us r 3 1 h17)
    (cut4_3_z_6s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_1_z_up r 4 9 h21)
    (cut9_6_z_up r 4 1 h24)
    (cut9_3_z_up r 4 6 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed25943 (r : Model) : Yes (asgn r) (seeds 25943) :=
  moveClause r 25943 (sparseMask 0x2810299040704af0509059905b1063d0685069b07190745076f0a2b0aed0b2530d730db311131153245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq646 r) rfl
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
  fiveTest r.q 1 6 3 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h16)
    (cut1_3_z_6s r 4 h11)
    (cut1_5_z_us r 4 3 h19)
    (cut1_4_z_5s r 4 h13)
    (cut6_1_z_us r 1 4 h23)
    (cut6_3_z_us r 1 6 h22)
    (cut6_5_z_us r 1 3 h17)
    (cut6_4_z_us r 1 5 h20)
    (cut3_1_6_us r 4 h10)
    (cut3_6_z_us r 6 1 h15)
    (cut3_5_6_us r 3 h9)
    (cut3_4_6_5s r h6)
    (cut5_1_z_us r 3 4 h24)
    (cut5_6_z_us r 3 1 h14)
    (cut5_3_z_6s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut4_1_5_us r 4 h12)
    (cut4_6_5_us r 1 h7)
    (cut4_3_5_6s r h5)
    (cut4_5_z_us r 5 3 h18)

theorem seed25944 (r : Model) : Yes (asgn r) (seeds 25944) :=
  moveClause r 25944 (sparseMask 0x4b00c902c304af04d9069b06c10745076f0791086508d508e30a2b0aed30f7319f31a331a731ab32453247359936113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq7160 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 6 3 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h11)
    (cut1_3_8_6s r h6)
    (cut1_5_8_us r 3 h13)
    (cut1_8_z_5s r 8 h14)
    (cut6_1_z_8s r 1 h10)
    (cut6_3_z_us r 1 6 h23)
    (cut6_5_z_us r 1 3 h21)
    (cut6_8_z_us r 1 5 h15)
    (cut3_1_6_8s r h5)
    (cut3_6_z_us r 6 1 h19)
    (cut3_5_6_us r 3 h9)
    (cut3_8_6_5s r h7)
    (cut5_1_z_8s r 3 h12)
    (cut5_6_z_us r 3 1 h18)
    (cut5_3_z_6s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_1_z_us r 5 8 h24)
    (cut8_6_z_us r 5 1 h17)
    (cut8_3_z_us r 5 6 h22)
    (cut8_5_z_us r 5 3 h20)

theorem seed25945 (r : Model) : Yes (asgn r) (seeds 25945) :=
  moveClause r 25945 (sparseMask 0x5500c902d404af04ea069b06d00745076f079e08fd095709610a2b0aed310131d731db31df31e332453247359b36273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq7161 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 3 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_3_9_6s r h6)
    (cut1_5_9_us r 3 h13)
    (cut1_9_z_5s r 9 h14)
    (cut6_1_z_9s r 1 h10)
    (cut6_3_z_us r 1 6 h20)
    (cut6_5_z_us r 1 3 h19)
    (cut6_9_z_us r 1 5 h15)
    (cut3_1_6_9s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_5_6_us r 3 h9)
    (cut3_9_6_5s r h7)
    (cut5_1_z_9s r 3 h12)
    (cut5_6_z_us r 3 1 h17)
    (cut5_3_z_6s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_1_z_up r 5 9 h21)
    (cut9_6_z_up r 5 1 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut9_5_z_up r 5 3 h23)

theorem seed25946 (r : Model) : Yes (asgn r) (seeds 25946) :=
  moveClause r 25946 (sparseMask 0x5f00c904af069b0745076f097109bf09c70a2b0aed310b320b320f3213321732453247359d363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq7162 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 1 6 3 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_3_10_6s r h6)
    (cut1_5_10_us r 3 h13)
    (cut1_10_z_5s r 10 h14)
    (cut6_1_z_10s r 1 h10)
    (cut6_3_z_us r 1 6 h20)
    (cut6_5_z_us r 1 3 h19)
    (cut6_10_z_us r 1 5 h15)
    (cut3_1_6_10s r h5)
    (cut3_6_z_us r 6 1 h18)
    (cut3_5_6_us r 3 h9)
    (cut3_10_6_5s r h7)
    (cut5_1_z_10s r 3 h12)
    (cut5_6_z_us r 3 1 h17)
    (cut5_3_z_6s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed25947 (r : Model) : Yes (asgn r) (seeds 25947) :=
  moveClause r 25947 (sparseMask 0x29902af040704af04c5051505c707190745078107df081b083d0a2b0b030b25311131153159315d324932c932cb36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq652 r) rfl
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
  fiveTest r.q 1 6 3 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h19)
    (cut1_3_z_6s r 4 h13)
    (cut1_7_z_us r 4 3 h16)
    (cut1_4_z_7s r 4 h11)
    (cut6_1_z_us r 1 4 h24)
    (cut6_3_z_us r 1 6 h22)
    (cut6_7_z_us r 1 3 h14)
    (cut6_4_z_7s r 1 h7)
    (cut3_1_6_us r 4 h12)
    (cut3_6_z_us r 6 1 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_4_6_7s r h6)
    (cut7_1_z_us r 3 4 h23)
    (cut7_6_z_us r 3 1 h17)
    (cut7_3_z_us r 3 6 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut4_1_7_us r 4 h10)
    (cut4_6_7_us r 1 h8)
    (cut4_3_7_6s r h5)
    (cut4_7_z_us r 7 3 h15)

theorem seed25948 (r : Model) : Yes (asgn r) (seeds 25948) :=
  moveClause r 25948 (sparseMask 0x4b00c902c304af04c504d9074507810791083d084b086d08ef0a2b0b03317531a731ab31af31b3324933df36113613369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7291 r) rfl
  let h6 := neg h (eq7221 r) rfl
  let h7 := neg h (eq7220 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq932 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 6 3 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_3_8_6s r h7)
    (cut1_7_8_us r 3 h11)
    (cut1_8_z_7s r 8 h14)
    (cut6_1_z_8s r 1 h12)
    (cut6_3_z_us r 1 6 h23)
    (cut6_7_z_us r 1 3 h17)
    (cut6_8_z_7s r 1 h8)
    (cut3_1_6_8s r h6)
    (cut3_6_z_us r 6 1 h20)
    (cut3_7_6_us r 3 h9)
    (cut3_8_6_7s r h5)
    (cut7_1_z_8s r 3 h10)
    (cut7_6_z_us r 3 1 h19)
    (cut7_3_z_us r 3 6 h22)
    (cut7_8_z_us r 3 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_6_z_us r 7 1 h18)
    (cut8_3_z_us r 7 6 h21)
    (cut8_7_z_us r 7 3 h16)

theorem seed25949 (r : Model) : Yes (asgn r) (seeds 25949) :=
  moveClause r 25949 (sparseMask 0x1f702d4040704af04c504ea07450781079e083d0856090509690a2b0b03317f31df31e331e731eb324933e33627362936a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7292 r) rfl
  let h6 := neg h (eq7232 r) rfl
  let h7 := neg h (eq7231 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_3_9_6s r h7)
    (cut1_7_9_us r 3 h11)
    (cut1_9_z_7s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_3_z_us r 1 6 h20)
    (cut6_7_z_us r 1 3 h16)
    (cut6_9_z_7s r 1 h8)
    (cut3_1_6_9s r h6)
    (cut3_6_z_us r 6 1 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_9_6_7s r h5)
    (cut7_1_z_9s r 3 h10)
    (cut7_6_z_us r 3 1 h17)
    (cut7_3_z_us r 3 6 h19)
    (cut7_9_z_us r 3 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_6_z_up r 7 1 h23)
    (cut9_3_z_up r 7 6 h22)
    (cut9_7_z_up r 7 3 h24)

theorem seed25950 (r : Model) : Yes (asgn r) (seeds 25950) :=
  moveClause r 25950 (sparseMask 0x5500c902d404af04c504ea07450781079e083d0856090509690a2b0b03317f31df31e331e731eb324933e33627362936a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7292 r) rfl
  let h6 := neg h (eq7232 r) rfl
  let h7 := neg h (eq7231 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 6 3 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_3_9_6s r h7)
    (cut1_7_9_us r 3 h11)
    (cut1_9_z_7s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_3_z_us r 1 6 h20)
    (cut6_7_z_us r 1 3 h16)
    (cut6_9_z_7s r 1 h8)
    (cut3_1_6_9s r h6)
    (cut3_6_z_us r 6 1 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_9_6_7s r h5)
    (cut7_1_z_9s r 3 h10)
    (cut7_6_z_us r 3 1 h17)
    (cut7_3_z_us r 3 6 h19)
    (cut7_9_z_us r 3 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_6_z_up r 7 1 h23)
    (cut9_3_z_up r 7 6 h22)
    (cut9_7_z_up r 7 3 h24)

theorem seed25951 (r : Model) : Yes (asgn r) (seeds 25951) :=
  moveClause r 25951 (sparseMask 0x1fd040704af04c507450781083d097909cd0a2b0b03318932133217321b321f324933e7363d363f36a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq7243 r) rfl
  let h7 := neg h (eq7242 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 1 6 3 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_3_10_6s r h7)
    (cut1_7_10_us r 3 h11)
    (cut1_10_z_7s r 10 h14)
    (cut6_1_z_10s r 1 h12)
    (cut6_3_z_us r 1 6 h20)
    (cut6_7_z_us r 1 3 h16)
    (cut6_10_z_7s r 1 h8)
    (cut3_1_6_10s r h6)
    (cut3_6_z_us r 6 1 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_10_6_7s r h5)
    (cut7_1_z_10s r 3 h10)
    (cut7_6_z_us r 3 1 h17)
    (cut7_3_z_us r 3 6 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed25952 (r : Model) : Yes (asgn r) (seeds 25952) :=
  moveClause r 25952 (sparseMask 0x5f00c904af04c507450781083d097909cd0a2b0b03318932133217321b321f324933e7363d363f36a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq7243 r) rfl
  let h7 := neg h (eq7242 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 1 6 3 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_3_10_6s r h7)
    (cut1_7_10_us r 3 h11)
    (cut1_10_z_7s r 10 h14)
    (cut6_1_z_10s r 1 h12)
    (cut6_3_z_us r 1 6 h20)
    (cut6_7_z_us r 1 3 h16)
    (cut6_10_z_7s r 1 h8)
    (cut3_1_6_10s r h6)
    (cut3_6_z_us r 6 1 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_10_6_7s r h5)
    (cut7_1_z_10s r 3 h10)
    (cut7_6_z_us r 3 1 h17)
    (cut7_3_z_us r 3 6 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed25953 (r : Model) : Yes (asgn r) (seeds 25953) :=
  moveClause r 25953 (sparseMask 0x1df029902c3040704af04d9061506c10745079108d508e30a2b0b0b30e330f7319f31a3324b3363336534e334e536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq7070 r) rfl
  let h8 := neg h (eq7069 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 3 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_3_5_6s r h8)
    (cut1_8_5_us r 3 h14)
    (cut1_5_z_8s r 5 h13)
    (cut6_1_z_us r 1 5 h24)
    (cut6_3_z_us r 1 6 h22)
    (cut6_8_z_us r 1 3 h16)
    (cut6_5_z_8s r 1 h9)
    (cut3_1_6_5s r h7)
    (cut3_6_z_us r 6 1 h19)
    (cut3_8_6_us r 3 h11)
    (cut3_5_6_8s r h6)
    (cut8_1_z_us r 3 5 h23)
    (cut8_6_z_us r 3 1 h18)
    (cut8_3_z_us r 3 6 h21)
    (cut8_5_z_us r 3 8 h20)
    (cut5_1_8_us r 5 h12)
    (cut5_6_8_us r 1 h10)
    (cut5_3_8_6s r h5)
    (cut5_8_z_us r 8 3 h17)

theorem seed25954 (r : Model) : Yes (asgn r) (seeds 25954) :=
  moveClause r 25954 (sparseMask 0x5500c902c202d404af04d904ea07450791079e08e308f60909096e0a2b0b0b31bb31df31e331ef324b33f13627362936af) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq7232 r) rfl
  let h7 := neg h (eq7231 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 6 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h12)
    (cut1_3_9_6s r h7)
    (cut1_8_9_us r 3 h10)
    (cut1_9_z_8s r 9 h13)
    (cut6_1_z_9s r 1 h11)
    (cut6_3_z_us r 1 6 h18)
    (cut6_8_z_us r 1 3 h14)
    (cut6_9_z_8s r 1 h8)
    (cut3_1_6_9s r h6)
    (cut3_6_z_us r 6 1 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_9_6_8s r h5)
    (cut8_1_z_9p r 3 h19)
    (cut8_6_z_us r 3 1 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_6_z_up r 8 1 h22)
    (cut9_3_z_up r 8 6 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed25955 (r : Model) : Yes (asgn r) (seeds 25955) :=
  moveClause r 25955 (sparseMask 0x1fd02c0040704af04d90745079108e3097d09d00a2b0b0b31c3321332173223324b33f5363d363f36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7243 r) rfl
  let h7 := neg h (eq7242 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_3_10_6s r h7)
    (cut1_8_10_us r 3 h10)
    (cut1_10_z_8s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_3_z_us r 1 6 h18)
    (cut6_8_z_us r 1 3 h14)
    (cut6_10_z_8s r 1 h8)
    (cut3_1_6_10s r h6)
    (cut3_6_z_us r 6 1 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_10_6_8s r h5)
    (cut8_1_z_10p r 3 h19)
    (cut8_6_z_us r 3 1 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed25956 (r : Model) : Yes (asgn r) (seeds 25956) :=
  moveClause r 25956 (sparseMask 0x5f00c902c004af04d90745079108e3097d09d00a2b0b0b31c3321332173223324b33f5363d363f36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7243 r) rfl
  let h7 := neg h (eq7242 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 6 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_3_10_6s r h7)
    (cut1_8_10_us r 3 h10)
    (cut1_10_z_8s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_3_z_us r 1 6 h18)
    (cut6_8_z_us r 1 3 h14)
    (cut6_10_z_8s r 1 h8)
    (cut3_1_6_10s r h6)
    (cut3_6_z_us r 6 1 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_10_6_8s r h5)
    (cut8_1_z_10p r 3 h19)
    (cut8_6_z_us r 3 1 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed25957 (r : Model) : Yes (asgn r) (seeds 25957) :=
  moveClause r 25957 (sparseMask 0x29902d4040704af04ea052105ec07190745079e0921094b09610a2b0b110b253111311531cf31d3324d32e732e936b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_3_z_6s r 4 h13)
    (cut1_9_z_us r 4 3 h16)
    (cut1_4_z_9s r 4 h11)
    (cut6_1_z_us r 1 4 h20)
    (cut6_3_z_us r 1 6 h19)
    (cut6_9_z_us r 1 3 h14)
    (cut6_4_z_9s r 1 h7)
    (cut3_1_6_us r 4 h12)
    (cut3_6_z_us r 6 1 h17)
    (cut3_9_6_us r 3 h9)
    (cut3_4_6_9s r h6)
    (cut9_1_z_up r 3 4 h21)
    (cut9_6_z_up r 3 1 h24)
    (cut9_3_z_up r 3 6 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut4_1_9_us r 4 h10)
    (cut4_6_9_us r 1 h8)
    (cut4_3_9_6s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed25958 (r : Model) : Yes (asgn r) (seeds 25958) :=
  moveClause r 25958 (sparseMask 0x4100c902d404af04ea0745079e07c10856096109690a2b0b113169316d317f31e731eb324d329133f933fb35fb35fd36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7210 r) rfl
  let h7 := neg h (eq7209 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 6 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h16)
    (cut1_3_7_6s r h7)
    (cut1_9_7_us r 3 h14)
    (cut1_7_z_9s r 7 h13)
    (cut6_1_z_7s r 1 h15)
    (cut6_3_z_us r 1 6 h20)
    (cut6_9_z_us r 1 3 h18)
    (cut6_7_z_9s r 1 h9)
    (cut3_1_6_7s r h6)
    (cut3_6_z_us r 6 1 h19)
    (cut3_9_6_us r 3 h11)
    (cut3_7_6_9s r h5)
    (cut9_1_z_up r 3 7 h21)
    (cut9_6_z_up r 3 1 h23)
    (cut9_3_z_up r 3 6 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_1_9_us r 7 h12)
    (cut7_6_9_us r 1 h8)
    (cut7_3_9_us r 6 h10)
    (cut7_9_z_us r 9 3 h17)

theorem seed25959 (r : Model) : Yes (asgn r) (seeds 25959) :=
  moveClause r 25959 (sparseMask 0x4b00c902c202d404af04d804ea07450790079e087308f60961096e0a2b0b1131a731ab31bb31ef324d33ff3611361336bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7221 r) rfl
  let h7 := neg h (eq7220 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 6 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_3_8_6s r h7)
    (cut1_9_8_us r 3 h11)
    (cut1_8_z_9s r 8 h10)
    (cut6_1_z_8s r 1 h12)
    (cut6_3_z_us r 1 6 h16)
    (cut6_9_z_us r 1 3 h14)
    (cut6_8_z_9s r 1 h8)
    (cut3_1_6_8s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut3_9_6_us r 3 h9)
    (cut3_8_6_9s r h5)
    (cut9_1_z_up r 3 8 h18)
    (cut9_6_z_up r 3 1 h22)
    (cut9_3_z_up r 3 6 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_6_9_up r 1 h21)
    (cut8_3_9_up r 6 h19)
    (cut8_9_z_up r 9 3 h24)

theorem seed25960 (r : Model) : Yes (asgn r) (seeds 25960) :=
  moveClause r 25960 (sparseMask 0x5f00c904af04ea0745079e096109810a2b0b1131f7321332173227324d3403363d363f36bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq7243 r) rfl
  let h7 := neg h (eq7242 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_3_10_6s r h7)
    (cut1_9_10_us r 3 h10)
    (cut1_10_z_9s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_3_z_us r 1 6 h16)
    (cut6_9_z_us r 1 3 h14)
    (cut6_10_z_9s r 1 h8)
    (cut3_1_6_10s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut3_9_6_us r 3 h9)
    (cut3_10_6_9s r h5)
    (cut9_1_z_10p r 3)
    (cut9_6_z_up r 3 1 h18)
    (cut9_3_z_up r 3 6 h17)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_6_z_up r 9 1)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed25961 (r : Model) : Yes (asgn r) (seeds 25961) :=
  moveClause r 25961 (sparseMask 0x2990311040704af071907450991099d09c70a2b0a5f0b153111311532153219324f3297329936853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 3 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h18)
    (cut1_3_z_6s r 2 h13)
    (cut1_10_z_us r 2 3 h16)
    (cut1_2_z_10s r 2 h8)
    (cut6_1_z_us r 1 2 h20)
    (cut6_3_z_us r 1 6 h19)
    (cut6_10_z_us r 1 3 h14)
    (cut6_2_z_10s r 1 h10)
    (cut3_1_6_us r 2 h12)
    (cut3_6_z_us r 6 1 h17)
    (cut3_10_6_us r 3 h9)
    (cut3_2_6_10s r h5)
    (cut10_1_z_up r 3 2)
    (cut10_6_z_up r 3 1)
    (cut10_3_z_up r 3 6)
    (cut10_2_z_up r 3 10)
    (cut2_1_10_us r 2 h7)
    (cut2_6_10_us r 1 h11)
    (cut2_3_10_6s r h6)
    (cut2_10_z_us r 10 3 h15)

theorem seed25962 (r : Model) : Yes (asgn r) (seeds 25962) :=
  moveClause r 25962 (sparseMask 0x299040704af052707190745099109b509c70a2b0b150b253111311532033207324f32f732f936c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_3_z_6s r 4 h13)
    (cut1_10_z_us r 4 3 h16)
    (cut1_4_z_10s r 4 h11)
    (cut6_1_z_us r 1 4 h20)
    (cut6_3_z_us r 1 6 h19)
    (cut6_10_z_us r 1 3 h14)
    (cut6_4_z_10s r 1 h7)
    (cut3_1_6_us r 4 h12)
    (cut3_6_z_us r 6 1 h17)
    (cut3_10_6_us r 3 h9)
    (cut3_4_6_10s r h6)
    (cut10_1_z_up r 3 4)
    (cut10_6_z_up r 3 1)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut4_1_10_us r 4 h10)
    (cut4_6_10_us r 1 h8)
    (cut4_3_10_6s r h5)
    (cut4_10_z_us r 10 3 h15)

theorem seed25963 (r : Model) : Yes (asgn r) (seeds 25963) :=
  moveClause r 25963 (sparseMask 0x4b00c902c004af04d60745078e087909c709d00a2b0b1531a731ab31c33223324f340d3611361336cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7221 r) rfl
  let h7 := neg h (eq7220 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 6 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_3_8_6s r h7)
    (cut1_10_8_us r 3 h11)
    (cut1_8_z_10s r 8 h10)
    (cut6_1_z_8s r 1 h12)
    (cut6_3_z_us r 1 6 h16)
    (cut6_10_z_us r 1 3 h14)
    (cut6_8_z_10s r 1 h8)
    (cut3_1_6_8s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut3_10_6_us r 3 h9)
    (cut3_8_6_10s r h5)
    (cut10_1_z_up r 3 8)
    (cut10_6_z_up r 3 1)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h17)
    (cut8_6_10_up r 1 h19)
    (cut8_3_10_up r 6 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed25964 (r : Model) : Yes (asgn r) (seeds 25964) :=
  moveClause r 25964 (sparseMask 0x5500c904af0745090f09c70a2b0b1531df31e331f73227324f34113627362936cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7232 r) rfl
  let h7 := neg h (eq7231 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTestAlt r.q 1 6 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_3_9_6s r h7)
    (cut1_10_9_us r 3 h11)
    (cut1_9_z_10s r 9 h10)
    (cut6_1_z_9s r 1 h12)
    (cut6_3_z_us r 1 6 h16)
    (cut6_10_z_us r 1 3 h14)
    (cut6_9_z_10s r 1 h8)
    (cut3_1_6_9s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut3_10_6_us r 3 h9)
    (cut3_9_6_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_6_z_up r 3 1)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed25965 (r : Model) : Yes (asgn r) (seeds 25965) :=
  moveClause r 25965 (sparseMask 0x410103016d018f02af05b105c70703075b078107cb07df083d09fd0a2b0c0b3087308d30bb30bd3169316d32bd35ff3601) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7212 r) rfl
  let h6 := neg h (eq7211 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h9)
    (cut1_4_7_6s r h6)
    (cut1_0_7_us r 4 h12)
    (cut1_7_z_us r 7 0 h15)
    (cut6_1_z_7s r 1 h8)
    (cut6_4_z_us r 1 6 h21)
    (cut6_0_z_us r 1 4 h24)
    (cut6_7_z_us r 1 0 h14)
    (cut4_1_6_7s r h5)
    (cut4_6_z_us r 6 1 h18)
    (cut4_0_6_us r 4 h10)
    (cut4_7_6_us r 0 h7)
    (cut0_1_z_7s r 4 h13)
    (cut0_6_z_us r 4 1 h19)
    (cut0_4_z_6s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_6_z_us r 0 1 h17)
    (cut7_4_z_us r 0 6 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed25966 (r : Model) : Yes (asgn r) (seeds 25966) :=
  moveClause r 25966 (sparseMask 0x5f0103016d05b10703075b0985099109c709fd0a2b0ccb30ab30b130bb30bd3213321732c336413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 4 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h9)
    (cut1_4_10_6s r h6)
    (cut1_0_10_us r 4 h12)
    (cut1_10_z_us r 10 0 h15)
    (cut6_1_z_10s r 1 h8)
    (cut6_4_z_us r 1 6 h19)
    (cut6_0_z_us r 1 4 h20)
    (cut6_10_z_us r 1 0 h14)
    (cut4_1_6_10s r h5)
    (cut4_6_z_us r 6 1 h17)
    (cut4_0_6_us r 4 h10)
    (cut4_10_6_us r 0 h7)
    (cut0_1_z_10s r 4 h13)
    (cut0_6_z_us r 4 1 h18)
    (cut0_4_z_6s r 4 h11)
    (cut0_10_z_us r 4 0 h16)
    (cut10_1_z_up r 0 10)
    (cut10_6_z_up r 0 1)
    (cut10_4_z_up r 0 6)
    (cut10_0_z_up r 0 4)

theorem seed25967 (r : Model) : Yes (asgn r) (seeds 25967) :=
  moveClause r 25967 (sparseMask 0x1f702d403a703e2050f05b105ec072f075b079e0921092f09610a2b0aaf0b33311b311f31df31e3327f328132c1362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 4 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_4_9_6s r h6)
    (cut1_2_9_us r 4 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut6_1_z_9s r 1 h10)
    (cut6_4_z_us r 1 6 h19)
    (cut6_2_z_us r 1 4 h20)
    (cut6_9_z_us r 1 2 h14)
    (cut4_1_6_9s r h5)
    (cut4_6_z_us r 6 1 h17)
    (cut4_2_6_us r 4 h12)
    (cut4_9_6_us r 2 h7)
    (cut2_1_z_9s r 4 h8)
    (cut2_6_z_us r 4 1 h18)
    (cut2_4_z_6s r 4 h13)
    (cut2_9_z_us r 4 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_6_z_up r 2 1 h24)
    (cut9_4_z_up r 2 6 h23)
    (cut9_2_z_up r 2 4 h22)

theorem seed25968 (r : Model) : Yes (asgn r) (seeds 25968) :=
  moveClause r 25968 (sparseMask 0x55010302d403a703e205b105ec072f075b079e0921092f09610a2b0aaf0b33311b311f31df31e3327f328132c1362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 4 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_4_9_6s r h6)
    (cut1_2_9_us r 4 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut6_1_z_9s r 1 h10)
    (cut6_4_z_us r 1 6 h19)
    (cut6_2_z_us r 1 4 h20)
    (cut6_9_z_us r 1 2 h14)
    (cut4_1_6_9s r h5)
    (cut4_6_z_us r 6 1 h17)
    (cut4_2_6_us r 4 h12)
    (cut4_9_6_us r 2 h7)
    (cut2_1_z_9s r 4 h8)
    (cut2_6_z_us r 4 1 h18)
    (cut2_4_z_6s r 4 h13)
    (cut2_9_z_us r 4 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_6_z_up r 2 1 h24)
    (cut9_4_z_up r 2 6 h23)
    (cut9_2_z_up r 2 4 h22)

theorem seed25969 (r : Model) : Yes (asgn r) (seeds 25969) :=
  moveClause r 25969 (sparseMask 0x1fd03a7050f05b1072f075b0991099d09c70a2b0ab30b33311b311f321332173297329932c336413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 6 4 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_4_10_6s r h6)
    (cut1_2_10_us r 4 h9)
    (cut1_10_z_us r 10 2 h16)
    (cut6_1_z_10s r 1 h10)
    (cut6_4_z_us r 1 6 h19)
    (cut6_2_z_us r 1 4 h20)
    (cut6_10_z_us r 1 2 h14)
    (cut4_1_6_10s r h5)
    (cut4_6_z_us r 6 1 h17)
    (cut4_2_6_us r 4 h12)
    (cut4_10_6_us r 2 h7)
    (cut2_1_z_10s r 4 h8)
    (cut2_6_z_us r 4 1 h18)
    (cut2_4_z_6s r 4 h13)
    (cut2_10_z_us r 4 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut10_4_z_up r 2 6)
    (cut10_2_z_up r 2 4)

theorem seed25970 (r : Model) : Yes (asgn r) (seeds 25970) :=
  moveClause r 25970 (sparseMask 0x1f702d4050f05b105ec069b06d0075b076f079e08fd095709610a2b0b4d310131d731db31df31e332b932bb35d3362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq7189 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_4_9_6s r h6)
    (cut1_5_9_us r 4 h13)
    (cut1_9_z_5s r 9 h14)
    (cut6_1_z_9s r 1 h10)
    (cut6_4_z_us r 1 6 h20)
    (cut6_5_z_us r 1 4 h19)
    (cut6_9_z_us r 1 5 h15)
    (cut4_1_6_9s r h5)
    (cut4_6_z_us r 6 1 h18)
    (cut4_5_6_us r 4 h9)
    (cut4_9_6_5s r h7)
    (cut5_1_z_9s r 4 h12)
    (cut5_6_z_us r 4 1 h17)
    (cut5_4_z_6s r 4 h8)
    (cut5_9_z_us r 4 5 h16)
    (cut9_1_z_up r 5 9 h21)
    (cut9_6_z_up r 5 1 h24)
    (cut9_4_z_up r 5 6 h22)
    (cut9_5_z_up r 5 4 h23)

theorem seed25971 (r : Model) : Yes (asgn r) (seeds 25971) :=
  moveClause r 25971 (sparseMask 0x1fd050f05b1069b075b076f097109bf09c70a2b0b4d310b320b320f3213321732b932bb35d536413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 1 6 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_4_10_6s r h6)
    (cut1_5_10_us r 4 h13)
    (cut1_10_z_5s r 10 h14)
    (cut6_1_z_10s r 1 h10)
    (cut6_4_z_us r 1 6 h20)
    (cut6_5_z_us r 1 4 h19)
    (cut6_10_z_us r 1 5 h15)
    (cut4_1_6_10s r h5)
    (cut4_6_z_us r 6 1 h18)
    (cut4_5_6_us r 4 h9)
    (cut4_10_6_5s r h7)
    (cut5_1_z_10s r 4 h12)
    (cut5_6_z_us r 4 1 h17)
    (cut5_4_z_6s r 4 h8)
    (cut5_10_z_us r 4 5 h16)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_4_z_up r 5 6)
    (cut10_5_z_up r 5 4)

theorem seed25972 (r : Model) : Yes (asgn r) (seeds 25972) :=
  moveClause r 25972 (sparseMask 0x1f702d4050f05b105c705ec075b0781079e083d0856090509690a2b0b63317f31df31e331e731eb32bd33e3362b362d36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq7234 r) rfl
  let h7 := neg h (eq7233 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_4_9_6s r h7)
    (cut1_7_9_us r 4 h11)
    (cut1_9_z_7s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_4_z_us r 1 6 h20)
    (cut6_7_z_us r 1 4 h16)
    (cut6_9_z_7s r 1 h8)
    (cut4_1_6_9s r h6)
    (cut4_6_z_us r 6 1 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_9_6_7s r h5)
    (cut7_1_z_9s r 4 h10)
    (cut7_6_z_us r 4 1 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_6_z_up r 7 1 h23)
    (cut9_4_z_up r 7 6 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed25973 (r : Model) : Yes (asgn r) (seeds 25973) :=
  moveClause r 25973 (sparseMask 0x55010302d405b105c705ec075b0781079e083d0856090509690a2b0b63317f31df31e331e731eb32bd33e3362b362d36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq7234 r) rfl
  let h7 := neg h (eq7233 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 6 4 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_4_9_6s r h7)
    (cut1_7_9_us r 4 h11)
    (cut1_9_z_7s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_4_z_us r 1 6 h20)
    (cut6_7_z_us r 1 4 h16)
    (cut6_9_z_7s r 1 h8)
    (cut4_1_6_9s r h6)
    (cut4_6_z_us r 6 1 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_9_6_7s r h5)
    (cut7_1_z_9s r 4 h10)
    (cut7_6_z_us r 4 1 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_6_z_up r 7 1 h23)
    (cut9_4_z_up r 7 6 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed25974 (r : Model) : Yes (asgn r) (seeds 25974) :=
  moveClause r 25974 (sparseMask 0x1fd050f05b105c7075b0781083d097909cd0a2b0b63318932133217321b321f32bd33e73641364336d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7319 r) rfl
  let h6 := neg h (eq7245 r) rfl
  let h7 := neg h (eq7244 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 1 6 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_4_10_6s r h7)
    (cut1_7_10_us r 4 h11)
    (cut1_10_z_7s r 10 h14)
    (cut6_1_z_10s r 1 h12)
    (cut6_4_z_us r 1 6 h20)
    (cut6_7_z_us r 1 4 h16)
    (cut6_10_z_7s r 1 h8)
    (cut4_1_6_10s r h6)
    (cut4_6_z_us r 6 1 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_10_6_7s r h5)
    (cut7_1_z_10s r 4 h10)
    (cut7_6_z_us r 4 1 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)

theorem seed25975 (r : Model) : Yes (asgn r) (seeds 25975) :=
  moveClause r 25975 (sparseMask 0x5f010302c005b105db075b079108e3097d09d00a2b0b6b31c332133217322332bf33f53641364336e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq7245 r) rfl
  let h7 := neg h (eq7244 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 6 4 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_4_10_6s r h7)
    (cut1_8_10_us r 4 h10)
    (cut1_10_z_8s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_4_z_us r 1 6 h18)
    (cut6_8_z_us r 1 4 h14)
    (cut6_10_z_8s r 1 h8)
    (cut4_1_6_10s r h6)
    (cut4_6_z_us r 6 1 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_10_6_8s r h5)
    (cut8_1_z_10p r 4 h19)
    (cut8_6_z_us r 4 1 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed25976 (r : Model) : Yes (asgn r) (seeds 25976) :=
  moveClause r 25976 (sparseMask 0x29902d4041904ea050f05b105ec0719075b079e0921093d09610a2b0ac30b713119311d31c731cb328b328d32c136b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_4_z_6s r 3 h13)
    (cut1_9_z_us r 3 4 h16)
    (cut1_3_z_9s r 3 h11)
    (cut6_1_z_us r 1 3 h20)
    (cut6_4_z_us r 1 6 h19)
    (cut6_9_z_us r 1 4 h14)
    (cut6_3_z_9s r 1 h8)
    (cut4_1_6_us r 3 h12)
    (cut4_6_z_us r 6 1 h17)
    (cut4_9_6_us r 4 h7)
    (cut4_3_6_9s r h5)
    (cut9_1_z_up r 4 3 h21)
    (cut9_6_z_up r 4 1 h24)
    (cut9_4_z_up r 4 6 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut3_1_9_us r 3 h10)
    (cut3_6_9_us r 1 h9)
    (cut3_4_9_6s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed25977 (r : Model) : Yes (asgn r) (seeds 25977) :=
  moveClause r 25977 (sparseMask 0x1df029902d4050f05b105ec061b06d0075b079e095709610a2b0b7130e3310131d731db32c13377337934e734e936e336e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7326 r) rfl
  let h6 := neg h (eq7325 r) rfl
  let h7 := neg h (eq7072 r) rfl
  let h8 := neg h (eq7071 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_4_5_6s r h8)
    (cut1_9_5_us r 4 h14)
    (cut1_5_z_9s r 5 h13)
    (cut6_1_z_us r 1 5 h20)
    (cut6_4_z_us r 1 6 h19)
    (cut6_9_z_us r 1 4 h16)
    (cut6_5_z_9s r 1 h9)
    (cut4_1_6_5s r h7)
    (cut4_6_z_us r 6 1 h18)
    (cut4_9_6_us r 4 h11)
    (cut4_5_6_9s r h6)
    (cut9_1_z_up r 4 5 h21)
    (cut9_6_z_up r 4 1 h24)
    (cut9_4_z_up r 4 6 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut5_1_9_us r 5 h12)
    (cut5_6_9_us r 1 h10)
    (cut5_4_9_6s r h5)
    (cut5_9_z_us r 9 4 h17)

theorem seed25978 (r : Model) : Yes (asgn r) (seeds 25978) :=
  moveClause r 25978 (sparseMask 0x299041f050f05b10719075b099109a909c70a2b0ac30b753119311d31fb31ff32a332a532c336c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_4_z_6s r 3 h13)
    (cut1_10_z_us r 3 4 h16)
    (cut1_3_z_10s r 3 h11)
    (cut6_1_z_us r 1 3 h20)
    (cut6_4_z_us r 1 6 h19)
    (cut6_10_z_us r 1 4 h14)
    (cut6_3_z_10s r 1 h8)
    (cut4_1_6_us r 3 h12)
    (cut4_6_z_us r 6 1 h17)
    (cut4_10_6_us r 4 h7)
    (cut4_3_6_10s r h5)
    (cut10_1_z_up r 4 3)
    (cut10_6_z_up r 4 1)
    (cut10_4_z_up r 4 6)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h10)
    (cut3_6_10_us r 1 h9)
    (cut3_4_10_6s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed25979 (r : Model) : Yes (asgn r) (seeds 25979) :=
  moveClause r 25979 (sparseMask 0x1df0299050f05b10621075b09bf09c70a2b0b7530e3310b320b320f32c3338b338d34e734e936ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq7072 r) rfl
  let h8 := neg h (eq7071 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_4_5_6s r h8)
    (cut1_10_5_us r 4 h14)
    (cut1_5_z_10s r 5 h13)
    (cut6_1_z_us r 1 5 h20)
    (cut6_4_z_us r 1 6 h19)
    (cut6_10_z_us r 1 4 h16)
    (cut6_5_z_10s r 1 h9)
    (cut4_1_6_5s r h7)
    (cut4_6_z_us r 6 1 h18)
    (cut4_10_6_us r 4 h11)
    (cut4_5_6_10s r h6)
    (cut10_1_z_up r 4 5)
    (cut10_6_z_up r 4 1)
    (cut10_4_z_up r 4 6)
    (cut10_5_z_up r 4 10)
    (cut5_1_10_us r 5 h12)
    (cut5_6_10_us r 1 h10)
    (cut5_4_10_6s r h5)
    (cut5_10_z_us r 10 4 h17)

theorem seed25980 (r : Model) : Yes (asgn r) (seeds 25980) :=
  moveClause r 25980 (sparseMask 0x3300410131016d018f02af069b06af076f078107df083d0a2b0c0b30df30e130e730eb3169316d334134a734a936033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq7040 r) rfl
  let h8 := neg h (eq7039 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 5 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h11)
    (cut1_5_7_6s r h6)
    (cut1_0_7_5s r h7)
    (cut1_7_z_us r 7 0 h17)
    (cut6_1_z_7s r 1 h10)
    (cut6_5_z_us r 1 6 h21)
    (cut6_0_z_us r 1 5 h24)
    (cut6_7_z_us r 1 0 h16)
    (cut5_1_6_7s r h5)
    (cut5_6_z_us r 6 1 h19)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h9)
    (cut0_1_5_7s r h8)
    (cut0_6_5_us r 1 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_7_5_us r 0 h12)
    (cut7_1_z_us r 0 7 h22)
    (cut7_6_z_us r 0 1 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut7_0_z_us r 0 5 h23)

theorem seed25981 (r : Model) : Yes (asgn r) (seeds 25981) :=
  moveClause r 25981 (sparseMask 0x33004b0131016d01ab02c3069b06c1076f0791088f08e30a2b0c4d30df30e130e730f531a731ab334534ab34ad3619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq7042 r) rfl
  let h8 := neg h (eq7041 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 5 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h11)
    (cut1_5_8_6s r h6)
    (cut1_0_8_5s r h7)
    (cut1_8_z_us r 8 0 h17)
    (cut6_1_z_8s r 1 h10)
    (cut6_5_z_us r 1 6 h21)
    (cut6_0_z_us r 1 5 h24)
    (cut6_8_z_us r 1 0 h16)
    (cut5_1_6_8s r h5)
    (cut5_6_z_us r 6 1 h19)
    (cut5_0_6_us r 5 h13)
    (cut5_8_6_us r 0 h9)
    (cut0_1_5_8s r h8)
    (cut0_6_5_us r 1 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_8_5_us r 0 h12)
    (cut8_1_z_us r 0 8 h22)
    (cut8_6_z_us r 0 1 h18)
    (cut8_5_z_us r 0 6 h20)
    (cut8_0_z_us r 0 5 h23)

theorem seed25982 (r : Model) : Yes (asgn r) (seeds 25982) :=
  moveClause r 25982 (sparseMask 0x3300550131016d01c002d4069b06d0076f079e092109610a2b0c8d30df30e130e730ff31df31e3334934af34b1362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7044 r) rfl
  let h8 := neg h (eq7043 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 5 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_5_9_6s r h6)
    (cut1_0_9_5s r h7)
    (cut1_9_z_us r 9 0 h17)
    (cut6_1_z_9s r 1 h10)
    (cut6_5_z_us r 1 6 h19)
    (cut6_0_z_us r 1 5 h20)
    (cut6_9_z_us r 1 0 h16)
    (cut5_1_6_9s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_0_6_us r 5 h13)
    (cut5_9_6_us r 0 h9)
    (cut0_1_5_9s r h8)
    (cut0_6_5_us r 1 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_9_5_us r 0 h12)
    (cut9_1_z_up r 0 9 h22)
    (cut9_6_z_up r 0 1 h24)
    (cut9_5_z_up r 0 6 h23)
    (cut9_0_z_up r 0 5 h21)

theorem seed25983 (r : Model) : Yes (asgn r) (seeds 25983) :=
  moveClause r 25983 (sparseMask 0x33005f0131016d069b076f099109c70a2b0ccb30df30e130e7310932133217334d34b334b536453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7046 r) rfl
  let h8 := neg h (eq7045 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTestAlt r.q 1 6 5 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_5_10_6s r h6)
    (cut1_0_10_5s r h7)
    (cut1_10_z_us r 10 0 h17)
    (cut6_1_z_10s r 1 h10)
    (cut6_5_z_us r 1 6 h19)
    (cut6_0_z_us r 1 5 h20)
    (cut6_10_z_us r 1 0 h16)
    (cut5_1_6_10s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_0_6_us r 5 h13)
    (cut5_10_6_us r 0 h9)
    (cut0_1_5_10s r h8)
    (cut0_6_5_us r 1 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_10_5_us r 0 h12)
    (cut10_1_z_up r 0 10)
    (cut10_6_z_up r 0 1)
    (cut10_5_z_up r 0 6)
    (cut10_0_z_up r 0 5)

theorem seed25984 (r : Model) : Yes (asgn r) (seeds 25984) :=
  moveClause r 25984 (sparseMask 0x245029902f303a7043f04af0609069b07190745076f0a2b0a6d0ac330d130d530e53121312331253127322b322d32453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6591 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6588 r) rfl
  let h13 := neg h (eq6558 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 6 5 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_5_z_6s r 3 h12)
    (cut1_2_z_5s r 3 h8)
    (cut1_3_z_us r 3 2 h21)
    (cut6_1_z_us r 1 3 h23)
    (cut6_5_z_us r 1 6 h19)
    (cut6_2_z_us r 1 5 h22)
    (cut6_3_z_us r 1 2 h20)
    (cut5_1_6_us r 3 h10)
    (cut5_6_z_us r 6 1 h16)
    (cut5_2_6_us r 5 h9)
    (cut5_3_6_us r 2 h5)
    (cut2_1_5_us r 3 h7)
    (cut2_6_5_us r 1 h13)
    (cut2_5_z_6s r 5 h11)
    (cut2_3_5_us r 2 h15)
    (cut3_1_z_us r 2 3 h24)
    (cut3_6_z_us r 2 1 h17)
    (cut3_5_z_6s r 2 h6)
    (cut3_2_z_5s r 2 h14)

theorem seed25985 (r : Model) : Yes (asgn r) (seeds 25985) :=
  moveClause r 25985 (sparseMask 0x55013102d402f303a703e2069b06d0076f079e092109610a2b0aaf30e531033123312731df31e33349351b351d362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7098 r) rfl
  let h8 := neg h (eq7097 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 6 5 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_5_9_6s r h6)
    (cut1_2_9_5s r h8)
    (cut1_9_z_us r 9 2 h17)
    (cut6_1_z_9s r 1 h10)
    (cut6_5_z_us r 1 6 h19)
    (cut6_2_z_us r 1 5 h20)
    (cut6_9_z_us r 1 2 h16)
    (cut5_1_6_9s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_2_6_us r 5 h12)
    (cut5_9_6_us r 2 h9)
    (cut2_1_5_9s r h7)
    (cut2_6_5_us r 1 h15)
    (cut2_5_z_6s r 5 h13)
    (cut2_9_5_us r 2 h14)
    (cut9_1_z_up r 2 9 h21)
    (cut9_6_z_up r 2 1 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut9_2_z_up r 2 5 h22)

theorem seed25986 (r : Model) : Yes (asgn r) (seeds 25986) :=
  moveClause r 25986 (sparseMask 0x1fd02f303a70609069b076f099109c70a2b0ab330e5310d3123312732133217334d352f353136453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7108 r) rfl
  let h8 := neg h (eq7107 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 6 5 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_5_10_6s r h6)
    (cut1_2_10_5s r h8)
    (cut1_10_z_us r 10 2 h17)
    (cut6_1_z_10s r 1 h10)
    (cut6_5_z_us r 1 6 h19)
    (cut6_2_z_us r 1 5 h20)
    (cut6_10_z_us r 1 2 h16)
    (cut5_1_6_10s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_2_6_us r 5 h12)
    (cut5_10_6_us r 2 h9)
    (cut2_1_5_10s r h7)
    (cut2_6_5_us r 1 h15)
    (cut2_5_z_6s r 5 h13)
    (cut2_10_5_us r 2 h14)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut10_5_z_up r 2 6)
    (cut10_2_z_up r 2 5)

theorem seed25987 (r : Model) : Yes (asgn r) (seeds 25987) :=
  moveClause r 25987 (sparseMask 0x1f702d4040104af04ea0609069b06d0076f079e092109610a2b0b1131df31e332333239324532473349351f3521362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7100 r) rfl
  let h8 := neg h (eq7099 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6725 r) rfl
  let h14 := neg h (eq6685 r) rfl
  let h15 := neg h (eq6683 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 5 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h15)
    (cut1_5_9_6s r h6)
    (cut1_3_9_5s r h8)
    (cut1_9_z_us r 9 3 h17)
    (cut6_1_z_9s r 1 h14)
    (cut6_5_z_us r 1 6 h19)
    (cut6_3_z_us r 1 5 h20)
    (cut6_9_z_us r 1 3 h16)
    (cut5_1_6_9s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_3_6_us r 5 h10)
    (cut5_9_6_us r 3 h9)
    (cut3_1_5_9s r h7)
    (cut3_6_5_us r 1 h13)
    (cut3_5_z_6s r 5 h11)
    (cut3_9_5_us r 3 h12)
    (cut9_1_z_up r 3 9 h21)
    (cut9_6_z_up r 3 1 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut9_3_z_up r 3 5 h22)

theorem seed25988 (r : Model) : Yes (asgn r) (seeds 25988) :=
  moveClause r 25988 (sparseMask 0x1fd040104af0609069b076f099109c70a2b0b15321332173233323b32453247334d3533353536453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7110 r) rfl
  let h8 := neg h (eq7109 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6725 r) rfl
  let h14 := neg h (eq6711 r) rfl
  let h15 := neg h (eq6709 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 1 6 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h15)
    (cut1_5_10_6s r h6)
    (cut1_3_10_5s r h8)
    (cut1_10_z_us r 10 3 h17)
    (cut6_1_z_10s r 1 h14)
    (cut6_5_z_us r 1 6 h19)
    (cut6_3_z_us r 1 5 h20)
    (cut6_10_z_us r 1 3 h16)
    (cut5_1_6_10s r h5)
    (cut5_6_z_us r 6 1 h18)
    (cut5_3_6_us r 5 h10)
    (cut5_10_6_us r 3 h9)
    (cut3_1_5_10s r h7)
    (cut3_6_5_us r 1 h13)
    (cut3_5_z_6s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_1_z_up r 3 10)
    (cut10_6_z_up r 3 1)
    (cut10_5_z_up r 3 6)
    (cut10_3_z_up r 3 5)

theorem seed25989 (r : Model) : Yes (asgn r) (seeds 25989) :=
  moveClause r 25989 (sparseMask 0x29902af02ff03bd0609069b06af0719076f078107b1083d0a2b0a5f30ed30ef31213125316b316f32513253334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h19)
    (cut1_5_z_6s r 2 h13)
    (cut1_7_z_5s r 2 h15)
    (cut1_2_z_7s r 2 h9)
    (cut6_1_z_us r 1 2 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut6_2_z_7s r 1 h10)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_2_6_7s r h5)
    (cut7_1_z_us r 5 2 h23)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_2_z_us r 5 7 h22)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h11)
    (cut2_5_7_6s r h6)
    (cut2_7_z_5s r 7 h14)

theorem seed25990 (r : Model) : Yes (asgn r) (seeds 25990) :=
  moveClause r 25990 (sparseMask 0x29902af040d04c50609069b06af0719076f078107b1083d0a2b0ac330ed31213125315131553235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h19)
    (cut1_5_z_6s r 3 h14)
    (cut1_7_z_5s r 3 h15)
    (cut1_3_z_7s r 3 h12)
    (cut6_1_z_us r 1 3 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut6_3_z_7s r 1 h8)
    (cut5_1_6_us r 3 h13)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_3_6_7s r h5)
    (cut7_1_z_us r 5 3 h23)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut3_1_7_us r 3 h11)
    (cut3_6_7_us r 1 h9)
    (cut3_5_7_6s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed25991 (r : Model) : Yes (asgn r) (seeds 25991) :=
  moveClause r 25991 (sparseMask 0x29902af051505c70609069b06af0719076f078107b1083d0a2b0b2530ed312131253159315d32b132c932cb334136cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6618 r) rfl
  let h12 := neg h (eq6616 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h19)
    (cut1_5_z_6s r 4 h14)
    (cut1_7_z_5s r 4 h15)
    (cut1_4_z_7s r 4 h12)
    (cut6_1_z_us r 1 4 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut6_4_z_7s r 1 h8)
    (cut5_1_6_us r 4 h13)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_4_6_7s r h5)
    (cut7_1_z_us r 5 4 h23)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_4_z_us r 5 7 h22)
    (cut4_1_7_us r 4 h11)
    (cut4_6_7_us r 1 h9)
    (cut4_5_7_6s r h6)
    (cut4_7_z_5s r 7 h10)

theorem seed25992 (r : Model) : Yes (asgn r) (seeds 25992) :=
  moveClause r 25992 (sparseMask 0x1f102c30609069b06af06c1076f0781079107b1083d084b086d08ef0a2b317531a731ab31b3334133df35153619361b36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq7094 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 6 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_5_8_6s r h7)
    (cut1_7_8_5s r h8)
    (cut1_8_z_7s r 8 h14)
    (cut6_1_z_8s r 1 h12)
    (cut6_5_z_us r 1 6 h23)
    (cut6_7_z_us r 1 5 h17)
    (cut6_8_z_7s r 1 h9)
    (cut5_1_6_8s r h6)
    (cut5_6_z_us r 6 1 h20)
    (cut5_7_6_us r 5 h10)
    (cut5_8_6_7s r h5)
    (cut7_1_z_8s r 5 h11)
    (cut7_6_z_us r 5 1 h19)
    (cut7_5_z_us r 5 6 h22)
    (cut7_8_z_us r 5 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_6_z_us r 7 1 h18)
    (cut8_5_z_us r 7 6 h21)
    (cut8_7_z_us r 7 5 h16)

theorem seed25993 (r : Model) : Yes (asgn r) (seeds 25993) :=
  moveClause r 25993 (sparseMask 0x4b013102c3069b06af06c1076f0781079107b1083d084b086d08ef0a2b317531a731ab31b3334133df35153619361b36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq7094 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 6 5 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_5_8_6s r h7)
    (cut1_7_8_5s r h8)
    (cut1_8_z_7s r 8 h14)
    (cut6_1_z_8s r 1 h12)
    (cut6_5_z_us r 1 6 h23)
    (cut6_7_z_us r 1 5 h17)
    (cut6_8_z_7s r 1 h9)
    (cut5_1_6_8s r h6)
    (cut5_6_z_us r 6 1 h20)
    (cut5_7_6_us r 5 h10)
    (cut5_8_6_7s r h5)
    (cut7_1_z_8s r 5 h11)
    (cut7_6_z_us r 5 1 h19)
    (cut7_5_z_us r 5 6 h22)
    (cut7_8_z_us r 5 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_6_z_us r 7 1 h18)
    (cut8_5_z_us r 7 6 h21)
    (cut8_7_z_us r 7 5 h16)

theorem seed25994 (r : Model) : Yes (asgn r) (seeds 25994) :=
  moveClause r 25994 (sparseMask 0x55013102d4069b06af06d0076f0781079e07b1083d0856090509690a2b317f31df31e331eb334133e33529362f363136f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7236 r) rfl
  let h7 := neg h (eq7235 r) rfl
  let h8 := neg h (eq7104 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 6 5 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_5_9_6s r h7)
    (cut1_7_9_5s r h8)
    (cut1_9_z_7s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_5_z_us r 1 6 h20)
    (cut6_7_z_us r 1 5 h16)
    (cut6_9_z_7s r 1 h9)
    (cut5_1_6_9s r h6)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_9_6_7s r h5)
    (cut7_1_z_9s r 5 h11)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_9_z_us r 5 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_6_z_up r 7 1 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut9_7_z_up r 7 5 h24)

theorem seed25995 (r : Model) : Yes (asgn r) (seeds 25995) :=
  moveClause r 25995 (sparseMask 0x1fd0609069b06af076f078107b1083d097909cd0a2b318932133217321f334133e7353d3645364736fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7247 r) rfl
  let h7 := neg h (eq7246 r) rfl
  let h8 := neg h (eq7114 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 1 6 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_5_10_6s r h7)
    (cut1_7_10_5s r h8)
    (cut1_10_z_7s r 10 h14)
    (cut6_1_z_10s r 1 h12)
    (cut6_5_z_us r 1 6 h20)
    (cut6_7_z_us r 1 5 h16)
    (cut6_10_z_7s r 1 h9)
    (cut5_1_6_10s r h6)
    (cut5_6_z_us r 6 1 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_10_6_7s r h5)
    (cut7_1_z_10s r 5 h11)
    (cut7_6_z_us r 5 1 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_10_z_us r 5 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)

theorem seed25996 (r : Model) : Yes (asgn r) (seeds 25996) :=
  moveClause r 25996 (sparseMask 0x29902c3030503d10609069b06c10719076f0791086508e30a2b0a5f30f730f93121312531a931ad3267326933453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h19)
    (cut1_5_z_6s r 2 h13)
    (cut1_8_z_5s r 2 h15)
    (cut1_2_z_8s r 2 h9)
    (cut6_1_z_us r 1 2 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_8_z_us r 1 5 h16)
    (cut6_2_z_8s r 1 h10)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_2_6_8s r h5)
    (cut8_1_z_us r 5 2 h23)
    (cut8_6_z_us r 5 1 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut2_1_8_us r 2 h8)
    (cut2_6_8_us r 1 h11)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h14)

theorem seed25997 (r : Model) : Yes (asgn r) (seeds 25997) :=
  moveClause r 25997 (sparseMask 0x29902c3041304d90609069b06c10719076f0791086508e30a2b0ac330f731213125318f3193323732733275334536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h19)
    (cut1_5_z_6s r 3 h14)
    (cut1_8_z_5s r 3 h15)
    (cut1_3_z_8s r 3 h12)
    (cut6_1_z_us r 1 3 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_8_z_us r 1 5 h16)
    (cut6_3_z_8s r 1 h8)
    (cut5_1_6_us r 3 h13)
    (cut5_6_z_us r 6 1 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_3_6_8s r h5)
    (cut8_1_z_us r 5 3 h23)
    (cut8_6_z_us r 5 1 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut3_1_8_us r 3 h11)
    (cut3_6_8_us r 1 h9)
    (cut3_5_8_6s r h6)
    (cut3_8_z_5s r 8 h10)

theorem seed25998 (r : Model) : Yes (asgn r) (seeds 25998) :=
  moveClause r 25998 (sparseMask 0x29902c3051b05db0609069b06c10719076f0791086508e30a2b0b2530f7312131253197319b32b332d732d9334536d936db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7321 r) rfl
  let h6 := neg h (eq7320 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h19)
    (cut1_5_z_6s r 4 h14)
    (cut1_8_z_5s r 4 h15)
    (cut1_4_z_8s r 4 h12)
    (cut6_1_z_us r 1 4 h24)
    (cut6_5_z_us r 1 6 h21)
    (cut6_8_z_us r 1 5 h16)
    (cut6_4_z_8s r 1 h8)
    (cut5_1_6_us r 4 h13)
    (cut5_6_z_us r 6 1 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_4_6_8s r h5)
    (cut8_1_z_us r 5 4 h23)
    (cut8_6_z_us r 5 1 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut4_1_8_us r 4 h11)
    (cut4_6_8_us r 1 h9)
    (cut4_5_8_6s r h6)
    (cut4_8_z_5s r 8 h10)

theorem seed25999 (r : Model) : Yes (asgn r) (seeds 25999) :=
  moveClause r 25999 (sparseMask 0x1fd02c00609069b06c1076f0791086508e3097d09d00a2b31c332133217334533f5353f364536473701) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7247 r) rfl
  let h7 := neg h (eq7246 r) rfl
  let h8 := neg h (eq7115 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6862 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_5_10_6s r h7)
    (cut1_8_10_5s r h8)
    (cut1_10_z_8s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_5_z_us r 1 6 h18)
    (cut6_8_z_us r 1 5 h14)
    (cut6_10_z_8s r 1 h9)
    (cut5_1_6_10s r h6)
    (cut5_6_z_us r 6 1 h16)
    (cut5_8_6_us r 5 h10)
    (cut5_10_6_8s r h5)
    (cut8_1_z_10p r 5 h19)
    (cut8_6_z_us r 5 1 h15)
    (cut8_5_z_us r 5 6 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)

theorem seed26000 (r : Model) : Yes (asgn r) (seeds 26000) :=
  moveClause r 26000 (sparseMask 0x1eb02d40609069b06d0076f079e07c1085608fd096109690a2b3169316d31e731eb3349337f33f933fb3503360336053703) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq7085 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6689 r) rfl
  let h14 := neg h (eq6687 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h16)
    (cut1_5_7_6s r h7)
    (cut1_9_7_5s r h8)
    (cut1_7_z_9s r 7 h14)
    (cut6_1_z_7s r 1 h15)
    (cut6_5_z_us r 1 6 h20)
    (cut6_9_z_us r 1 5 h18)
    (cut6_7_z_9s r 1 h10)
    (cut5_1_6_7s r h6)
    (cut5_6_z_us r 6 1 h19)
    (cut5_9_6_us r 5 h12)
    (cut5_7_6_9s r h5)
    (cut9_1_z_up r 5 7 h21)
    (cut9_6_z_up r 5 1 h23)
    (cut9_5_z_up r 5 6 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut7_1_9_us r 7 h13)
    (cut7_6_9_us r 1 h9)
    (cut7_5_9_us r 6 h11)
    (cut7_9_z_us r 9 5 h17)

theorem seed26001 (r : Model) : Yes (asgn r) (seeds 26001) :=
  moveClause r 26001 (sparseMask 0x4b013102c202d4069b06c006d0076f0790079e087308f608fd0961096e0a2b31a731ab31ef334933ff35173619361b3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq7095 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 6 5 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_5_8_6s r h7)
    (cut1_9_8_5s r h8)
    (cut1_8_z_9s r 8 h11)
    (cut6_1_z_8s r 1 h12)
    (cut6_5_z_us r 1 6 h16)
    (cut6_9_z_us r 1 5 h14)
    (cut6_8_z_9s r 1 h9)
    (cut5_1_6_8s r h6)
    (cut5_6_z_us r 6 1 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_8_6_9s r h5)
    (cut9_1_z_up r 5 8 h18)
    (cut9_6_z_up r 5 1 h22)
    (cut9_5_z_up r 5 6 h20)
    (cut9_8_z_up r 5 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_6_9_up r 1 h21)
    (cut8_5_9_up r 6 h19)
    (cut8_9_z_up r 9 5 h24)

theorem seed26002 (r : Model) : Yes (asgn r) (seeds 26002) :=
  moveClause r 26002 (sparseMask 0x1fd0609069b06d0076f079e08fd096109810a2b31f732133217334934033541364536473707) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7247 r) rfl
  let h7 := neg h (eq7246 r) rfl
  let h8 := neg h (eq7116 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h12)
    (cut1_5_10_6s r h7)
    (cut1_9_10_5s r h8)
    (cut1_10_z_9s r 10 h13)
    (cut6_1_z_10s r 1 h11)
    (cut6_5_z_us r 1 6 h16)
    (cut6_9_z_us r 1 5 h14)
    (cut6_10_z_9s r 1 h9)
    (cut5_1_6_10s r h6)
    (cut5_6_z_us r 6 1 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_10_6_9s r h5)
    (cut9_1_z_10p r 5)
    (cut9_6_z_up r 5 1 h18)
    (cut9_5_z_up r 5 6 h17)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_6_z_up r 9 1)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)

theorem seed26003 (r : Model) : Yes (asgn r) (seeds 26003) :=
  moveClause r 26003 (sparseMask 0x29903110609069b0719076f097109c70a2b0a5f310b310d312131253215321932973299334d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h18)
    (cut1_5_z_6s r 2 h13)
    (cut1_10_z_5s r 2 h15)
    (cut1_2_z_10s r 2 h9)
    (cut6_1_z_us r 1 2 h20)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_2_z_10s r 1 h10)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h17)
    (cut5_10_6_us r 5 h7)
    (cut5_2_6_10s r h5)
    (cut10_1_z_up r 5 2)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)
    (cut10_2_z_up r 5 10)
    (cut2_1_10_us r 2 h8)
    (cut2_6_10_us r 1 h11)
    (cut2_5_10_6s r h6)
    (cut2_10_z_5s r 10 h14)

theorem seed26004 (r : Model) : Yes (asgn r) (seeds 26004) :=
  moveClause r 26004 (sparseMask 0x299041f0609069b0719076f097109c70a2b0ac3310b3121312531fb31ff323b32a332a5334d36c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_5_z_6s r 3 h14)
    (cut1_10_z_5s r 3 h15)
    (cut1_3_z_10s r 3 h12)
    (cut6_1_z_us r 1 3 h20)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_3_z_10s r 1 h8)
    (cut5_1_6_us r 3 h13)
    (cut5_6_z_us r 6 1 h17)
    (cut5_10_6_us r 5 h7)
    (cut5_3_6_10s r h5)
    (cut10_1_z_up r 5 3)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h11)
    (cut3_6_10_us r 1 h9)
    (cut3_5_10_6s r h6)
    (cut3_10_z_5s r 10 h10)

theorem seed26005 (r : Model) : Yes (asgn r) (seeds 26005) :=
  moveClause r 26005 (sparseMask 0x29905270609069b0719076f097109c70a2b0b25310b312131253203320732b732f732f9334d36ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_5_z_6s r 4 h14)
    (cut1_10_z_5s r 4 h15)
    (cut1_4_z_10s r 4 h12)
    (cut6_1_z_us r 1 4 h20)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_4_z_10s r 1 h8)
    (cut5_1_6_us r 4 h13)
    (cut5_6_z_us r 6 1 h17)
    (cut5_10_6_us r 5 h7)
    (cut5_4_6_10s r h5)
    (cut10_1_z_up r 5 4)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)
    (cut10_4_z_up r 5 10)
    (cut4_1_10_us r 4 h11)
    (cut4_6_10_us r 1 h9)
    (cut4_5_10_6s r h6)
    (cut4_10_z_5s r 10 h10)

theorem seed26006 (r : Model) : Yes (asgn r) (seeds 26006) :=
  moveClause r 26006 (sparseMask 0x1eb0609069b076f07c7097109c709cd0a2b3169316d321b321f334d3393340734093505360336053709) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq7086 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6713 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 1 6 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h16)
    (cut1_5_7_6s r h7)
    (cut1_10_7_5s r h8)
    (cut1_7_z_10s r 7 h14)
    (cut6_1_z_7s r 1 h15)
    (cut6_5_z_us r 1 6 h20)
    (cut6_10_z_us r 1 5 h18)
    (cut6_7_z_10s r 1 h10)
    (cut5_1_6_7s r h6)
    (cut5_6_z_us r 6 1 h19)
    (cut5_10_6_us r 5 h12)
    (cut5_7_6_10s r h5)
    (cut10_1_z_up r 5 7)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut7_1_10_us r 7 h13)
    (cut7_6_10_us r 1 h9)
    (cut7_5_10_us r 6 h11)
    (cut7_10_z_us r 10 5 h17)

theorem seed26007 (r : Model) : Yes (asgn r) (seeds 26007) :=
  moveClause r 26007 (sparseMask 0x1f702d4040d04c504ea0781079e07b5083d08560921096109690a2b0b1131df31e331eb3249325d325f32633633372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq7237 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 7 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h14)
    (cut1_7_9_6s r h7)
    (cut1_3_9_7s r h6)
    (cut1_9_z_us r 9 3 h17)
    (cut6_1_z_9s r 1 h13)
    (cut6_7_z_us r 1 6 h18)
    (cut6_3_z_7s r 1 h9)
    (cut6_9_z_us r 1 3 h16)
    (cut7_1_z_9s r 6 h12)
    (cut7_6_z_us r 6 1 h19)
    (cut7_3_z_us r 6 7 h20)
    (cut7_9_z_us r 6 3 h15)
    (cut3_1_7_9s r h5)
    (cut3_6_7_us r 1 h10)
    (cut3_7_z_6s r 7 h11)
    (cut3_9_7_us r 3 h8)
    (cut9_1_z_up r 3 9 h21)
    (cut9_6_z_up r 3 1 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut9_3_z_up r 3 7 h22)

theorem seed26008 (r : Model) : Yes (asgn r) (seeds 26008) :=
  moveClause r 26008 (sparseMask 0x1fd060f06af078107b5083d097109c709cd0a2b310b32133217321f334133513353335f3649374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7248 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 1 6 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h14)
    (cut1_7_10_6s r h7)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut6_1_z_10s r 1 h13)
    (cut6_7_z_us r 1 6 h18)
    (cut6_5_z_7s r 1 h9)
    (cut6_10_z_us r 1 5 h17)
    (cut7_1_z_10s r 6 h12)
    (cut7_6_z_us r 6 1 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_10_z_us r 6 5 h16)
    (cut5_1_7_10s r h5)
    (cut5_6_7_us r 1 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_10_7_us r 5 h8)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_7_z_up r 5 6)
    (cut10_5_z_up r 5 7)

theorem seed26009 (r : Model) : Yes (asgn r) (seeds 26009) :=
  moveClause r 26009 (sparseMask 0x29902af02c3041304d907190781079107b5083d084b086d08ef0a2b0ac3312d3175318f3193326132733275327933df36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq910 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h20)
    (cut1_7_z_6s r 3 h14)
    (cut1_8_z_7s r 3 h13)
    (cut1_3_z_8s r 3 h12)
    (cut6_1_z_us r 1 3 h24)
    (cut6_7_z_us r 1 6 h17)
    (cut6_8_z_7s r 1 h6)
    (cut6_3_z_8s r 1 h8)
    (cut7_1_z_us r 6 3 h23)
    (cut7_6_z_us r 6 1 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut7_3_z_8s r 6 h7)
    (cut8_1_z_us r 7 3 h22)
    (cut8_6_z_us r 7 1 h18)
    (cut8_7_z_us r 7 6 h16)
    (cut8_3_z_us r 7 8 h21)
    (cut3_1_8_us r 3 h11)
    (cut3_6_8_us r 1 h9)
    (cut3_7_8_6s r h5)
    (cut3_8_z_7s r 8 h10)

theorem seed26010 (r : Model) : Yes (asgn r) (seeds 26010) :=
  moveClause r 26010 (sparseMask 0x1df029902af02c3061506c10781079107b5083d084b086d08ef0a2b30e3319f31a3335733633365336b33df34eb350136fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7084 r) rfl
  let h7 := neg h (eq7073 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq962 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_7_5_6s r h7)
    (cut1_8_5_7s r h6)
    (cut1_5_z_8s r 5 h14)
    (cut6_1_z_us r 1 5 h24)
    (cut6_7_z_us r 1 6 h18)
    (cut6_8_z_7s r 1 h8)
    (cut6_5_z_8s r 1 h10)
    (cut7_1_z_us r 6 5 h23)
    (cut7_6_z_us r 6 1 h20)
    (cut7_8_z_us r 6 7 h16)
    (cut7_5_z_8s r 6 h9)
    (cut8_1_z_us r 7 5 h22)
    (cut8_6_z_us r 7 1 h19)
    (cut8_7_z_us r 7 6 h17)
    (cut8_5_z_us r 7 8 h21)
    (cut5_1_8_us r 5 h13)
    (cut5_6_8_us r 1 h11)
    (cut5_7_8_6s r h5)
    (cut5_8_z_7s r 8 h12)

theorem seed26011 (r : Model) : Yes (asgn r) (seeds 26011) :=
  moveClause r 26011 (sparseMask 0x1fd02c00781079107b5083d084b086d08ef097d09cc09d00a2b31c332133217321f33df33f536493753) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7248 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_7_10_6s r h6)
    (cut1_8_10_7s r h5)
    (cut1_10_z_8s r 10 h12)
    (cut6_1_z_10s r 1 h10)
    (cut6_7_z_us r 1 6 h15)
    (cut6_8_z_7s r 1 h8)
    (cut6_10_z_8s r 1 h7)
    (cut7_1_z_10s r 6 h9)
    (cut7_6_z_us r 6 1 h17)
    (cut7_8_z_us r 6 7 h13)
    (cut7_10_z_8p r 6 h19)
    (cut8_1_z_10p r 7 h18)
    (cut8_6_z_us r 7 1 h16)
    (cut8_7_z_us r 7 6 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)

theorem seed26012 (r : Model) : Yes (asgn r) (seeds 26012) :=
  moveClause r 26012 (sparseMask 0x1f102c202d407810790079e07b5083d084a0856087308ee08f609050969096e0a2b31a731ab31b331ef33e333ff361d3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq7226 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h12)
    (cut1_7_8_6s r h6)
    (cut1_9_8_7s r h5)
    (cut1_8_z_9s r 8 h9)
    (cut6_1_z_8s r 1 h11)
    (cut6_7_z_us r 1 6 h14)
    (cut6_9_z_7s r 1 h8)
    (cut6_8_z_9s r 1 h7)
    (cut7_1_z_8s r 6 h10)
    (cut7_6_z_us r 6 1 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_8_z_9p r 6 h22)
    (cut9_1_z_up r 7 8 h17)
    (cut9_6_z_up r 7 1 h19)
    (cut9_7_z_up r 7 6 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_6_9_up r 1 h18)
    (cut8_7_9_up r 6 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed26013 (r : Model) : Yes (asgn r) (seeds 26013) :=
  moveClause r 26013 (sparseMask 0x29902af03110719078107b5083d097909cd0a2b0a5f312d3189318b3215321932213297329933e73691) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h18)
    (cut1_7_z_6s r 2 h14)
    (cut1_10_z_7s r 2 h13)
    (cut1_2_z_10s r 2 h8)
    (cut6_1_z_us r 1 2 h20)
    (cut6_7_z_us r 1 6 h16)
    (cut6_10_z_7s r 1 h6)
    (cut6_2_z_10s r 1 h10)
    (cut7_1_z_us r 6 2 h19)
    (cut7_6_z_us r 6 1 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_2_z_10s r 6 h9)
    (cut10_1_z_up r 7 2)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)
    (cut10_2_z_up r 7 10)
    (cut2_1_10_us r 2 h7)
    (cut2_6_10_us r 1 h11)
    (cut2_7_10_6s r h5)
    (cut2_10_z_7s r 10 h12)

theorem seed26014 (r : Model) : Yes (asgn r) (seeds 26014) :=
  moveClause r 26014 (sparseMask 0x29902af041f0719078107b5083d097909cd0a2b0ac3312d318931fb31ff326532a332a532a933e736c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_7_z_6s r 3 h14)
    (cut1_10_z_7s r 3 h13)
    (cut1_3_z_10s r 3 h12)
    (cut6_1_z_us r 1 3 h20)
    (cut6_7_z_us r 1 6 h16)
    (cut6_10_z_7s r 1 h6)
    (cut6_3_z_10s r 1 h8)
    (cut7_1_z_us r 6 3 h19)
    (cut7_6_z_us r 6 1 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_3_z_10s r 6 h7)
    (cut10_1_z_up r 7 3)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)
    (cut10_3_z_up r 7 10)
    (cut3_1_10_us r 3 h11)
    (cut3_6_10_us r 1 h9)
    (cut3_7_10_6s r h5)
    (cut3_10_z_7s r 10 h10)

theorem seed26015 (r : Model) : Yes (asgn r) (seeds 26015) :=
  moveClause r 26015 (sparseMask 0x29902af05270719078107b5083d097909cd0a2b0b25312d31893203320732d132f732f932fd33e736f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_7_z_6s r 4 h14)
    (cut1_10_z_7s r 4 h13)
    (cut1_4_z_10s r 4 h12)
    (cut6_1_z_us r 1 4 h20)
    (cut6_7_z_us r 1 6 h16)
    (cut6_10_z_7s r 1 h6)
    (cut6_4_z_10s r 1 h8)
    (cut7_1_z_us r 6 4 h19)
    (cut7_6_z_us r 6 1 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_4_z_10s r 6 h7)
    (cut10_1_z_up r 7 4)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)
    (cut10_4_z_up r 7 10)
    (cut4_1_10_us r 4 h11)
    (cut4_6_10_us r 1 h9)
    (cut4_7_10_6s r h5)
    (cut4_10_z_7s r 10 h10)

theorem seed26016 (r : Model) : Yes (asgn r) (seeds 26016) :=
  moveClause r 26016 (sparseMask 0x1df029902af0621078107b5083d097909cd0a2b30e3320b320f335f338b338d339333e734eb35053709) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7086 r) rfl
  let h7 := neg h (eq7073 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6707 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h15)
    (cut1_7_5_6s r h7)
    (cut1_10_5_7s r h6)
    (cut1_5_z_10s r 5 h14)
    (cut6_1_z_us r 1 5 h20)
    (cut6_7_z_us r 1 6 h17)
    (cut6_10_z_7s r 1 h8)
    (cut6_5_z_10s r 1 h10)
    (cut7_1_z_us r 6 5 h19)
    (cut7_6_z_us r 6 1 h18)
    (cut7_10_z_us r 6 7 h16)
    (cut7_5_z_10s r 6 h9)
    (cut10_1_z_up r 7 5)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)
    (cut10_5_z_up r 7 10)
    (cut5_1_10_us r 5 h13)
    (cut5_6_10_us r 1 h11)
    (cut5_7_10_6s r h5)
    (cut5_10_z_7s r 10 h12)

theorem seed26017 (r : Model) : Yes (asgn r) (seeds 26017) :=
  moveClause r 26017 (sparseMask 0x1f102c00781078e07b5083d0848087908ec097909cd09d00a2b31a731ab31b3322333e7340d361d3725) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7226 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h12)
    (cut1_7_8_6s r h6)
    (cut1_10_8_7s r h5)
    (cut1_8_z_10s r 8 h9)
    (cut6_1_z_8s r 1 h11)
    (cut6_7_z_us r 1 6 h14)
    (cut6_10_z_7s r 1 h8)
    (cut6_8_z_10s r 1 h7)
    (cut7_1_z_8s r 6 h10)
    (cut7_6_z_us r 6 1 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_8_z_10p r 6 h19)
    (cut10_1_z_up r 7 8)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h16)
    (cut8_6_10_up r 1 h17)
    (cut8_7_10_up r 6 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed26018 (r : Model) : Yes (asgn r) (seeds 26018) :=
  moveClause r 26018 (sparseMask 0x1fd02c0030503d10791086908e3099109c709d00a2b0ab3313931a931ad31c532133217364b38173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7249 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 8 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h9)
    (cut1_8_10_6s r h7)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut6_1_z_10s r 1 h8)
    (cut6_8_z_us r 1 6 h16)
    (cut6_2_z_8s r 1 h11)
    (cut6_10_z_us r 1 2 h14)
    (cut8_1_z_10p r 6 h19)
    (cut8_6_z_us r 6 1 h17)
    (cut8_2_z_us r 6 8 h18)
    (cut8_10_z_up r 6 2 h20)
    (cut2_1_8_10s r h5)
    (cut2_6_8_us r 1 h12)
    (cut2_8_z_6s r 8 h13)
    (cut2_10_8_us r 2 h10)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut10_8_z_up r 2 6)
    (cut10_2_z_up r 2 8)

theorem seed26019 (r : Model) : Yes (asgn r) (seeds 26019) :=
  moveClause r 26019 (sparseMask 0x1eb02af02c3041304d90781079107df083d084b086908e308ef0a2b0b033169316d324b3273327532773279360737133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq7215 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 6 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h14)
    (cut1_8_7_6s r h7)
    (cut1_3_7_8s r h6)
    (cut1_7_z_us r 7 3 h19)
    (cut6_1_z_7s r 1 h13)
    (cut6_8_z_us r 1 6 h16)
    (cut6_3_z_8s r 1 h10)
    (cut6_7_z_us r 1 3 h18)
    (cut8_1_z_us r 6 7 h23)
    (cut8_6_z_us r 6 1 h20)
    (cut8_3_z_us r 6 8 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut3_1_8_7s r h5)
    (cut3_6_8_us r 1 h11)
    (cut3_8_z_6s r 8 h12)
    (cut3_7_8_us r 3 h9)
    (cut7_1_z_us r 3 7 h24)
    (cut7_6_z_us r 3 1 h21)
    (cut7_8_z_us r 3 6 h15)
    (cut7_3_z_8s r 3 h8)

theorem seed26020 (r : Model) : Yes (asgn r) (seeds 26020) :=
  moveClause r 26020 (sparseMask 0x1eb02af02c3061506c10781079107b1083d084b086908e308ef0a2b30ed3169316d3345336333653369336b3607371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7215 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 6 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h14)
    (cut1_8_7_6s r h7)
    (cut1_5_7_8s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut6_1_z_7s r 1 h13)
    (cut6_8_z_us r 1 6 h17)
    (cut6_5_z_8s r 1 h10)
    (cut6_7_z_us r 1 5 h19)
    (cut8_1_z_us r 6 7 h23)
    (cut8_6_z_us r 6 1 h20)
    (cut8_5_z_us r 6 8 h22)
    (cut8_7_z_us r 6 5 h18)
    (cut5_1_8_7s r h5)
    (cut5_6_8_us r 1 h11)
    (cut5_8_z_6s r 8 h12)
    (cut5_7_8_us r 5 h9)
    (cut7_1_z_us r 5 7 h24)
    (cut7_6_z_us r 5 1 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut7_5_z_8s r 5 h8)

theorem seed26021 (r : Model) : Yes (asgn r) (seeds 26021) :=
  moveClause r 26021 (sparseMask 0x1fd02c0061506c10791086908e3097109c709d00a2b310b321332173345336333653373364b38233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7249 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_8_10_6s r h7)
    (cut1_5_10_8s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut6_1_z_10s r 1 h12)
    (cut6_8_z_us r 1 6 h16)
    (cut6_5_z_8s r 1 h9)
    (cut6_10_z_us r 1 5 h15)
    (cut8_1_z_10p r 6 h19)
    (cut8_6_z_us r 6 1 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_10_z_up r 6 5 h20)
    (cut5_1_8_10s r h5)
    (cut5_6_8_us r 1 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed26022 (r : Model) : Yes (asgn r) (seeds 26022) :=
  moveClause r 26022 (sparseMask 0x29902c302ff03d10719079107bb084b086908e308ef0a2b0a5f3137316b316f31af31b131b331b53251325333eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq385 r) rfl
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
  fiveTest r.q 1 6 8 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h21)
    (cut1_8_z_6s r 2 h16)
    (cut1_7_z_8s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut6_1_z_us r 1 2 h24)
    (cut6_8_z_us r 1 6 h18)
    (cut6_7_z_8s r 1 h7)
    (cut6_2_z_7s r 1 h14)
    (cut8_1_z_us r 6 2 h23)
    (cut8_6_z_us r 6 1 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h22)
    (cut7_1_8_us r 2 h11)
    (cut7_6_8_us r 1 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_2_8_us r 7 h10)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h15)
    (cut2_8_7_6s r h5)
    (cut2_7_z_8s r 7 h12)

theorem seed26023 (r : Model) : Yes (asgn r) (seeds 26023) :=
  moveClause r 26023 (sparseMask 0x29902c3040d04d90719079107bb084b086908e308ef0a2b0ac331373151315531af31b3325d325f3277327933eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7291 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq910 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h21)
    (cut1_8_z_6s r 3 h16)
    (cut1_7_z_8s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut6_1_z_us r 1 3 h24)
    (cut6_8_z_us r 1 6 h18)
    (cut6_7_z_8s r 1 h7)
    (cut6_3_z_7s r 1 h10)
    (cut8_1_z_us r 6 3 h23)
    (cut8_6_z_us r 6 1 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_3_z_us r 6 7 h22)
    (cut7_1_8_us r 3 h12)
    (cut7_6_8_us r 1 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_3_8_us r 7 h8)
    (cut3_1_7_us r 3 h14)
    (cut3_6_7_us r 1 h11)
    (cut3_8_7_6s r h5)
    (cut3_7_z_8s r 7 h9)

theorem seed26024 (r : Model) : Yes (asgn r) (seeds 26024) :=
  moveClause r 26024 (sparseMask 0x1df029902c3060f06c1079107bb084b086908e308ef0a2b30e33161316531b3335133533369336b33eb33ed34ed351536f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7094 r) rfl
  let h7 := neg h (eq7074 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6557 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h17)
    (cut1_8_5_6s r h7)
    (cut1_7_5_8s r h6)
    (cut1_5_z_7s r 5 h16)
    (cut6_1_z_us r 1 5 h24)
    (cut6_8_z_us r 1 6 h19)
    (cut6_7_z_8s r 1 h9)
    (cut6_5_z_7s r 1 h12)
    (cut8_1_z_us r 6 5 h23)
    (cut8_6_z_us r 6 1 h21)
    (cut8_7_z_us r 6 8 h20)
    (cut8_5_z_us r 6 7 h22)
    (cut7_1_8_us r 5 h14)
    (cut7_6_8_us r 1 h8)
    (cut7_8_z_us r 8 6 h18)
    (cut7_5_8_us r 7 h10)
    (cut5_1_7_us r 5 h15)
    (cut5_6_7_us r 1 h13)
    (cut5_8_7_6s r h5)
    (cut5_7_z_8s r 7 h11)

theorem seed26025 (r : Model) : Yes (asgn r) (seeds 26025) :=
  moveClause r 26025 (sparseMask 0x1f702ae02c202d40791079e07bb084b0856086908e308ef08f609050968096e0a2b317f31df31e333e333eb33ed36353813) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7238 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h11)
    (cut1_8_9_6s r h6)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut6_1_z_9s r 1 h10)
    (cut6_8_z_us r 1 6 h14)
    (cut6_7_z_8s r 1 h8)
    (cut6_9_z_7s r 1 h9)
    (cut8_1_z_9p r 6 h18)
    (cut8_6_z_us r 6 1 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut7_1_8_9p r h17)
    (cut7_6_8_us r 1 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_1_z_up r 7 9 h19)
    (cut9_6_z_up r 7 1 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed26026 (r : Model) : Yes (asgn r) (seeds 26026) :=
  moveClause r 26026 (sparseMask 0x1fd02ac02c0079107bb084b086908e308ef097909cc09d00a2b31893213321733e733eb33ed364b382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7249 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_8_10_6s r h6)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut6_1_z_10s r 1 h10)
    (cut6_8_z_us r 1 6 h14)
    (cut6_7_z_8s r 1 h8)
    (cut6_10_z_7s r 1 h9)
    (cut8_1_z_10p r 6 h18)
    (cut8_6_z_us r 6 1 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut7_1_8_10p r h17)
    (cut7_6_8_us r 1 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)

theorem seed26027 (r : Model) : Yes (asgn r) (seeds 26027) :=
  moveClause r 26027 (sparseMask 0x29902c302d4041904d804ea07190791079e086908e308f60909096e0a2b0ac3313731bb31c731cb327b328b328d33f136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq334 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h16)
    (cut1_8_z_6s r 3 h13)
    (cut1_9_z_8s r 3 h12)
    (cut1_3_z_9s r 3 h11)
    (cut6_1_z_us r 1 3 h18)
    (cut6_8_z_us r 1 6 h14)
    (cut6_9_z_8s r 1 h6)
    (cut6_3_z_9s r 1 h7)
    (cut8_1_z_us r 6 3 h17)
    (cut8_6_z_us r 6 1 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_3_z_9p r 6 h20)
    (cut9_1_z_up r 8 3 h19)
    (cut9_6_z_up r 8 1 h22)
    (cut9_8_z_up r 8 6 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_1_9_us r 3 h10)
    (cut3_6_9_us r 1 h8)
    (cut3_8_9_6s r h5)
    (cut3_9_z_8s r 9 h9)

theorem seed26028 (r : Model) : Yes (asgn r) (seeds 26028) :=
  moveClause r 26028 (sparseMask 0x1eb02c302d40791079e07c1084a0856086908e308ee08f609090968096e0a2b3169316d31e731eb33f133f933fb36073723) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq7215 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h13)
    (cut1_8_7_6s r h6)
    (cut1_9_7_8s r h5)
    (cut1_7_z_9s r 7 h11)
    (cut6_1_z_7s r 1 h12)
    (cut6_8_z_us r 1 6 h14)
    (cut6_9_z_8s r 1 h9)
    (cut6_7_z_9s r 1 h8)
    (cut8_1_z_us r 6 7 h16)
    (cut8_6_z_us r 6 1 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_7_z_9p r 6 h19)
    (cut9_1_z_up r 8 7 h17)
    (cut9_6_z_up r 8 1 h18)
    (cut9_8_z_up r 8 6 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_1_9_us r 7 h10)
    (cut7_6_9_us r 1 h7)
    (cut7_8_9_up r 6 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed26029 (r : Model) : Yes (asgn r) (seeds 26029) :=
  moveClause r 26029 (sparseMask 0x1fd02c00791079e086908e308f60909096e09810a2b31f73213321733f13403364b382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7249 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h10)
    (cut1_8_10_6s r h6)
    (cut1_9_10_8s r h5)
    (cut1_10_z_9s r 10 h11)
    (cut6_1_z_10s r 1 h9)
    (cut6_8_z_us r 1 6 h12)
    (cut6_9_z_8s r 1 h8)
    (cut6_10_z_9s r 1 h7)
    (cut8_1_z_10p r 6 h14)
    (cut8_6_z_us r 6 1 h13)
    (cut8_9_z_up r 6 8 h17)
    (cut8_10_z_9p r 6)
    (cut9_1_z_10p r 8)
    (cut9_6_z_up r 8 1 h15)
    (cut9_8_z_up r 8 6 h16)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_6_z_up r 9 1)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)

theorem seed26030 (r : Model) : Yes (asgn r) (seeds 26030) :=
  moveClause r 26030 (sparseMask 0x29902c3052705d807190791086908e3097d09d00a2b0b25313731c33203320732e132f732f933f536f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq334 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h16)
    (cut1_8_z_6s r 4 h13)
    (cut1_10_z_8s r 4 h12)
    (cut1_4_z_10s r 4 h11)
    (cut6_1_z_us r 1 4 h18)
    (cut6_8_z_us r 1 6 h14)
    (cut6_10_z_8s r 1 h6)
    (cut6_4_z_10s r 1 h7)
    (cut8_1_z_us r 6 4 h17)
    (cut8_6_z_us r 6 1 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_4_z_10p r 6 h19)
    (cut10_1_z_up r 8 4)
    (cut10_6_z_up r 8 1)
    (cut10_8_z_up r 8 6)
    (cut10_4_z_up r 8 10)
    (cut4_1_10_us r 4 h10)
    (cut4_6_10_us r 1 h8)
    (cut4_8_10_6s r h5)
    (cut4_10_z_8s r 10 h9)

theorem seed26031 (r : Model) : Yes (asgn r) (seeds 26031) :=
  moveClause r 26031 (sparseMask 0x1eb02c3079107c70848086908e308ec097d09cc09d00a2b3169316d321b321f33f53407340936073725) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7215 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_7_us r 1 h13)
    (cut1_8_7_6s r h6)
    (cut1_10_7_8s r h5)
    (cut1_7_z_10s r 7 h11)
    (cut6_1_z_7s r 1 h12)
    (cut6_8_z_us r 1 6 h14)
    (cut6_10_z_8s r 1 h9)
    (cut6_7_z_10s r 1 h8)
    (cut8_1_z_us r 6 7 h16)
    (cut8_6_z_us r 6 1 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_7_z_10p r 6 h17)
    (cut10_1_z_up r 8 7)
    (cut10_6_z_up r 8 1)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut7_1_10_us r 7 h10)
    (cut7_6_10_us r 1 h7)
    (cut7_8_10_up r 6 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed26032 (r : Model) : Yes (asgn r) (seeds 26032) :=
  moveClause r 26032 (sparseMask 0x267029902d4030b03e2054705b105ec0719075b079e090109610a2b0a7d0b253141314331d131d531e131e5327f328132c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6796 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_z_us r 4 1 h16)
    (cut1_9_z_6s r 4 h13)
    (cut1_2_z_9s r 4 h7)
    (cut1_4_z_us r 4 2 h18)
    (cut6_1_z_us r 1 4 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut6_2_z_9s r 1 h8)
    (cut6_4_z_us r 1 2 h17)
    (cut9_1_z_up r 6 4 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_2_z_up r 6 9 h22)
    (cut9_4_z_up r 6 2 h23)
    (cut2_1_9_us r 4 h6)
    (cut2_6_9_us r 1 h9)
    (cut2_9_z_6s r 9 h12)
    (cut2_4_9_us r 2 h11)
    (cut4_1_z_us r 2 4 h20)
    (cut4_6_z_us r 2 1 h15)
    (cut4_9_z_6s r 2 h5)
    (cut4_2_z_9s r 2 h10)

theorem seed26033 (r : Model) : Yes (asgn r) (seeds 26033) :=
  moveClause r 26033 (sparseMask 0x223029902d4033103a703e2041904ea0719072f079e090109610a2b0a5f0ad13141314331c731c931cb31cd324d328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h16)
    (cut1_9_z_6s r 2 h13)
    (cut1_3_z_9s r 2 h11)
    (cut1_2_z_us r 2 3 h18)
    (cut6_1_z_us r 1 2 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut6_3_z_9s r 1 h5)
    (cut6_2_z_us r 1 3 h17)
    (cut9_1_z_up r 6 2 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_3_z_up r 6 9 h23)
    (cut9_2_z_up r 6 3 h22)
    (cut3_1_9_us r 2 h9)
    (cut3_6_9_us r 1 h6)
    (cut3_9_z_6s r 9 h7)
    (cut3_2_9_us r 3 h8)
    (cut2_1_z_us r 3 2 h20)
    (cut2_6_z_us r 3 1 h15)
    (cut2_9_z_6s r 3 h12)
    (cut2_3_z_9s r 3 h10)

theorem seed26034 (r : Model) : Yes (asgn r) (seeds 26034) :=
  moveClause r 26034 (sparseMask 0x1df0281029902d4041904ea063d069b06d0076f079e090109610a2b0aed30e3324d32873289328b328d334934ef351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq7075 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_5_us r 1 h14)
    (cut1_9_5_6s r h7)
    (cut1_3_5_9s r h6)
    (cut1_5_z_us r 5 3 h18)
    (cut6_1_z_us r 1 5 h19)
    (cut6_9_z_us r 1 6 h15)
    (cut6_3_z_9s r 1 h9)
    (cut6_5_z_us r 1 3 h17)
    (cut9_1_z_up r 6 5 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_3_z_up r 6 9 h22)
    (cut9_5_z_up r 6 3 h23)
    (cut3_1_9_5s r h5)
    (cut3_6_9_us r 1 h10)
    (cut3_9_z_6s r 9 h13)
    (cut3_5_9_us r 3 h12)
    (cut5_1_z_us r 3 5 h20)
    (cut5_6_z_us r 3 1 h16)
    (cut5_9_z_6s r 3 h8)
    (cut5_3_z_9s r 3 h11)

theorem seed26035 (r : Model) : Yes (asgn r) (seeds 26035) :=
  moveClause r 26035 (sparseMask 0x1fd041904ea079e09010961099109c70a2b0b1532133217324d328b328d3295364d38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7250 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_9_10_6s r h7)
    (cut1_3_10_9s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut6_1_z_10s r 1 h12)
    (cut6_9_z_us r 1 6 h16)
    (cut6_3_z_9s r 1 h9)
    (cut6_10_z_us r 1 3 h14)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h18)
    (cut9_3_z_up r 6 9 h17)
    (cut9_10_z_up r 6 3)
    (cut3_1_9_10s r h5)
    (cut3_6_9_us r 1 h10)
    (cut3_9_z_6s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_1_z_up r 3 10)
    (cut10_6_z_up r 3 1)
    (cut10_9_z_up r 3 6)
    (cut10_3_z_up r 3 9)

theorem seed26036 (r : Model) : Yes (asgn r) (seeds 26036) :=
  moveClause r 26036 (sparseMask 0x223029902d4033103a703e2052105ec0719072f079e090109610a2b0a5f0b333141314331cf31d131d331d532c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h16)
    (cut1_9_z_6s r 2 h13)
    (cut1_4_z_9s r 2 h11)
    (cut1_2_z_us r 2 4 h18)
    (cut6_1_z_us r 1 2 h19)
    (cut6_9_z_us r 1 6 h14)
    (cut6_4_z_9s r 1 h5)
    (cut6_2_z_us r 1 4 h17)
    (cut9_1_z_up r 6 2 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut9_2_z_up r 6 4 h22)
    (cut4_1_9_us r 2 h9)
    (cut4_6_9_us r 1 h6)
    (cut4_9_z_6s r 9 h7)
    (cut4_2_9_us r 4 h8)
    (cut2_1_z_us r 4 2 h20)
    (cut2_6_z_us r 4 1 h15)
    (cut2_9_z_6s r 4 h12)
    (cut2_4_z_9s r 4 h10)

theorem seed26037 (r : Model) : Yes (asgn r) (seeds 26037) :=
  moveClause r 26037 (sparseMask 0x1df0281029902d4052105ec063d069b06d0076f079e090109610a2b0b4d30e332c132e332e532e732e9334934ef35233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq7075 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_5_us r 1 h14)
    (cut1_9_5_6s r h7)
    (cut1_4_5_9s r h6)
    (cut1_5_z_us r 5 4 h18)
    (cut6_1_z_us r 1 5 h19)
    (cut6_9_z_us r 1 6 h15)
    (cut6_4_z_9s r 1 h9)
    (cut6_5_z_us r 1 4 h17)
    (cut9_1_z_up r 6 5 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_4_z_up r 6 9 h22)
    (cut9_5_z_up r 6 4 h23)
    (cut4_1_9_5s r h5)
    (cut4_6_9_us r 1 h10)
    (cut4_9_z_6s r 9 h13)
    (cut4_5_9_us r 4 h12)
    (cut5_1_z_us r 4 5 h20)
    (cut5_6_z_us r 4 1 h16)
    (cut5_9_z_6s r 4 h8)
    (cut5_4_z_9s r 4 h11)

theorem seed26038 (r : Model) : Yes (asgn r) (seeds 26038) :=
  moveClause r 26038 (sparseMask 0x1eb02af02d4052105ec0781079e07df083d08560901096109690a2b0b633169316d32c132e732e932eb32ed3609372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq7216 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h14)
    (cut1_9_7_6s r h7)
    (cut1_4_7_9s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut6_1_z_7s r 1 h13)
    (cut6_9_z_us r 1 6 h16)
    (cut6_4_z_9s r 1 h10)
    (cut6_7_z_us r 1 4 h17)
    (cut9_1_z_up r 6 7 h21)
    (cut9_6_z_up r 6 1 h23)
    (cut9_4_z_up r 6 9 h22)
    (cut9_7_z_up r 6 4 h24)
    (cut4_1_9_7s r h5)
    (cut4_6_9_us r 1 h11)
    (cut4_9_z_6s r 9 h12)
    (cut4_7_9_us r 4 h9)
    (cut7_1_z_us r 4 7 h20)
    (cut7_6_z_us r 4 1 h19)
    (cut7_9_z_us r 4 6 h15)
    (cut7_4_z_9s r 4 h8)

theorem seed26039 (r : Model) : Yes (asgn r) (seeds 26039) :=
  moveClause r 26039 (sparseMask 0x1fd052105ec079e09010961099109c70a2b0b753213321732c132e732e932f1364d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7250 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h13)
    (cut1_9_10_6s r h7)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h15)
    (cut6_1_z_10s r 1 h12)
    (cut6_9_z_us r 1 6 h16)
    (cut6_4_z_9s r 1 h9)
    (cut6_10_z_us r 1 4 h14)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h18)
    (cut9_4_z_up r 6 9 h17)
    (cut9_10_z_up r 6 4)
    (cut4_1_9_10s r h5)
    (cut4_6_9_us r 1 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_1_z_up r 4 10)
    (cut10_6_z_up r 4 1)
    (cut10_9_z_up r 4 6)
    (cut10_4_z_up r 4 9)

theorem seed26040 (r : Model) : Yes (asgn r) (seeds 26040) :=
  moveClause r 26040 (sparseMask 0x29902d402f303a703e2061b06d00719079e090109610a2b0a5f30e5314131d731d931db31dd322b322d334933773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6558 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h18)
    (cut1_9_z_6s r 2 h15)
    (cut1_5_z_9s r 2 h14)
    (cut1_2_z_5s r 2 h10)
    (cut6_1_z_us r 1 2 h20)
    (cut6_9_z_us r 1 6 h17)
    (cut6_5_z_9s r 1 h6)
    (cut6_2_z_us r 1 5 h19)
    (cut9_1_z_up r 6 2 h21)
    (cut9_6_z_up r 6 1 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut9_2_z_up r 6 5 h22)
    (cut5_1_9_us r 2 h12)
    (cut5_6_9_us r 1 h7)
    (cut5_9_z_6s r 9 h8)
    (cut5_2_9_us r 5 h11)
    (cut2_1_5_us r 2 h9)
    (cut2_6_5_us r 1 h16)
    (cut2_9_5_6s r h5)
    (cut2_5_z_9s r 5 h13)

theorem seed26041 (r : Model) : Yes (asgn r) (seeds 26041) :=
  moveClause r 26041 (sparseMask 0x29902d402ff03e20719079e07c108560901096109690a2b0a5f3141316b316f31e731e931eb31ed3251325333f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6604 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 6 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h19)
    (cut1_9_z_6s r 2 h16)
    (cut1_7_z_9s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut6_1_z_us r 1 2 h20)
    (cut6_9_z_us r 1 6 h18)
    (cut6_7_z_9s r 1 h7)
    (cut6_2_z_7s r 1 h14)
    (cut9_1_z_up r 6 2 h21)
    (cut9_6_z_up r 6 1 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_2_z_up r 6 7 h22)
    (cut7_1_9_us r 2 h11)
    (cut7_6_9_us r 1 h6)
    (cut7_9_z_us r 9 6 h17)
    (cut7_2_9_us r 7 h10)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h15)
    (cut2_9_7_6s r h5)
    (cut2_7_z_9s r 7 h12)

theorem seed26042 (r : Model) : Yes (asgn r) (seeds 26042) :=
  moveClause r 26042 (sparseMask 0x1fd02aa079e07c10856090109610969097909ca0a2b31893213321733e733f933fb364d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7250 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 6 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h11)
    (cut1_9_10_6s r h6)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut6_1_z_10s r 1 h10)
    (cut6_9_z_us r 1 6 h14)
    (cut6_7_z_9s r 1 h8)
    (cut6_10_z_7s r 1 h9)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut7_1_9_10p r h15)
    (cut7_6_9_us r 1 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed26043 (r : Model) : Yes (asgn r) (seeds 26043) :=
  moveClause r 26043 (sparseMask 0x29902c202d4051b05da05ec07190790079e087308f609010961096e0a2b0b2531413197319b31ef32d732d932ef33ff36df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7323 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h15)
    (cut1_9_z_6s r 4 h13)
    (cut1_8_z_9s r 4 h10)
    (cut1_4_z_8s r 4 h12)
    (cut6_1_z_us r 1 4 h16)
    (cut6_9_z_us r 1 6 h14)
    (cut6_8_z_9s r 1 h6)
    (cut6_4_z_8s r 1 h8)
    (cut9_1_z_up r 6 4 h18)
    (cut9_6_z_up r 6 1 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut9_4_z_up r 6 8 h20)
    (cut8_1_9_up r 4 h17)
    (cut8_6_9_up r 1 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut8_4_9_up r 8 h19)
    (cut4_1_8_us r 4 h11)
    (cut4_6_8_us r 1 h9)
    (cut4_9_8_6s r h5)
    (cut4_8_z_9s r 8 h7)

theorem seed26044 (r : Model) : Yes (asgn r) (seeds 26044) :=
  moveClause r 26044 (sparseMask 0x1fd0790079e087308f609010961096e097d0a2b31c33213321733f533ff364d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7250 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 6 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_10_us r 1 h10)
    (cut1_9_10_6s r h6)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut6_1_z_10s r 1 h9)
    (cut6_9_z_us r 1 6 h12)
    (cut6_8_z_9s r 1 h7)
    (cut6_10_z_8s r 1 h8)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h14)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut8_1_9_10p r )
    (cut8_6_9_up r 1 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)

theorem seed26045 (r : Model) : Yes (asgn r) (seeds 26045) :=
  moveClause r 26045 (sparseMask 0x29902d403110719079e0901096109810a2b0a5f314131f731f9321532193297329934033695) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h15)
    (cut1_9_z_6s r 2 h13)
    (cut1_10_z_9s r 2 h12)
    (cut1_2_z_10s r 2 h8)
    (cut6_1_z_us r 1 2 h16)
    (cut6_9_z_us r 1 6 h14)
    (cut6_10_z_9s r 1 h6)
    (cut6_2_z_10s r 1 h9)
    (cut9_1_z_up r 6 2 h17)
    (cut9_6_z_up r 6 1 h18)
    (cut9_10_z_up r 6 9)
    (cut9_2_z_10p r 6)
    (cut10_1_z_up r 9 2)
    (cut10_6_z_up r 9 1)
    (cut10_9_z_up r 9 6)
    (cut10_2_z_up r 9 10)
    (cut2_1_10_us r 2 h7)
    (cut2_6_10_us r 1 h10)
    (cut2_9_10_6s r h5)
    (cut2_10_z_9s r 10 h11)

theorem seed26046 (r : Model) : Yes (asgn r) (seeds 26046) :=
  moveClause r 26046 (sparseMask 0x29902d405270719079e0901096109810a2b0b25314131f73203320732f132f732f9340336f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h15)
    (cut1_9_z_6s r 4 h13)
    (cut1_10_z_9s r 4 h12)
    (cut1_4_z_10s r 4 h11)
    (cut6_1_z_us r 1 4 h16)
    (cut6_9_z_us r 1 6 h14)
    (cut6_10_z_9s r 1 h6)
    (cut6_4_z_10s r 1 h7)
    (cut9_1_z_up r 6 4 h17)
    (cut9_6_z_up r 6 1 h18)
    (cut9_10_z_up r 6 9)
    (cut9_4_z_10p r 6)
    (cut10_1_z_up r 9 4)
    (cut10_6_z_up r 9 1)
    (cut10_9_z_up r 9 6)
    (cut10_4_z_up r 9 10)
    (cut4_1_10_us r 4 h10)
    (cut4_6_10_us r 1 h8)
    (cut4_9_10_6s r h5)
    (cut4_10_z_9s r 10 h9)

theorem seed26047 (r : Model) : Yes (asgn r) (seeds 26047) :=
  moveClause r 26047 (sparseMask 0x1f102c002d4078e079e08790901096109810a2b31a731ab32233403340d361f3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq7227 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_8_us r 1 h11)
    (cut1_9_8_6s r h6)
    (cut1_10_8_9s r h5)
    (cut1_8_z_10s r 8 h9)
    (cut6_1_z_8s r 1 h10)
    (cut6_9_z_us r 1 6 h12)
    (cut6_10_z_9s r 1 h8)
    (cut6_8_z_10s r 1 h7)
    (cut9_1_z_up r 6 8 h14)
    (cut9_6_z_up r 6 1 h16)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut10_1_z_up r 9 8)
    (cut10_6_z_up r 9 1)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h13)
    (cut8_6_10_up r 1 h15)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)

theorem seed26048 (r : Model) : Yes (asgn r) (seeds 26048) :=
  moveClause r 26048 (sparseMask 0x24502990311043f04af07190745097509c70a2b0a6d0ac3314b314d31fd320132153219324f32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 6 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_z_us r 3 1 h16)
    (cut1_10_z_6s r 3 h13)
    (cut1_2_z_10s r 3 h6)
    (cut1_3_z_us r 3 2 h18)
    (cut6_1_z_us r 1 3 h19)
    (cut6_10_z_us r 1 6 h14)
    (cut6_2_z_10s r 1 h8)
    (cut6_3_z_us r 1 2 h17)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut2_1_10_us r 3 h5)
    (cut2_6_10_us r 1 h9)
    (cut2_10_z_6s r 10 h12)
    (cut2_3_10_us r 2 h11)
    (cut3_1_z_us r 2 3 h20)
    (cut3_6_z_us r 2 1 h15)
    (cut3_10_z_6s r 2 h7)
    (cut3_2_z_10s r 2 h10)

theorem seed26049 (r : Model) : Yes (asgn r) (seeds 26049) :=
  moveClause r 26049 (sparseMask 0x1df02810299041f063d069b076f097509c70a2b0aed30e3324f329f32a132a332a5334d34f135333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq7076 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 6 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_5_us r 1 h14)
    (cut1_10_5_6s r h7)
    (cut1_3_5_10s r h6)
    (cut1_5_z_us r 5 3 h18)
    (cut6_1_z_us r 1 5 h19)
    (cut6_10_z_us r 1 6 h15)
    (cut6_3_z_10s r 1 h9)
    (cut6_5_z_us r 1 3 h17)
    (cut10_1_z_up r 6 5)
    (cut10_6_z_up r 6 1)
    (cut10_3_z_up r 6 10)
    (cut10_5_z_up r 6 3)
    (cut3_1_10_5s r h5)
    (cut3_6_10_us r 1 h10)
    (cut3_10_z_6s r 10 h13)
    (cut3_5_10_us r 3 h12)
    (cut5_1_z_us r 3 5 h20)
    (cut5_6_z_us r 3 1 h16)
    (cut5_10_z_6s r 3 h8)
    (cut5_3_z_10s r 3 h11)

theorem seed26050 (r : Model) : Yes (asgn r) (seeds 26050) :=
  moveClause r 26050 (sparseMask 0x1f102c3041f04d60791088f08e3097509c709d00a2b0b0b31a731ab324f32a332a532ab3621381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_10_8_6s r h7)
    (cut1_3_8_10s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut6_1_z_8s r 1 h12)
    (cut6_10_z_us r 1 6 h14)
    (cut6_3_z_10s r 1 h9)
    (cut6_8_z_us r 1 3 h15)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut3_1_10_8s r h5)
    (cut3_6_10_us r 1 h10)
    (cut3_10_z_6s r 10 h11)
    (cut3_8_10_us r 3 h8)
    (cut8_1_z_us r 3 8 h18)
    (cut8_6_z_us r 3 1 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed26051 (r : Model) : Yes (asgn r) (seeds 26051) :=
  moveClause r 26051 (sparseMask 0x2230299033103a705270719072f097509c70a2b0a5f0b33314b314d320332053207320932c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 6 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h16)
    (cut1_10_z_6s r 2 h13)
    (cut1_4_z_10s r 2 h11)
    (cut1_2_z_us r 2 4 h18)
    (cut6_1_z_us r 1 2 h19)
    (cut6_10_z_us r 1 6 h14)
    (cut6_4_z_10s r 1 h5)
    (cut6_2_z_us r 1 4 h17)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_2_z_up r 6 4)
    (cut4_1_10_us r 2 h9)
    (cut4_6_10_us r 1 h6)
    (cut4_10_z_6s r 10 h7)
    (cut4_2_10_us r 4 h8)
    (cut2_1_z_us r 4 2 h20)
    (cut2_6_z_us r 4 1 h15)
    (cut2_10_z_6s r 4 h12)
    (cut2_4_z_10s r 4 h10)

theorem seed26052 (r : Model) : Yes (asgn r) (seeds 26052) :=
  moveClause r 26052 (sparseMask 0x2450299043f04af052707190745097509c70a2b0ac30b41314b32033207324f329b329d32c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 6 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h16)
    (cut1_10_z_6s r 3 h13)
    (cut1_4_z_10s r 3 h12)
    (cut1_3_z_us r 3 4 h18)
    (cut6_1_z_us r 1 3 h19)
    (cut6_10_z_us r 1 6 h14)
    (cut6_4_z_10s r 1 h5)
    (cut6_3_z_us r 1 4 h17)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_3_z_up r 6 4)
    (cut4_1_10_us r 3 h11)
    (cut4_6_10_us r 1 h6)
    (cut4_10_z_6s r 10 h7)
    (cut4_3_10_us r 4 h8)
    (cut3_1_z_us r 4 3 h20)
    (cut3_6_z_us r 4 1 h15)
    (cut3_10_z_6s r 4 h10)
    (cut3_4_z_10s r 4 h9)

theorem seed26053 (r : Model) : Yes (asgn r) (seeds 26053) :=
  moveClause r 26053 (sparseMask 0x1df028102990527063d069b076f097509c70a2b0b4d30e332c332f332f532f732f9334d34f135373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq7076 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 6 10 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_5_us r 1 h14)
    (cut1_10_5_6s r h7)
    (cut1_4_5_10s r h6)
    (cut1_5_z_us r 5 4 h18)
    (cut6_1_z_us r 1 5 h19)
    (cut6_10_z_us r 1 6 h15)
    (cut6_4_z_10s r 1 h9)
    (cut6_5_z_us r 1 4 h17)
    (cut10_1_z_up r 6 5)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_5_z_up r 6 4)
    (cut4_1_10_5s r h5)
    (cut4_6_10_us r 1 h10)
    (cut4_10_z_6s r 10 h13)
    (cut4_5_10_us r 4 h12)
    (cut5_1_z_us r 4 5 h20)
    (cut5_6_z_us r 4 1 h16)
    (cut5_10_z_6s r 4 h8)
    (cut5_4_z_10s r 4 h11)

theorem seed26054 (r : Model) : Yes (asgn r) (seeds 26054) :=
  moveClause r 26054 (sparseMask 0x1eb02af0527078107df083d097509c709cd0a2b0b633169316d32c332f732f932fb32fd360b37473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 6 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h14)
    (cut1_10_7_6s r h7)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut6_1_z_7s r 1 h13)
    (cut6_10_z_us r 1 6 h16)
    (cut6_4_z_10s r 1 h10)
    (cut6_7_z_us r 1 4 h17)
    (cut10_1_z_up r 6 7)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut4_1_10_7s r h5)
    (cut4_6_10_us r 1 h11)
    (cut4_10_z_6s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_1_z_us r 4 7 h20)
    (cut7_6_z_us r 4 1 h19)
    (cut7_10_z_us r 4 6 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed26055 (r : Model) : Yes (asgn r) (seeds 26055) :=
  moveClause r 26055 (sparseMask 0x1f102c3052705d80791088f08e3097509c709d00a2b0b6b31a731ab32c332f732f932ff3621381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_10_8_6s r h7)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut6_1_z_8s r 1 h12)
    (cut6_10_z_us r 1 6 h14)
    (cut6_4_z_10s r 1 h9)
    (cut6_8_z_us r 1 4 h15)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut4_1_10_8s r h5)
    (cut4_6_10_us r 1 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_1_z_us r 4 8 h18)
    (cut8_6_z_us r 4 1 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed26056 (r : Model) : Yes (asgn r) (seeds 26056) :=
  moveClause r 26056 (sparseMask 0x1f702d40527079e09210961097509c70a2b0b7131df31e332c332f732f93301363738a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_10_9_6s r h7)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut6_1_z_9s r 1 h12)
    (cut6_10_z_us r 1 6 h14)
    (cut6_4_z_10s r 1 h9)
    (cut6_9_z_us r 1 4 h15)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut4_1_10_9s r h5)
    (cut4_6_10_us r 1 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_1_z_up r 4 9 h17)
    (cut9_6_z_up r 4 1 h18)
    (cut9_10_z_up r 4 6)
    (cut9_4_z_10p r 4)

theorem seed26057 (r : Model) : Yes (asgn r) (seeds 26057) :=
  moveClause r 26057 (sparseMask 0x29902f303a706210719097509c70a2b0a5f30e5314b320b320d320f3211322b322d334d338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6558 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h18)
    (cut1_10_z_6s r 2 h15)
    (cut1_5_z_10s r 2 h14)
    (cut1_2_z_5s r 2 h10)
    (cut6_1_z_us r 1 2 h20)
    (cut6_10_z_us r 1 6 h17)
    (cut6_5_z_10s r 1 h6)
    (cut6_2_z_us r 1 5 h19)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_2_z_up r 6 5)
    (cut5_1_10_us r 2 h12)
    (cut5_6_10_us r 1 h7)
    (cut5_10_z_6s r 10 h8)
    (cut5_2_10_us r 5 h11)
    (cut2_1_5_us r 2 h9)
    (cut2_6_5_us r 1 h16)
    (cut2_10_5_6s r h5)
    (cut2_5_z_10s r 5 h13)

theorem seed26058 (r : Model) : Yes (asgn r) (seeds 26058) :=
  moveClause r 26058 (sparseMask 0x299040104af06210719097509c70a2b0ac330cf30d3314b320b320f3233329f32a1334d338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h18)
    (cut1_10_z_6s r 3 h14)
    (cut1_5_z_10s r 3 h13)
    (cut1_3_z_5s r 3 h16)
    (cut6_1_z_us r 1 3 h20)
    (cut6_10_z_us r 1 6 h17)
    (cut6_5_z_10s r 1 h6)
    (cut6_3_z_us r 1 5 h19)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_3_z_up r 6 5)
    (cut5_1_10_us r 3 h12)
    (cut5_6_10_us r 1 h7)
    (cut5_10_z_6s r 10 h8)
    (cut5_3_10_us r 5 h9)
    (cut3_1_5_us r 3 h15)
    (cut3_6_5_us r 1 h11)
    (cut3_10_5_6s r h5)
    (cut3_5_z_10s r 5 h10)

theorem seed26059 (r : Model) : Yes (asgn r) (seeds 26059) :=
  moveClause r 26059 (sparseMask 0x299050905b106210719097509c70a2b0b2530d730db314b320b320f32af32f332f5334d338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h18)
    (cut1_10_z_6s r 4 h14)
    (cut1_5_z_10s r 4 h13)
    (cut1_4_z_5s r 4 h16)
    (cut6_1_z_us r 1 4 h20)
    (cut6_10_z_us r 1 6 h17)
    (cut6_5_z_10s r 1 h6)
    (cut6_4_z_us r 1 5 h19)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_4_z_up r 6 5)
    (cut5_1_10_us r 4 h12)
    (cut5_6_10_us r 1 h7)
    (cut5_10_z_6s r 10 h8)
    (cut5_4_10_us r 5 h9)
    (cut4_1_5_us r 4 h15)
    (cut4_6_5_us r 1 h11)
    (cut4_10_5_6s r h5)
    (cut4_5_z_10s r 5 h10)

theorem seed26060 (r : Model) : Yes (asgn r) (seeds 26060) :=
  moveClause r 26060 (sparseMask 0x1eb02af0621078107b1083d097509c709cd0a2b30ed3169316d334d338b338d33913393360b374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 6 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_7_us r 1 h14)
    (cut1_10_7_6s r h7)
    (cut1_5_7_10s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut6_1_z_7s r 1 h13)
    (cut6_10_z_us r 1 6 h17)
    (cut6_5_z_10s r 1 h10)
    (cut6_7_z_us r 1 5 h18)
    (cut10_1_z_up r 6 7)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_7_z_up r 6 5)
    (cut5_1_10_7s r h5)
    (cut5_6_10_us r 1 h11)
    (cut5_10_z_6s r 10 h12)
    (cut5_7_10_us r 5 h9)
    (cut7_1_z_us r 5 7 h20)
    (cut7_6_z_us r 5 1 h19)
    (cut7_10_z_us r 5 6 h16)
    (cut7_5_z_10s r 5 h8)

theorem seed26061 (r : Model) : Yes (asgn r) (seeds 26061) :=
  moveClause r 26061 (sparseMask 0x1f102c3062106be0791086508e3097509c709d00a2b30f731a731ab334d338b338d3397362138233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h13)
    (cut1_10_8_6s r h7)
    (cut1_5_8_10s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut6_1_z_8s r 1 h12)
    (cut6_10_z_us r 1 6 h15)
    (cut6_5_z_10s r 1 h9)
    (cut6_8_z_us r 1 5 h16)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut5_1_10_8s r h5)
    (cut5_6_10_us r 1 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_1_z_us r 5 8 h18)
    (cut8_6_z_us r 5 1 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed26062 (r : Model) : Yes (asgn r) (seeds 26062) :=
  moveClause r 26062 (sparseMask 0x1f702d40621079e08fd0961097509c70a2b310131df31e3334d338b338d339b363738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 6 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h13)
    (cut1_10_9_6s r h7)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut6_1_z_9s r 1 h12)
    (cut6_10_z_us r 1 6 h15)
    (cut6_5_z_10s r 1 h9)
    (cut6_9_z_us r 1 5 h16)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut5_1_10_9s r h5)
    (cut5_6_10_us r 1 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_1_z_up r 5 9 h17)
    (cut9_6_z_up r 5 1 h18)
    (cut9_10_z_up r 5 6)
    (cut9_5_z_10p r 5)

theorem seed26063 (r : Model) : Yes (asgn r) (seeds 26063) :=
  moveClause r 26063 (sparseMask 0x29902ff071907c7097509c709cd0a2b0a5f314b316b316f321b321d321f32213251325334073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 2 1 h19)
    (cut1_10_z_6s r 2 h16)
    (cut1_7_z_10s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut6_1_z_us r 1 2 h20)
    (cut6_10_z_us r 1 6 h18)
    (cut6_7_z_10s r 1 h7)
    (cut6_2_z_7s r 1 h14)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut7_1_10_us r 2 h11)
    (cut7_6_10_us r 1 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_2_10_us r 7 h10)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h15)
    (cut2_10_7_6s r h5)
    (cut2_7_z_10s r 7 h12)

theorem seed26064 (r : Model) : Yes (asgn r) (seeds 26064) :=
  moveClause r 26064 (sparseMask 0x299040d071907c7097509c709cd0a2b0ac3314b31513155321b321f325d325f32a732a93407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h19)
    (cut1_10_z_6s r 3 h16)
    (cut1_7_z_10s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut6_1_z_us r 1 3 h20)
    (cut6_10_z_us r 1 6 h18)
    (cut6_7_z_10s r 1 h7)
    (cut6_3_z_7s r 1 h10)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut10_3_z_up r 6 7)
    (cut7_1_10_us r 3 h12)
    (cut7_6_10_us r 1 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_3_10_us r 7 h8)
    (cut3_1_7_us r 3 h14)
    (cut3_6_7_us r 1 h11)
    (cut3_10_7_6s r h5)
    (cut3_7_z_10s r 7 h9)

theorem seed26065 (r : Model) : Yes (asgn r) (seeds 26065) :=
  moveClause r 26065 (sparseMask 0x2990515071907c7097509c709cd0a2b0b25314b3159315d321b321f32c932cb32fb32fd3407340936d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7319 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h19)
    (cut1_10_z_6s r 4 h16)
    (cut1_7_z_10s r 4 h13)
    (cut1_4_z_7s r 4 h15)
    (cut6_1_z_us r 1 4 h20)
    (cut6_10_z_us r 1 6 h18)
    (cut6_7_z_10s r 1 h7)
    (cut6_4_z_7s r 1 h10)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut10_4_z_up r 6 7)
    (cut7_1_10_us r 4 h12)
    (cut7_6_10_us r 1 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_4_10_us r 7 h8)
    (cut4_1_7_us r 4 h14)
    (cut4_6_7_us r 1 h11)
    (cut4_10_7_6s r h5)
    (cut4_7_z_10s r 7 h9)

theorem seed26066 (r : Model) : Yes (asgn r) (seeds 26066) :=
  moveClause r 26066 (sparseMask 0x1df0299060f07c7097509c709cd0a2b30e331613165321f33513353339133933407340934f1353d36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq7076 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6557 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_5_us r 1 h17)
    (cut1_10_5_6s r h7)
    (cut1_7_5_10s r h6)
    (cut1_5_z_7s r 5 h16)
    (cut6_1_z_us r 1 5 h20)
    (cut6_10_z_us r 1 6 h19)
    (cut6_7_z_10s r 1 h9)
    (cut6_5_z_7s r 1 h12)
    (cut10_1_z_up r 6 5)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut7_1_10_us r 5 h14)
    (cut7_6_10_us r 1 h8)
    (cut7_10_z_us r 10 6 h18)
    (cut7_5_10_us r 7 h10)
    (cut5_1_7_us r 5 h15)
    (cut5_6_7_us r 1 h13)
    (cut5_10_7_6s r h5)
    (cut5_7_z_10s r 7 h11)

theorem seed26067 (r : Model) : Yes (asgn r) (seeds 26067) :=
  moveClause r 26067 (sparseMask 0x1f102ac02c3079107c70848086d08ec097509c709cd09d00a2b317531a731ab33df340734093621382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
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
  fiveTest r.q 1 6 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_8_us r 1 h11)
    (cut1_10_8_6s r h6)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut6_1_z_8s r 1 h10)
    (cut6_10_z_us r 1 6 h14)
    (cut6_7_z_10s r 1 h8)
    (cut6_8_z_7s r 1 h9)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut7_1_10_8p r h17)
    (cut7_6_10_us r 1 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_1_z_us r 7 8 h16)
    (cut8_6_z_us r 7 1 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed26068 (r : Model) : Yes (asgn r) (seeds 26068) :=
  moveClause r 26068 (sparseMask 0x29902c0041304d60719078e0879097509c709d00a2b0ac3314b318f319332233273327532ab340d36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h15)
    (cut1_10_z_6s r 3 h13)
    (cut1_8_z_10s r 3 h10)
    (cut1_3_z_8s r 3 h12)
    (cut6_1_z_us r 1 3 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut6_8_z_10s r 1 h6)
    (cut6_3_z_8s r 1 h8)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_8_z_up r 6 10)
    (cut10_3_z_up r 6 8)
    (cut8_1_10_up r 3 h17)
    (cut8_6_10_up r 1 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_1_8_us r 3 h11)
    (cut3_6_8_us r 1 h9)
    (cut3_10_8_6s r h5)
    (cut3_8_z_10s r 8 h7)

theorem seed26069 (r : Model) : Yes (asgn r) (seeds 26069) :=
  moveClause r 26069 (sparseMask 0x29902c0051b05d80719078e0879097509c709d00a2b0b25314b3197319b322332d732d932ff340d36e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 4 1 h15)
    (cut1_10_z_6s r 4 h13)
    (cut1_8_z_10s r 4 h10)
    (cut1_4_z_8s r 4 h12)
    (cut6_1_z_us r 1 4 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut6_8_z_10s r 1 h6)
    (cut6_4_z_8s r 1 h8)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)
    (cut10_8_z_up r 6 10)
    (cut10_4_z_up r 6 8)
    (cut8_1_10_up r 4 h17)
    (cut8_6_10_up r 1 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_4_10_up r 8 h18)
    (cut4_1_8_us r 4 h11)
    (cut4_6_8_us r 1 h9)
    (cut4_10_8_6s r h5)
    (cut4_8_z_10s r 8 h7)

theorem seed26070 (r : Model) : Yes (asgn r) (seeds 26070) :=
  moveClause r 26070 (sparseMask 0x1f702d4078e079e08790909097509c709d00a2b31bb31df31e333f1340d363738b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7239 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 6 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_6_9_us r 1 h10)
    (cut1_10_9_6s r h6)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut6_1_z_9s r 1 h9)
    (cut6_10_z_us r 1 6 h12)
    (cut6_8_z_10s r 1 h7)
    (cut6_9_z_8s r 1 h8)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut8_1_10_9p r )
    (cut8_6_10_up r 1 h14)
    (cut8_10_z_up r 10 6 h16)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_6_z_up r 8 1 h15)
    (cut9_10_z_up r 8 6)
    (cut9_8_z_10p r 8)

theorem seed26071 (r : Model) : Yes (asgn r) (seeds 26071) :=
  moveClause r 26071 (sparseMask 0x29904190719090f097509c70a2b0ac3314b31c731cb3227328b328d32ad341136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  fiveTest r.q 1 6 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_6_z_us r 3 1 h15)
    (cut1_10_z_6s r 3 h13)
    (cut1_9_z_10s r 3 h10)
    (cut1_3_z_9s r 3 h12)
    (cut6_1_z_us r 1 3 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut6_9_z_10s r 1 h6)
    (cut6_3_z_9s r 1 h8)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)
    (cut10_9_z_up r 6 10)
    (cut10_3_z_up r 6 9)
    (cut9_1_10_up r 3)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)
    (cut9_3_10_up r 9)
    (cut3_1_9_us r 3 h11)
    (cut3_6_9_us r 1 h9)
    (cut3_10_9_6s r h5)
    (cut3_9_z_10s r 9 h7)

theorem seed26072 (r : Model) : Yes (asgn r) (seeds 26072) :=
  moveClause r 26072 (sparseMask 0x4b0093018f01ab02c303bd03d107cb07f3084b087d088f08ef09d10a370c4d3089308f30933099317731af31b3370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h8)
    (cut1_2_8_7s r h6)
    (cut1_0_8_us r 2 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut7_1_z_8s r 1 h7)
    (cut7_2_z_us r 1 7 h21)
    (cut7_0_z_us r 1 2 h24)
    (cut7_8_z_us r 1 0 h14)
    (cut2_1_7_8s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_0_7_us r 2 h12)
    (cut2_8_7_us r 0 h9)
    (cut0_1_z_8s r 2 h11)
    (cut0_7_z_us r 2 1 h19)
    (cut0_2_z_7s r 2 h13)
    (cut0_8_z_us r 2 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_7_z_us r 0 1 h17)
    (cut8_2_z_us r 0 7 h20)
    (cut8_0_z_us r 0 2 h23)

theorem seed26073 (r : Model) : Yes (asgn r) (seeds 26073) :=
  moveClause r 26073 (sparseMask 0x550093018f01c002d403bd03e207cb07f3085609130921096909d10a370c8d3089308f309f30a5318131e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h8)
    (cut1_2_9_7s r h6)
    (cut1_0_9_us r 2 h10)
    (cut1_9_z_us r 9 0 h15)
    (cut7_1_z_9s r 1 h7)
    (cut7_2_z_us r 1 7 h19)
    (cut7_0_z_us r 1 2 h20)
    (cut7_9_z_us r 1 0 h14)
    (cut2_1_7_9s r h5)
    (cut2_7_z_us r 7 1 h17)
    (cut2_0_7_us r 2 h12)
    (cut2_9_7_us r 0 h9)
    (cut0_1_z_9s r 2 h11)
    (cut0_7_z_us r 2 1 h18)
    (cut0_2_z_7s r 2 h13)
    (cut0_9_z_us r 2 0 h16)
    (cut9_1_z_up r 0 9 h22)
    (cut9_7_z_up r 0 1 h24)
    (cut9_2_z_up r 0 7 h23)
    (cut9_0_z_up r 0 2 h21)

theorem seed26074 (r : Model) : Yes (asgn r) (seeds 26074) :=
  moveClause r 26074 (sparseMask 0x5f0093018f03bd07cb07f30985099109cd09d10a370ccb3089308f30ab30b1318b321b321f373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h8)
    (cut1_2_10_7s r h6)
    (cut1_0_10_us r 2 h10)
    (cut1_10_z_us r 10 0 h15)
    (cut7_1_z_10s r 1 h7)
    (cut7_2_z_us r 1 7 h19)
    (cut7_0_z_us r 1 2 h20)
    (cut7_10_z_us r 1 0 h14)
    (cut2_1_7_10s r h5)
    (cut2_7_z_us r 7 1 h17)
    (cut2_0_7_us r 2 h12)
    (cut2_10_7_us r 0 h9)
    (cut0_1_z_10s r 2 h11)
    (cut0_7_z_us r 2 1 h18)
    (cut0_2_z_7s r 2 h13)
    (cut0_10_z_us r 2 0 h16)
    (cut10_1_z_up r 0 10)
    (cut10_7_z_up r 0 1)
    (cut10_2_z_up r 0 7)
    (cut10_0_z_up r 0 2)

theorem seed26075 (r : Model) : Yes (asgn r) (seeds 26075) :=
  moveClause r 26075 (sparseMask 0x4b009302c303bd03d104c504d907f30807084b088f08b308ef0a370a6d0b0b315331573177318f319331af31b3370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 2 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h8)
    (cut1_2_8_7s r h6)
    (cut1_3_8_us r 2 h10)
    (cut1_8_z_us r 8 3 h16)
    (cut7_1_z_8s r 1 h7)
    (cut7_2_z_us r 1 7 h23)
    (cut7_3_z_us r 1 2 h21)
    (cut7_8_z_us r 1 3 h14)
    (cut2_1_7_8s r h5)
    (cut2_7_z_us r 7 1 h19)
    (cut2_3_7_us r 2 h13)
    (cut2_8_7_us r 3 h11)
    (cut3_1_z_8s r 2 h9)
    (cut3_7_z_us r 2 1 h18)
    (cut3_2_z_7s r 2 h12)
    (cut3_8_z_us r 2 3 h15)
    (cut8_1_z_us r 3 8 h24)
    (cut8_7_z_us r 3 1 h17)
    (cut8_2_z_us r 3 7 h22)
    (cut8_3_z_us r 3 2 h20)

theorem seed26076 (r : Model) : Yes (asgn r) (seeds 26076) :=
  moveClause r 26076 (sparseMask 0x55009302d403bd03e204c504ea07f3080708560921093d09690a370a6d0b1131533157318131c731cb31e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h8)
    (cut1_2_9_7s r h6)
    (cut1_3_9_us r 2 h10)
    (cut1_9_z_us r 9 3 h16)
    (cut7_1_z_9s r 1 h7)
    (cut7_2_z_us r 1 7 h20)
    (cut7_3_z_us r 1 2 h19)
    (cut7_9_z_us r 1 3 h14)
    (cut2_1_7_9s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_3_7_us r 2 h13)
    (cut2_9_7_us r 3 h11)
    (cut3_1_z_9s r 2 h9)
    (cut3_7_z_us r 2 1 h17)
    (cut3_2_z_7s r 2 h12)
    (cut3_9_z_us r 2 3 h15)
    (cut9_1_z_up r 3 9 h21)
    (cut9_7_z_up r 3 1 h24)
    (cut9_2_z_up r 3 7 h22)
    (cut9_3_z_up r 3 2 h23)

theorem seed26077 (r : Model) : Yes (asgn r) (seeds 26077) :=
  moveClause r 26077 (sparseMask 0x245026702af02ff03bd043f047d04c50547057f05c707df07f30807081b0a370a7d0ac30b4131533157315b315f32513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6619 r) rfl
  let h8 := neg h (eq6617 r) rfl
  let h9 := neg h (eq6615 r) rfl
  let h10 := neg h (eq6613 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 7 2 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h14)
    (cut1_2_z_7s r 3 h6)
    (cut1_4_z_us r 3 2 h17)
    (cut1_3_z_us r 3 4 h20)
    (cut7_1_z_us r 1 3 h22)
    (cut7_2_z_us r 1 7 h21)
    (cut7_4_z_us r 1 2 h15)
    (cut7_3_z_us r 1 4 h18)
    (cut2_1_7_us r 3 h5)
    (cut2_7_z_us r 7 1 h13)
    (cut2_4_7_us r 2 h8)
    (cut2_3_7_us r 4 h10)
    (cut4_1_z_us r 2 3 h23)
    (cut4_7_z_us r 2 1 h11)
    (cut4_2_z_7s r 2 h7)
    (cut4_3_z_us r 2 4 h19)
    (cut3_1_z_us r 4 3 h24)
    (cut3_7_z_us r 4 1 h12)
    (cut3_2_z_7s r 4 h9)
    (cut3_4_z_us r 4 2 h16)

theorem seed26078 (r : Model) : Yes (asgn r) (seeds 26078) :=
  moveClause r 26078 (sparseMask 0x4b009302c303bd03d105c705db07f3081b084b088f08c508ef0a370a7d0b6b315b315f31773197319b31af31b3370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h8)
    (cut1_2_8_7s r h6)
    (cut1_4_8_us r 2 h10)
    (cut1_8_z_us r 8 4 h16)
    (cut7_1_z_8s r 1 h7)
    (cut7_2_z_us r 1 7 h23)
    (cut7_4_z_us r 1 2 h21)
    (cut7_8_z_us r 1 4 h14)
    (cut2_1_7_8s r h5)
    (cut2_7_z_us r 7 1 h19)
    (cut2_4_7_us r 2 h13)
    (cut2_8_7_us r 4 h11)
    (cut4_1_z_8s r 2 h9)
    (cut4_7_z_us r 2 1 h18)
    (cut4_2_z_7s r 2 h12)
    (cut4_8_z_us r 2 4 h15)
    (cut8_1_z_us r 4 8 h24)
    (cut8_7_z_us r 4 1 h17)
    (cut8_2_z_us r 4 7 h22)
    (cut8_4_z_us r 4 2 h20)

theorem seed26079 (r : Model) : Yes (asgn r) (seeds 26079) :=
  moveClause r 26079 (sparseMask 0x55009302d403bd03e205c705ec07f3081b08560921094b09690a370a7d0b71315b315f318131cf31d331e731eb37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h8)
    (cut1_2_9_7s r h6)
    (cut1_4_9_us r 2 h10)
    (cut1_9_z_us r 9 4 h16)
    (cut7_1_z_9s r 1 h7)
    (cut7_2_z_us r 1 7 h20)
    (cut7_4_z_us r 1 2 h19)
    (cut7_9_z_us r 1 4 h14)
    (cut2_1_7_9s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_4_7_us r 2 h13)
    (cut2_9_7_us r 4 h11)
    (cut4_1_z_9s r 2 h9)
    (cut4_7_z_us r 2 1 h17)
    (cut4_2_z_7s r 2 h12)
    (cut4_9_z_us r 2 4 h15)
    (cut9_1_z_up r 4 9 h21)
    (cut9_7_z_up r 4 1 h24)
    (cut9_2_z_up r 4 7 h22)
    (cut9_4_z_up r 4 2 h23)

end ElevenFiveSAT
