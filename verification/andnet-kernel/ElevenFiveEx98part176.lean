import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28160 (r : Model) : Yes (asgn r) (seeds 28160) :=
  moveClause r 28160 (sparseMask 0x51505d806be07bb0848087908ec097109bf09cc09d00b4d32c532c732db32dd3369336b339735dd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7194 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 5 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_5_7_us r 4 h13)
    (cut4_10_7_5s r h6)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h11)
    (cut5_4_z_7s r 4 h12)
    (cut5_10_z_us r 4 5 h14)
    (cut5_8_z_10s r 4 h7)
    (cut5_7_z_8s r 4 h9)
    (cut10_4_z_up r 5 7)
    (cut10_5_z_up r 5 4)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_4_10_up r 7 h15)
    (cut8_5_10_up r 4 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_4_8_us r 7 h10)
    (cut7_5_8_us r 4 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed28161 (r : Model) : Yes (asgn r) (seeds 28161) :=
  moveClause r 28161 (sparseMask 0x3700ff029905b10621071909bf09c70a4d0b59314b32af32b732f332f5338b338d34e734e936453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7072 r) rfl
  let h8 := neg h (eq7071 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 6 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_1_5_6s r h7)
    (cut4_10_5_us r 1 h13)
    (cut4_5_z_10s r 5 h12)
    (cut6_4_z_us r 4 5 h19)
    (cut6_1_z_us r 4 6 h20)
    (cut6_10_z_us r 4 1 h16)
    (cut6_5_z_10s r 4 h9)
    (cut1_4_6_5s r h8)
    (cut1_6_z_us r 6 4 h18)
    (cut1_10_6_us r 1 h15)
    (cut1_5_6_10s r h6)
    (cut10_4_z_up r 1 5)
    (cut10_6_z_up r 1 4)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut5_4_10_us r 5 h11)
    (cut5_6_10_us r 4 h10)
    (cut5_1_10_6s r h5)
    (cut5_10_z_us r 10 1 h17)

theorem seed28162 (r : Model) : Yes (asgn r) (seeds 28162) :=
  moveClause r 28162 (sparseMask 0x8f00ff0145016d03a7059905b106250685069b0703072f076f09d10b590b81307d308330b730b93123312732af35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 6 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_5_us r 4 h7)
    (cut4_2_5_6s r h5)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut6_4_z_us r 4 5 h20)
    (cut6_2_z_us r 4 6 h22)
    (cut6_0_z_us r 4 2 h23)
    (cut6_5_z_us r 4 0 h17)
    (cut2_4_6_5s r h6)
    (cut2_6_z_us r 6 4 h15)
    (cut2_0_6_us r 2 h12)
    (cut2_5_6_us r 0 h9)
    (cut0_4_z_5s r 2 h11)
    (cut0_6_z_us r 2 4 h16)
    (cut0_2_z_6s r 2 h13)
    (cut0_5_z_us r 2 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_6_z_us r 0 4 h14)
    (cut5_2_z_6s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed28163 (r : Model) : Yes (asgn r) (seeds 28163) :=
  moveClause r 28163 (sparseMask 0x8f0107016d018f03a703bd05c70703072f078107cb081b083d09d10b590c0b307d308330bf30c1312f32c932cb36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 4 6 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_7_us r 4 h8)
    (cut4_2_7_6s r h5)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut6_4_z_7s r 4 h7)
    (cut6_2_z_us r 4 6 h22)
    (cut6_0_z_us r 4 2 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut2_4_6_7s r h6)
    (cut2_6_z_us r 6 4 h18)
    (cut2_0_6_us r 2 h12)
    (cut2_7_6_us r 0 h9)
    (cut0_4_z_7s r 2 h11)
    (cut0_6_z_us r 2 4 h19)
    (cut0_2_z_6s r 2 h13)
    (cut0_7_z_us r 2 0 h16)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut7_2_z_us r 0 6 h21)
    (cut7_0_z_us r 0 2 h23)

theorem seed28164 (r : Model) : Yes (asgn r) (seeds 28164) :=
  moveClause r 28164 (sparseMask 0x8f010b016d01ab03a703d105db0703072f0791087d08c508e309d10b590c4d307d308330c330c5313932d732d936653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 4 6 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h8)
    (cut4_2_8_6s r h5)
    (cut4_0_8_us r 2 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut6_4_z_8s r 4 h7)
    (cut6_2_z_us r 4 6 h22)
    (cut6_0_z_us r 4 2 h24)
    (cut6_8_z_us r 4 0 h14)
    (cut2_4_6_8s r h6)
    (cut2_6_z_us r 6 4 h18)
    (cut2_0_6_us r 2 h12)
    (cut2_8_6_us r 0 h9)
    (cut0_4_z_8s r 2 h11)
    (cut0_6_z_us r 2 4 h19)
    (cut0_2_z_6s r 2 h13)
    (cut0_8_z_us r 2 0 h16)
    (cut8_4_z_us r 0 8 h20)
    (cut8_6_z_us r 0 4 h17)
    (cut8_2_z_us r 0 6 h21)
    (cut8_0_z_us r 0 2 h23)

theorem seed28165 (r : Model) : Yes (asgn r) (seeds 28165) :=
  moveClause r 28165 (sparseMask 0x8f00ff0281029903a7059905b1063d0685069b0719072f076f0a1d0a5f0b5930d730db31233127323d323f32af35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 6 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_5_us r 4 h7)
    (cut4_2_5_6s r h5)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut6_4_z_us r 4 5 h20)
    (cut6_2_z_us r 4 6 h22)
    (cut6_1_z_us r 4 2 h23)
    (cut6_5_z_us r 4 1 h17)
    (cut2_4_6_5s r h6)
    (cut2_6_z_us r 6 4 h15)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h11)
    (cut1_4_z_5s r 2 h13)
    (cut1_6_z_us r 2 4 h16)
    (cut1_2_z_6s r 2 h9)
    (cut1_5_z_us r 2 1 h19)
    (cut5_4_z_us r 1 5 h21)
    (cut5_6_z_us r 1 4 h14)
    (cut5_2_z_6s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed28166 (r : Model) : Yes (asgn r) (seeds 28166) :=
  moveClause r 28166 (sparseMask 0x8f00ff03a703bd05b105c7060f06af072f0781082d083d0aa10b59312f32af32b132c532c7335133533547354936573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq7120 r) rfl
  let h8 := neg h (eq7119 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 4 6 2 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_2_5_6s r h7)
    (cut4_7_5_us r 2 h13)
    (cut4_5_z_7s r 5 h12)
    (cut6_4_z_us r 4 5 h22)
    (cut6_2_z_us r 4 6 h24)
    (cut6_7_z_us r 4 2 h16)
    (cut6_5_z_7s r 4 h9)
    (cut2_4_6_5s r h8)
    (cut2_6_z_us r 6 4 h19)
    (cut2_7_6_us r 2 h15)
    (cut2_5_6_7s r h6)
    (cut7_4_z_us r 2 5 h21)
    (cut7_6_z_us r 2 4 h18)
    (cut7_2_z_us r 2 6 h23)
    (cut7_5_z_us r 2 7 h20)
    (cut5_4_7_us r 5 h11)
    (cut5_6_7_us r 4 h10)
    (cut5_2_7_6s r h5)
    (cut5_7_z_us r 7 2 h17)

theorem seed28167 (r : Model) : Yes (asgn r) (seeds 28167) :=
  moveClause r 28167 (sparseMask 0x8f010b03a703bd03d105db072f07810791083d084b086d08ef0aa10b59312f32cd32d732d932db32dd33df365b36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6802 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq921 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 4 6 2 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h12)
    (cut4_2_8_6s r h5)
    (cut4_7_8_us r 2 h10)
    (cut4_8_z_7s r 8 h13)
    (cut6_4_z_8s r 4 h11)
    (cut6_2_z_us r 4 6 h24)
    (cut6_7_z_us r 4 2 h17)
    (cut6_8_z_7s r 4 h8)
    (cut2_4_6_8s r h6)
    (cut2_6_z_us r 6 4 h20)
    (cut2_7_6_us r 2 h14)
    (cut2_8_6_7s r h7)
    (cut7_4_z_8s r 2 h9)
    (cut7_6_z_us r 2 4 h19)
    (cut7_2_z_us r 2 6 h23)
    (cut7_8_z_us r 2 7 h15)
    (cut8_4_z_us r 7 8 h21)
    (cut8_6_z_us r 7 4 h18)
    (cut8_2_z_us r 7 6 h22)
    (cut8_7_z_us r 7 2 h16)

theorem seed28168 (r : Model) : Yes (asgn r) (seeds 28168) :=
  moveClause r 28168 (sparseMask 0x8f00ff03a703d105b105db061506c1072f079108d508e30aa90b59313932af32b332d332d533633365354735493669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq7120 r) rfl
  let h8 := neg h (eq7119 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 4 6 2 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_2_5_6s r h7)
    (cut4_8_5_us r 2 h13)
    (cut4_5_z_8s r 5 h12)
    (cut6_4_z_us r 4 5 h22)
    (cut6_2_z_us r 4 6 h24)
    (cut6_8_z_us r 4 2 h16)
    (cut6_5_z_8s r 4 h9)
    (cut2_4_6_5s r h8)
    (cut2_6_z_us r 6 4 h19)
    (cut2_8_6_us r 2 h15)
    (cut2_5_6_8s r h6)
    (cut8_4_z_us r 2 5 h21)
    (cut8_6_z_us r 2 4 h18)
    (cut8_2_z_us r 2 6 h23)
    (cut8_5_z_us r 2 8 h20)
    (cut5_4_8_us r 5 h11)
    (cut5_6_8_us r 4 h10)
    (cut5_2_8_6s r h5)
    (cut5_8_z_us r 8 2 h17)

theorem seed28169 (r : Model) : Yes (asgn r) (seeds 28169) :=
  moveClause r 28169 (sparseMask 0x8f00ff03a703e205b105ec061b06d0072f079e095709610aaf0b59314332af32b532e332e53377337935473549367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq7120 r) rfl
  let h8 := neg h (eq7119 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 6 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_2_5_6s r h7)
    (cut4_9_5_us r 2 h13)
    (cut4_5_z_9s r 5 h12)
    (cut6_4_z_us r 4 5 h19)
    (cut6_2_z_us r 4 6 h20)
    (cut6_9_z_us r 4 2 h16)
    (cut6_5_z_9s r 4 h9)
    (cut2_4_6_5s r h8)
    (cut2_6_z_us r 6 4 h18)
    (cut2_9_6_us r 2 h15)
    (cut2_5_6_9s r h6)
    (cut9_4_z_up r 2 5 h22)
    (cut9_6_z_up r 2 4 h24)
    (cut9_2_z_up r 2 6 h21)
    (cut9_5_z_up r 2 9 h23)
    (cut5_4_9_us r 5 h11)
    (cut5_6_9_us r 4 h10)
    (cut5_2_9_6s r h5)
    (cut5_9_z_us r 9 2 h17)

theorem seed28170 (r : Model) : Yes (asgn r) (seeds 28170) :=
  moveClause r 28170 (sparseMask 0x8f00ff03a705b10621072f09bf09c70ab30b59314d32af32b732f332f5338b338d35473549368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7120 r) rfl
  let h8 := neg h (eq7119 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 4 6 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_2_5_6s r h7)
    (cut4_10_5_us r 2 h13)
    (cut4_5_z_10s r 5 h12)
    (cut6_4_z_us r 4 5 h19)
    (cut6_2_z_us r 4 6 h20)
    (cut6_10_z_us r 4 2 h16)
    (cut6_5_z_10s r 4 h9)
    (cut2_4_6_5s r h8)
    (cut2_6_z_us r 6 4 h18)
    (cut2_10_6_us r 2 h15)
    (cut2_5_6_10s r h6)
    (cut10_4_z_up r 2 5)
    (cut10_6_z_up r 2 4)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_us r 5 h11)
    (cut5_6_10_us r 4 h10)
    (cut5_2_10_6s r h5)
    (cut5_10_z_us r 10 2 h17)

theorem seed28171 (r : Model) : Yes (asgn r) (seeds 28171) :=
  moveClause r 28171 (sparseMask 0xc900ff0145016d04af059905b106250685069b07030745076f09e90b590b81307f308530b730b93245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 4 6 3 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_5_us r 4 h7)
    (cut4_3_5_6s r h5)
    (cut4_0_5_us r 3 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut6_4_z_us r 4 5 h20)
    (cut6_3_z_us r 4 6 h22)
    (cut6_0_z_us r 4 3 h23)
    (cut6_5_z_us r 4 0 h17)
    (cut3_4_6_5s r h6)
    (cut3_6_z_us r 6 4 h15)
    (cut3_0_6_us r 3 h12)
    (cut3_5_6_us r 0 h9)
    (cut0_4_z_5s r 3 h11)
    (cut0_6_z_us r 3 4 h16)
    (cut0_3_z_6s r 3 h13)
    (cut0_5_z_us r 3 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_6_z_us r 0 4 h14)
    (cut5_3_z_6s r 0 h8)
    (cut5_0_z_us r 0 3 h24)

theorem seed28172 (r : Model) : Yes (asgn r) (seeds 28172) :=
  moveClause r 28172 (sparseMask 0xc90107016d018f04af04c505c707030745078107cb081b083d09e90b590c0b307f308530bf30c1324932c932cb36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 4 6 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_7_us r 4 h8)
    (cut4_3_7_6s r h5)
    (cut4_0_7_us r 3 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut6_4_z_7s r 4 h7)
    (cut6_3_z_us r 4 6 h22)
    (cut6_0_z_us r 4 3 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut3_4_6_7s r h6)
    (cut3_6_z_us r 6 4 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_7_6_us r 0 h9)
    (cut0_4_z_7s r 3 h11)
    (cut0_6_z_us r 3 4 h19)
    (cut0_3_z_6s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut7_3_z_us r 0 6 h21)
    (cut7_0_z_us r 0 3 h23)

theorem seed28173 (r : Model) : Yes (asgn r) (seeds 28173) :=
  moveClause r 28173 (sparseMask 0xc900ff0281029904af059905b1063d0685069b07190745076f0a1d0ac30b5930d730db311131153245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1296 r) rfl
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
  fiveTestAlt r.q 4 6 3 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_5_us r 4 h7)
    (cut4_3_5_6s r h5)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut6_4_z_us r 4 5 h20)
    (cut6_3_z_us r 4 6 h22)
    (cut6_1_z_us r 4 3 h23)
    (cut6_5_z_us r 4 1 h17)
    (cut3_4_6_5s r h6)
    (cut3_6_z_us r 6 4 h15)
    (cut3_1_6_us r 3 h10)
    (cut3_5_6_us r 1 h9)
    (cut1_4_z_5s r 3 h13)
    (cut1_6_z_us r 3 4 h16)
    (cut1_3_z_6s r 3 h11)
    (cut1_5_z_us r 3 1 h19)
    (cut5_4_z_us r 1 5 h21)
    (cut5_6_z_us r 1 4 h14)
    (cut5_3_z_6s r 1 h8)
    (cut5_1_z_us r 1 3 h24)

theorem seed28174 (r : Model) : Yes (asgn r) (seeds 28174) :=
  moveClause r 28174 (sparseMask 0xc9010b029902c304af04d905db071907450791088f08c508e30a410ac30b59311131153197319b324b32d732d936a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 6 3 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h8)
    (cut4_3_8_6s r h5)
    (cut4_1_8_us r 3 h10)
    (cut4_8_z_us r 8 1 h15)
    (cut6_4_z_8s r 4 h7)
    (cut6_3_z_us r 4 6 h22)
    (cut6_1_z_us r 4 3 h24)
    (cut6_8_z_us r 4 1 h14)
    (cut3_4_6_8s r h6)
    (cut3_6_z_us r 6 4 h18)
    (cut3_1_6_us r 3 h12)
    (cut3_8_6_us r 1 h9)
    (cut1_4_z_8s r 3 h11)
    (cut1_6_z_us r 3 4 h19)
    (cut1_3_z_6s r 3 h13)
    (cut1_8_z_us r 3 1 h16)
    (cut8_4_z_us r 1 8 h20)
    (cut8_6_z_us r 1 4 h17)
    (cut8_3_z_us r 1 6 h21)
    (cut8_1_z_us r 1 3 h23)

theorem seed28175 (r : Model) : Yes (asgn r) (seeds 28175) :=
  moveClause r 28175 (sparseMask 0xc900ff038f03a704af059905b106550685069b072f0745076f0a8b0ad10b5930d930dd311331173245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1351 r) rfl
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
  fiveTestAlt r.q 4 6 3 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_5_us r 4 h7)
    (cut4_3_5_6s r h5)
    (cut4_2_5_us r 3 h12)
    (cut4_5_z_us r 5 2 h18)
    (cut6_4_z_us r 4 5 h20)
    (cut6_3_z_us r 4 6 h22)
    (cut6_2_z_us r 4 3 h23)
    (cut6_5_z_us r 4 2 h17)
    (cut3_4_6_5s r h6)
    (cut3_6_z_us r 6 4 h15)
    (cut3_2_6_us r 3 h10)
    (cut3_5_6_us r 2 h9)
    (cut2_4_z_5s r 3 h13)
    (cut2_6_z_us r 3 4 h16)
    (cut2_3_z_6s r 3 h11)
    (cut2_5_z_us r 3 2 h19)
    (cut5_4_z_us r 2 5 h21)
    (cut5_6_z_us r 2 4 h14)
    (cut5_3_z_6s r 2 h8)
    (cut5_2_z_us r 2 3 h24)

theorem seed28176 (r : Model) : Yes (asgn r) (seeds 28176) :=
  moveClause r 28176 (sparseMask 0xc900ff04af04c505b105c7060f06af07450781082d083d0b030b59324932af32b132c532c73351335335933595369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq7158 r) rfl
  let h8 := neg h (eq7157 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 6 3 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_3_5_6s r h7)
    (cut4_7_5_us r 3 h13)
    (cut4_5_z_7s r 5 h12)
    (cut6_4_z_us r 4 5 h22)
    (cut6_3_z_us r 4 6 h24)
    (cut6_7_z_us r 4 3 h16)
    (cut6_5_z_7s r 4 h9)
    (cut3_4_6_5s r h8)
    (cut3_6_z_us r 6 4 h19)
    (cut3_7_6_us r 3 h15)
    (cut3_5_6_7s r h6)
    (cut7_4_z_us r 3 5 h21)
    (cut7_6_z_us r 3 4 h18)
    (cut7_3_z_us r 3 6 h23)
    (cut7_5_z_us r 3 7 h20)
    (cut5_4_7_us r 5 h11)
    (cut5_6_7_us r 4 h10)
    (cut5_3_7_6s r h5)
    (cut5_7_z_us r 7 3 h17)

theorem seed28177 (r : Model) : Yes (asgn r) (seeds 28177) :=
  moveClause r 28177 (sparseMask 0xc900ff04af04d905b105db061506c10745079108d508e30b0b0b59324b32af32b332d332d5336333653593359536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq7158 r) rfl
  let h8 := neg h (eq7157 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 6 3 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_3_5_6s r h7)
    (cut4_8_5_us r 3 h13)
    (cut4_5_z_8s r 5 h12)
    (cut6_4_z_us r 4 5 h22)
    (cut6_3_z_us r 4 6 h24)
    (cut6_8_z_us r 4 3 h16)
    (cut6_5_z_8s r 4 h9)
    (cut3_4_6_5s r h8)
    (cut3_6_z_us r 6 4 h19)
    (cut3_8_6_us r 3 h15)
    (cut3_5_6_8s r h6)
    (cut8_4_z_us r 3 5 h21)
    (cut8_6_z_us r 3 4 h18)
    (cut8_3_z_us r 3 6 h23)
    (cut8_5_z_us r 3 8 h20)
    (cut5_4_8_us r 5 h11)
    (cut5_6_8_us r 4 h10)
    (cut5_3_8_6s r h5)
    (cut5_8_z_us r 8 3 h17)

theorem seed28178 (r : Model) : Yes (asgn r) (seeds 28178) :=
  moveClause r 28178 (sparseMask 0xc9010f04af04d904ea05da05ec07450791079e08e308f60909096e0b0b0b59324b32df32e732e932ef33f136af36b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6811 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 6 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_9_us r 4 h11)
    (cut4_3_9_6s r h5)
    (cut4_8_9_us r 3 h9)
    (cut4_9_z_8s r 9 h12)
    (cut6_4_z_9s r 4 h10)
    (cut6_3_z_us r 4 6 h18)
    (cut6_8_z_us r 4 3 h14)
    (cut6_9_z_8s r 4 h8)
    (cut3_4_6_9s r h6)
    (cut3_6_z_us r 6 4 h16)
    (cut3_8_6_us r 3 h13)
    (cut3_9_6_8s r h7)
    (cut8_4_z_9p r 3 h20)
    (cut8_6_z_us r 3 4 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_4_z_up r 8 9 h21)
    (cut9_6_z_up r 8 4 h22)
    (cut9_3_z_up r 8 6 h19)
    (cut9_8_z_up r 8 3 h23)

theorem seed28179 (r : Model) : Yes (asgn r) (seeds 28179) :=
  moveClause r 28179 (sparseMask 0xc900ff04af04ea05b105ec061b06d00745079e095709610b110b59324d32af32b532e332e5337733793593359536b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7158 r) rfl
  let h8 := neg h (eq7157 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 6 3 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_3_5_6s r h7)
    (cut4_9_5_us r 3 h13)
    (cut4_5_z_9s r 5 h12)
    (cut6_4_z_us r 4 5 h19)
    (cut6_3_z_us r 4 6 h20)
    (cut6_9_z_us r 4 3 h16)
    (cut6_5_z_9s r 4 h9)
    (cut3_4_6_5s r h8)
    (cut3_6_z_us r 6 4 h18)
    (cut3_9_6_us r 3 h15)
    (cut3_5_6_9s r h6)
    (cut9_4_z_up r 3 5 h22)
    (cut9_6_z_up r 3 4 h24)
    (cut9_3_z_up r 3 6 h21)
    (cut9_5_z_up r 3 9 h23)
    (cut5_4_9_us r 5 h11)
    (cut5_6_9_us r 4 h10)
    (cut5_3_9_6s r h5)
    (cut5_9_z_us r 9 3 h17)

theorem seed28180 (r : Model) : Yes (asgn r) (seeds 28180) :=
  moveClause r 28180 (sparseMask 0xc900ff04af05b10621074509bf09c70b150b59324f32af32b732f332f5338b338d3593359536c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7158 r) rfl
  let h8 := neg h (eq7157 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 6 3 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h14)
    (cut4_3_5_6s r h7)
    (cut4_10_5_us r 3 h13)
    (cut4_5_z_10s r 5 h12)
    (cut6_4_z_us r 4 5 h19)
    (cut6_3_z_us r 4 6 h20)
    (cut6_10_z_us r 4 3 h16)
    (cut6_5_z_10s r 4 h9)
    (cut3_4_6_5s r h8)
    (cut3_6_z_us r 6 4 h18)
    (cut3_10_6_us r 3 h15)
    (cut3_5_6_10s r h6)
    (cut10_4_z_up r 3 5)
    (cut10_6_z_up r 3 4)
    (cut10_3_z_up r 3 6)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_us r 5 h11)
    (cut5_6_10_us r 4 h10)
    (cut5_3_10_6s r h5)
    (cut5_10_z_us r 10 3 h17)

theorem seed28181 (r : Model) : Yes (asgn r) (seeds 28181) :=
  moveClause r 28181 (sparseMask 0xc9010f04af0745090f09c70b150b59324f32e732e932f13301341136b336b536cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7302 r) rfl
  let h7 := neg h (eq7301 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 6 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_9_us r 4 h12)
    (cut4_3_9_6s r h6)
    (cut4_10_9_us r 3 h10)
    (cut4_9_z_10s r 9 h9)
    (cut6_4_z_9s r 4 h11)
    (cut6_3_z_us r 4 6 h16)
    (cut6_10_z_us r 4 3 h14)
    (cut6_9_z_10s r 4 h8)
    (cut3_4_6_9s r h7)
    (cut3_6_z_us r 6 4 h15)
    (cut3_10_6_us r 3 h13)
    (cut3_9_6_10s r h5)
    (cut10_4_z_up r 3 9)
    (cut10_6_z_up r 3 4)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed28182 (r : Model) : Yes (asgn r) (seeds 28182) :=
  moveClause r 28182 (sparseMask 0x113013101df0299069b076f09b509c70a4d0b5930e3310b3121312532f732f9334d3537353936ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 6 5 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h11)
    (cut4_5_10_6s r h6)
    (cut4_1_10_5s r h7)
    (cut4_10_z_us r 10 1 h17)
    (cut6_4_z_10s r 4 h10)
    (cut6_5_z_us r 4 6 h19)
    (cut6_1_z_us r 4 5 h20)
    (cut6_10_z_us r 4 1 h16)
    (cut5_4_6_10s r h5)
    (cut5_6_z_us r 6 4 h18)
    (cut5_1_6_us r 5 h12)
    (cut5_10_6_us r 1 h9)
    (cut1_4_5_10s r h8)
    (cut1_6_5_us r 4 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_10_5_us r 1 h14)
    (cut10_4_z_up r 1 10)
    (cut10_6_z_up r 1 4)
    (cut10_5_z_up r 1 6)
    (cut10_1_z_up r 1 5)

theorem seed28183 (r : Model) : Yes (asgn r) (seeds 28183) :=
  moveClause r 28183 (sparseMask 0x52105ec0609069b06af06d0076f0781079e07b1083d0856090509690b5932cf32e732e932ed334133e335e936e336e536f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7326 r) rfl
  let h7 := neg h (eq7325 r) rfl
  let h8 := neg h (eq7200 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6816 r) rfl
  let h13 := neg h (eq6815 r) rfl
  let h14 := neg h (eq6803 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 4 6 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_9_us r 4 h13)
    (cut4_5_9_6s r h7)
    (cut4_7_9_5s r h8)
    (cut4_9_z_7s r 9 h14)
    (cut6_4_z_9s r 4 h12)
    (cut6_5_z_us r 4 6 h20)
    (cut6_7_z_us r 4 5 h16)
    (cut6_9_z_7s r 4 h9)
    (cut5_4_6_9s r h6)
    (cut5_6_z_us r 6 4 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_9_6_7s r h5)
    (cut7_4_z_9s r 5 h11)
    (cut7_6_z_us r 5 4 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_9_z_us r 5 7 h15)
    (cut9_4_z_up r 7 9 h21)
    (cut9_6_z_up r 7 4 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut9_7_z_up r 7 5 h24)

theorem seed28184 (r : Model) : Yes (asgn r) (seeds 28184) :=
  moveClause r 28184 (sparseMask 0x51b05db060f06af06c10781079107b5083d084b086508e308ef0b5932b332d732d932dd334133513353335736dd37c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq7322 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6807 r) rfl
  let h15 := neg h (eq6789 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq751 r) rfl
  fiveTest r.q 4 6 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h14)
    (cut4_7_8_6s r h7)
    (cut4_5_8_7s r h6)
    (cut4_8_z_5s r 8 h15)
    (cut6_4_z_8s r 4 h13)
    (cut6_7_z_us r 4 6 h19)
    (cut6_5_z_7s r 4 h9)
    (cut6_8_z_us r 4 5 h17)
    (cut7_4_z_8s r 6 h12)
    (cut7_6_z_us r 6 4 h21)
    (cut7_5_z_us r 6 7 h23)
    (cut7_8_z_us r 6 5 h16)
    (cut5_4_7_8s r h5)
    (cut5_6_7_us r 4 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_8_7_us r 5 h8)
    (cut8_4_z_us r 5 8 h24)
    (cut8_6_z_us r 5 4 h20)
    (cut8_7_z_us r 5 6 h18)
    (cut8_5_z_us r 5 7 h22)

theorem seed28185 (r : Model) : Yes (asgn r) (seeds 28185) :=
  moveClause r 28185 (sparseMask 0x527060f06af078107b5083d097109c709cd0b5932b732f732f932fd334133513353335f36f137db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7332 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6823 r) rfl
  let h15 := neg h (eq6791 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 4 6 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h14)
    (cut4_7_10_6s r h7)
    (cut4_5_10_7s r h6)
    (cut4_10_z_5s r 10 h15)
    (cut6_4_z_10s r 4 h13)
    (cut6_7_z_us r 4 6 h18)
    (cut6_5_z_7s r 4 h9)
    (cut6_10_z_us r 4 5 h17)
    (cut7_4_z_10s r 6 h12)
    (cut7_6_z_us r 6 4 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_10_z_us r 6 5 h16)
    (cut5_4_7_10s r h5)
    (cut5_6_7_us r 4 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_10_7_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut10_7_z_up r 5 6)
    (cut10_5_z_up r 5 7)

theorem seed28186 (r : Model) : Yes (asgn r) (seeds 28186) :=
  moveClause r 28186 (sparseMask 0x5270781079e07b5083d085609050969098109ca0b5932f132f732f932fd33e3340336f137e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7332 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6820 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 6 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h11)
    (cut4_7_10_6s r h6)
    (cut4_9_10_7s r h5)
    (cut4_10_z_9s r 10 h12)
    (cut6_4_z_10s r 4 h10)
    (cut6_7_z_us r 4 6 h14)
    (cut6_9_z_7s r 4 h8)
    (cut6_10_z_9s r 4 h7)
    (cut7_4_z_10s r 6 h9)
    (cut7_6_z_us r 6 4 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_10_z_9p r 6 h18)
    (cut9_4_z_10p r 7)
    (cut9_6_z_up r 7 4 h16)
    (cut9_7_z_up r 7 6 h17)
    (cut9_10_z_up r 7 9)
    (cut10_4_z_up r 9 10)
    (cut10_6_z_up r 9 4)
    (cut10_7_z_up r 9 6)
    (cut10_9_z_up r 9 7)

theorem seed28187 (r : Model) : Yes (asgn r) (seeds 28187) :=
  moveClause r 28187 (sparseMask 0x52705d8061506c10791086908e3097109c709d00b5932b732f732f9334533633365337336f338833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7333 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6823 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h13)
    (cut4_8_10_6s r h7)
    (cut4_5_10_8s r h6)
    (cut4_10_z_5s r 10 h14)
    (cut6_4_z_10s r 4 h12)
    (cut6_8_z_us r 4 6 h16)
    (cut6_5_z_8s r 4 h9)
    (cut6_10_z_us r 4 5 h15)
    (cut8_4_z_10p r 6 h19)
    (cut8_6_z_us r 6 4 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_10_z_up r 6 5 h20)
    (cut5_4_8_10s r h5)
    (cut5_6_8_us r 4 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed28188 (r : Model) : Yes (asgn r) (seeds 28188) :=
  moveClause r 28188 (sparseMask 0x52105c605da05ec0791079e07bb084b0856086908e308ef08f609050968096e0b5932cf32e732e933e333eb33ed36e9387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7328 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 6 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_9_us r 4 h11)
    (cut4_8_9_6s r h6)
    (cut4_7_9_8s r h5)
    (cut4_9_z_7s r 9 h12)
    (cut6_4_z_9s r 4 h10)
    (cut6_8_z_us r 4 6 h14)
    (cut6_7_z_8s r 4 h8)
    (cut6_9_z_7s r 4 h9)
    (cut8_4_z_9p r 6 h18)
    (cut8_6_z_us r 6 4 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut7_4_8_9p r h17)
    (cut7_6_8_us r 4 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_4_z_up r 7 9 h19)
    (cut9_6_z_up r 7 4 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed28189 (r : Model) : Yes (asgn r) (seeds 28189) :=
  moveClause r 28189 (sparseMask 0x52705c405d8079107bb084b086908e308ef097909cc09d00b5932d132f732f933e733eb33ed36f3388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7333 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h11)
    (cut4_8_10_6s r h6)
    (cut4_7_10_8s r h5)
    (cut4_10_z_7s r 10 h12)
    (cut6_4_z_10s r 4 h10)
    (cut6_8_z_us r 4 6 h14)
    (cut6_7_z_8s r 4 h8)
    (cut6_10_z_7s r 4 h9)
    (cut8_4_z_10p r 6 h18)
    (cut8_6_z_us r 6 4 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut7_4_8_10p r h17)
    (cut7_6_8_us r 4 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_4_z_up r 7 10)
    (cut10_6_z_up r 7 4)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)

theorem seed28190 (r : Model) : Yes (asgn r) (seeds 28190) :=
  moveClause r 28190 (sparseMask 0x52705d80791079e086908e308f60909096e09810b5932f132f732f933f1340336f3388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7333 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 4 6 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h10)
    (cut4_8_10_6s r h6)
    (cut4_9_10_8s r h5)
    (cut4_10_z_9s r 10 h11)
    (cut6_4_z_10s r 4 h9)
    (cut6_8_z_us r 4 6 h12)
    (cut6_9_z_8s r 4 h8)
    (cut6_10_z_9s r 4 h7)
    (cut8_4_z_10p r 6 h14)
    (cut8_6_z_us r 6 4 h13)
    (cut8_9_z_up r 6 8 h17)
    (cut8_10_z_9p r 6)
    (cut9_4_z_10p r 8)
    (cut9_6_z_up r 8 4 h15)
    (cut9_8_z_up r 8 6 h16)
    (cut9_10_z_up r 8 9)
    (cut10_4_z_up r 9 10)
    (cut10_6_z_up r 9 4)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)

theorem seed28191 (r : Model) : Yes (asgn r) (seeds 28191) :=
  moveClause r 28191 (sparseMask 0x52105da0791086908e3090f097d09d00b5932e732e9330133f5341136e93881) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7328 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_9_us r 4 h11)
    (cut4_8_9_6s r h6)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h9)
    (cut6_4_z_9s r 4 h10)
    (cut6_8_z_us r 4 6 h12)
    (cut6_10_z_8s r 4 h8)
    (cut6_9_z_10s r 4 h7)
    (cut8_4_z_9p r 6 h14)
    (cut8_6_z_us r 6 4 h13)
    (cut8_10_z_up r 6 8 h15)
    (cut8_9_z_10p r 6)
    (cut10_4_z_up r 8 9)
    (cut10_6_z_up r 8 4)
    (cut10_8_z_up r 8 6)
    (cut10_9_z_up r 8 10)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)

theorem seed28192 (r : Model) : Yes (asgn r) (seeds 28192) :=
  moveClause r 28192 (sparseMask 0x527061b06d0079e09010961097109c70b5932b732f732f9334933773379338736f538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7334 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6823 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 4 6 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h13)
    (cut4_9_10_6s r h7)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h14)
    (cut6_4_z_10s r 4 h12)
    (cut6_9_z_us r 4 6 h16)
    (cut6_5_z_9s r 4 h9)
    (cut6_10_z_us r 4 5 h15)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h18)
    (cut9_5_z_up r 6 9 h17)
    (cut9_10_z_up r 6 5)
    (cut5_4_9_10s r h5)
    (cut5_6_9_us r 4 h10)
    (cut5_9_z_6s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut10_9_z_up r 5 6)
    (cut10_5_z_up r 5 9)

theorem seed28193 (r : Model) : Yes (asgn r) (seeds 28193) :=
  moveClause r 28193 (sparseMask 0x50905b105ec060f06d0079e07c108560901096109690b5932af32c532c732ed33513353337d337f33f933fb35d335e936f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq646 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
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
  fiveTest r.q 4 6 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h17)
    (cut4_9_5_6s r h7)
    (cut4_7_5_9s r h6)
    (cut4_5_z_7s r 5 h16)
    (cut6_4_z_us r 4 5 h20)
    (cut6_9_z_us r 4 6 h19)
    (cut6_7_z_9s r 4 h9)
    (cut6_5_z_7s r 4 h12)
    (cut9_4_z_up r 6 5 h21)
    (cut9_6_z_up r 6 4 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_5_z_up r 6 7 h22)
    (cut7_4_9_us r 5 h14)
    (cut7_6_9_us r 4 h8)
    (cut7_9_z_us r 9 6 h18)
    (cut7_5_9_us r 7 h10)
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_9_7_6s r h5)
    (cut5_7_z_9s r 7 h11)

theorem seed28194 (r : Model) : Yes (asgn r) (seeds 28194) :=
  moveClause r 28194 (sparseMask 0x51b05c605db05ec0791079e07c1084a0856086d08ee08f6090109610969096e0b5932cd32d732d933df33f933fb36df387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7323 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 6 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h11)
    (cut4_9_8_6s r h6)
    (cut4_7_8_9s r h5)
    (cut4_8_z_7s r 8 h12)
    (cut6_4_z_8s r 4 h10)
    (cut6_9_z_us r 4 6 h14)
    (cut6_7_z_9s r 4 h8)
    (cut6_8_z_7s r 4 h9)
    (cut9_4_z_up r 6 8 h18)
    (cut9_6_z_up r 6 4 h19)
    (cut9_7_z_up r 6 9 h21)
    (cut9_8_z_up r 6 7 h23)
    (cut7_4_9_8p r h17)
    (cut7_6_9_us r 4 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_4_z_us r 7 8 h16)
    (cut8_6_z_us r 7 4 h15)
    (cut8_9_z_up r 7 6 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed28195 (r : Model) : Yes (asgn r) (seeds 28195) :=
  moveClause r 28195 (sparseMask 0x52705c2079e07c10856090109610969097909ca0b5932d132f732f933e733f933fb36f538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7334 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 6 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h11)
    (cut4_9_10_6s r h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h12)
    (cut6_4_z_10s r 4 h10)
    (cut6_9_z_us r 4 6 h14)
    (cut6_7_z_9s r 4 h8)
    (cut6_10_z_7s r 4 h9)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut7_4_9_10p r h15)
    (cut7_6_9_us r 4 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_4_z_up r 7 10)
    (cut10_6_z_up r 7 4)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed28196 (r : Model) : Yes (asgn r) (seeds 28196) :=
  moveClause r 28196 (sparseMask 0x51505da05ec0790079e07bb084a0856087308ee08f6090109610968096e0b5932c932cb32db32dd33eb33ed33ff36d537d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6801 r) rfl
  let h13 := neg h (eq6800 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 6 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_7_us r 4 h13)
    (cut4_9_7_6s r h6)
    (cut4_8_7_9s r h5)
    (cut4_7_z_8s r 7 h11)
    (cut6_4_z_7s r 4 h12)
    (cut6_9_z_us r 4 6 h14)
    (cut6_8_z_9s r 4 h7)
    (cut6_7_z_8s r 4 h9)
    (cut9_4_z_up r 6 7 h16)
    (cut9_6_z_up r 6 4 h18)
    (cut9_8_z_up r 6 9 h22)
    (cut9_7_z_up r 6 8 h20)
    (cut8_4_9_up r 7 h15)
    (cut8_6_9_up r 4 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_4_8_us r 7 h10)
    (cut7_6_8_us r 4 h8)
    (cut7_9_8_up r 6 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed28197 (r : Model) : Yes (asgn r) (seeds 28197) :=
  moveClause r 28197 (sparseMask 0x5270790079e087308f609010961096e097d0b5932e132f732f933f533ff36f538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7334 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 4 6 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_10_us r 4 h10)
    (cut4_9_10_6s r h6)
    (cut4_8_10_9s r h5)
    (cut4_10_z_8s r 10 h11)
    (cut6_4_z_10s r 4 h9)
    (cut6_9_z_us r 4 6 h12)
    (cut6_8_z_9s r 4 h7)
    (cut6_10_z_8s r 4 h8)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h14)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut8_4_9_10p r )
    (cut8_6_9_up r 4 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut8_10_9_up r 8)
    (cut10_4_z_up r 8 10)
    (cut10_6_z_up r 8 4)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)

theorem seed28198 (r : Model) : Yes (asgn r) (seeds 28198) :=
  moveClause r 28198 (sparseMask 0x51505ec079e07c7090109610966098109ca0b5932c932cb32fb32fd34033407340936d537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6801 r) rfl
  let h13 := neg h (eq6800 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 6 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_7_us r 4 h13)
    (cut4_9_7_6s r h6)
    (cut4_10_7_9s r h5)
    (cut4_7_z_10s r 7 h11)
    (cut6_4_z_7s r 4 h12)
    (cut6_9_z_us r 4 6 h14)
    (cut6_10_z_9s r 4 h9)
    (cut6_7_z_10s r 4 h8)
    (cut9_4_z_up r 6 7 h15)
    (cut9_6_z_up r 6 4 h16)
    (cut9_10_z_up r 6 9)
    (cut9_7_z_10p r 6)
    (cut10_4_z_up r 9 7)
    (cut10_6_z_up r 9 4)
    (cut10_9_z_up r 9 6)
    (cut10_7_z_up r 9 10)
    (cut7_4_10_us r 7 h10)
    (cut7_6_10_us r 4 h7)
    (cut7_9_10_up r 6 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed28199 (r : Model) : Yes (asgn r) (seeds 28199) :=
  moveClause r 28199 (sparseMask 0x51b05db062106be0791086508e3097509c709d00b5932b332d732d9334d338b338d339736e138833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7324 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6808 r) rfl
  let h13 := neg h (eq6807 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h13)
    (cut4_10_8_6s r h7)
    (cut4_5_8_10s r h6)
    (cut4_8_z_5s r 8 h14)
    (cut6_4_z_8s r 4 h12)
    (cut6_10_z_us r 4 6 h15)
    (cut6_5_z_10s r 4 h9)
    (cut6_8_z_us r 4 5 h16)
    (cut10_4_z_up r 6 8)
    (cut10_6_z_up r 6 4)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut5_4_10_8s r h5)
    (cut5_6_10_us r 4 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_4_z_us r 5 8 h18)
    (cut8_6_z_us r 5 4 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed28200 (r : Model) : Yes (asgn r) (seeds 28200) :=
  moveClause r 28200 (sparseMask 0x50905b1060f07c7097509c709cd0b5932af32c532c732fd33513353339133933407340935d535f136fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq646 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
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
  fiveTest r.q 4 6 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_5_us r 4 h17)
    (cut4_10_5_6s r h7)
    (cut4_7_5_10s r h6)
    (cut4_5_z_7s r 5 h16)
    (cut6_4_z_us r 4 5 h20)
    (cut6_10_z_us r 4 6 h19)
    (cut6_7_z_10s r 4 h9)
    (cut6_5_z_7s r 4 h12)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut7_4_10_us r 5 h14)
    (cut7_6_10_us r 4 h8)
    (cut7_10_z_us r 10 6 h18)
    (cut7_5_10_us r 7 h10)
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_10_7_6s r h5)
    (cut5_7_z_10s r 7 h11)

theorem seed28201 (r : Model) : Yes (asgn r) (seeds 28201) :=
  moveClause r 28201 (sparseMask 0x51b05c405db079107c70848086d08ec097509c709cd09d00b5932cd32d732d933df3407340936e1388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_8_us r 4 h11)
    (cut4_10_8_6s r h6)
    (cut4_7_8_10s r h5)
    (cut4_8_z_7s r 8 h12)
    (cut6_4_z_8s r 4 h10)
    (cut6_10_z_us r 4 6 h14)
    (cut6_7_z_10s r 4 h8)
    (cut6_8_z_7s r 4 h9)
    (cut10_4_z_up r 6 8)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut7_4_10_8p r h17)
    (cut7_6_10_us r 4 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_4_z_us r 7 8 h16)
    (cut8_6_z_us r 7 4 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed28202 (r : Model) : Yes (asgn r) (seeds 28202) :=
  moveClause r 28202 (sparseMask 0x52105c205ec079e07c709050966097509c709cd0b5932cf32e732e933e33407340936eb38e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 4 6 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_6_9_us r 4 h11)
    (cut4_10_9_6s r h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h12)
    (cut6_4_z_9s r 4 h10)
    (cut6_10_z_us r 4 6 h14)
    (cut6_7_z_10s r 4 h8)
    (cut6_9_z_7s r 4 h9)
    (cut10_4_z_up r 6 9)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut7_4_10_9p r h15)
    (cut7_6_10_us r 4 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_4_z_up r 7 9 h16)
    (cut9_6_z_up r 7 4 h17)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)

theorem seed28203 (r : Model) : Yes (asgn r) (seeds 28203) :=
  moveClause r 28203 (sparseMask 0x51505d8078e07bb0848087908ec097509c709cc09d00b5932c932cb32db32dd33eb33ed340d36d737e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6801 r) rfl
  let h13 := neg h (eq6800 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 6 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_6_7_us r 4 h13)
    (cut4_10_7_6s r h6)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h11)
    (cut6_4_z_7s r 4 h12)
    (cut6_10_z_us r 4 6 h14)
    (cut6_8_z_10s r 4 h7)
    (cut6_7_z_8s r 4 h9)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut8_4_10_up r 7 h15)
    (cut8_6_10_up r 4 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_4_8_us r 7 h10)
    (cut7_6_8_us r 4 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed28204 (r : Model) : Yes (asgn r) (seeds 28204) :=
  moveClause r 28204 (sparseMask 0x4100ff0145018f02af059905c70625068506af07cb07df082d0a4f0b630b813087308d30b730b93161316532b134fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7082 r) rfl
  let h6 := neg h (eq7081 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 7 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_1_5_7s r h5)
    (cut4_0_5_us r 1 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_1_z_us r 4 7 h22)
    (cut7_0_z_us r 4 1 h23)
    (cut7_5_z_us r 4 0 h17)
    (cut1_4_7_5s r h6)
    (cut1_7_z_us r 7 4 h15)
    (cut1_0_7_us r 1 h12)
    (cut1_5_7_us r 0 h9)
    (cut0_4_z_5s r 1 h11)
    (cut0_7_z_us r 1 4 h16)
    (cut0_1_z_7s r 1 h13)
    (cut0_5_z_us r 1 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_7_z_us r 0 4 h14)
    (cut5_1_z_7s r 0 h8)
    (cut5_0_z_us r 0 1 h24)

theorem seed28205 (r : Model) : Yes (asgn r) (seeds 28205) :=
  moveClause r 28205 (sparseMask 0x4100ff02af038f03bd059905c70655068506af07df07f3082d09e30a8b0b6330d930dd316131653251325332b134fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7082 r) rfl
  let h6 := neg h (eq7081 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_1_5_7s r h5)
    (cut4_2_5_us r 1 h12)
    (cut4_5_z_us r 5 2 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_1_z_us r 4 7 h24)
    (cut7_2_z_us r 4 1 h22)
    (cut7_5_z_us r 4 2 h17)
    (cut1_4_7_5s r h6)
    (cut1_7_z_us r 7 4 h16)
    (cut1_2_7_us r 1 h9)
    (cut1_5_7_us r 2 h11)
    (cut2_4_z_5s r 1 h13)
    (cut2_7_z_us r 1 4 h15)
    (cut2_1_z_7s r 1 h8)
    (cut2_5_z_us r 1 2 h19)
    (cut5_4_z_us r 2 5 h21)
    (cut5_7_z_us r 2 4 h14)
    (cut5_1_z_7s r 2 h10)
    (cut5_2_z_us r 2 1 h23)

theorem seed28206 (r : Model) : Yes (asgn r) (seeds 28206) :=
  moveClause r 28206 (sparseMask 0x4100ff02af049704c5059905c7066d068506af07df0807082d09f90aed0b633151315531613165322f323132b134fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7082 r) rfl
  let h6 := neg h (eq7081 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_1_5_7s r h5)
    (cut4_3_5_us r 1 h8)
    (cut4_5_z_us r 5 3 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_1_z_us r 4 7 h24)
    (cut7_3_z_us r 4 1 h22)
    (cut7_5_z_us r 4 3 h17)
    (cut1_4_7_5s r h6)
    (cut1_7_z_us r 7 4 h16)
    (cut1_3_7_us r 1 h13)
    (cut1_5_7_us r 3 h11)
    (cut3_4_z_5s r 1 h9)
    (cut3_7_z_us r 1 4 h15)
    (cut3_1_z_7s r 1 h12)
    (cut3_5_z_us r 1 3 h19)
    (cut5_4_z_us r 3 5 h21)
    (cut5_7_z_us r 3 4 h14)
    (cut5_1_z_7s r 3 h10)
    (cut5_3_z_us r 3 1 h23)

theorem seed28207 (r : Model) : Yes (asgn r) (seeds 28207) :=
  moveClause r 28207 (sparseMask 0x4100ff02af05b105c70609069b06af076f078107df083d0a2b0b633169316d32af32b132b932bb334134fb34fd36033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq7082 r) rfl
  let h8 := neg h (eq7081 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 1 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h12)
    (cut4_1_5_7s r h7)
    (cut4_6_5_us r 1 h13)
    (cut4_5_z_6s r 5 h11)
    (cut7_4_z_us r 4 5 h22)
    (cut7_1_z_us r 4 7 h24)
    (cut7_6_z_us r 4 1 h18)
    (cut7_5_z_us r 4 6 h20)
    (cut1_4_7_5s r h8)
    (cut1_7_z_us r 7 4 h17)
    (cut1_6_7_us r 1 h15)
    (cut1_5_7_6s r h6)
    (cut6_4_z_us r 1 5 h23)
    (cut6_7_z_us r 1 4 h16)
    (cut6_1_z_7s r 1 h14)
    (cut6_5_z_us r 1 6 h21)
    (cut5_4_6_us r 5 h10)
    (cut5_7_6_us r 4 h9)
    (cut5_1_6_7s r h5)
    (cut5_6_z_us r 6 1 h19)

theorem seed28208 (r : Model) : Yes (asgn r) (seeds 28208) :=
  moveClause r 28208 (sparseMask 0x4100ff02af02c305c705db061506c107df084b08d508ef0a410b63317532b132b332d332d53369336b34fb34fd371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7082 r) rfl
  let h8 := neg h (eq7081 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 1 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_1_5_7s r h7)
    (cut4_8_5_us r 1 h13)
    (cut4_5_z_8s r 5 h12)
    (cut7_4_z_us r 4 5 h22)
    (cut7_1_z_us r 4 7 h24)
    (cut7_8_z_us r 4 1 h16)
    (cut7_5_z_8s r 4 h9)
    (cut1_4_7_5s r h8)
    (cut1_7_z_us r 7 4 h19)
    (cut1_8_7_us r 1 h15)
    (cut1_5_7_8s r h6)
    (cut8_4_z_us r 1 5 h21)
    (cut8_7_z_us r 1 4 h18)
    (cut8_1_z_us r 1 7 h23)
    (cut8_5_z_us r 1 8 h20)
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h10)
    (cut5_1_8_7s r h5)
    (cut5_8_z_us r 8 1 h17)

theorem seed28209 (r : Model) : Yes (asgn r) (seeds 28209) :=
  moveClause r 28209 (sparseMask 0x4100ff02af02d405c705ec061b06d007df0856095709690a490b63317f32b132b532e332e5337d337f34fb34fd37333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq7082 r) rfl
  let h8 := neg h (eq7081 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 7 1 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_1_5_7s r h7)
    (cut4_9_5_us r 1 h13)
    (cut4_5_z_9s r 5 h12)
    (cut7_4_z_us r 4 5 h19)
    (cut7_1_z_us r 4 7 h20)
    (cut7_9_z_us r 4 1 h16)
    (cut7_5_z_9s r 4 h9)
    (cut1_4_7_5s r h8)
    (cut1_7_z_us r 7 4 h18)
    (cut1_9_7_us r 1 h15)
    (cut1_5_7_9s r h6)
    (cut9_4_z_up r 1 5 h22)
    (cut9_7_z_up r 1 4 h24)
    (cut9_1_z_up r 1 7 h21)
    (cut9_5_z_up r 1 9 h23)
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h10)
    (cut5_1_9_7s r h5)
    (cut5_9_z_us r 9 1 h17)

theorem seed28210 (r : Model) : Yes (asgn r) (seeds 28210) :=
  moveClause r 28210 (sparseMask 0x9300ff0145018f03bd059905c70625068506af07cb07f3082d09d10b630b813089308f30b730b93163316732b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 7 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_2_5_7s r h5)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_0_z_us r 4 2 h23)
    (cut7_5_z_us r 4 0 h17)
    (cut2_4_7_5s r h6)
    (cut2_7_z_us r 7 4 h15)
    (cut2_0_7_us r 2 h12)
    (cut2_5_7_us r 0 h9)
    (cut0_4_z_5s r 2 h11)
    (cut0_7_z_us r 2 4 h16)
    (cut0_2_z_7s r 2 h13)
    (cut0_5_z_us r 2 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_7_z_us r 0 4 h14)
    (cut5_2_z_7s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed28211 (r : Model) : Yes (asgn r) (seeds 28211) :=
  moveClause r 28211 (sparseMask 0x930103016d018f03bd05b105c70703075b078107cb07f3083d09d10b630bc73089308f30bb30bd316b316f32bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 4 7 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h7)
    (cut4_2_6_7s r h5)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut7_4_z_us r 4 6 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_0_z_us r 4 2 h23)
    (cut7_6_z_us r 4 0 h17)
    (cut2_4_7_6s r h6)
    (cut2_7_z_us r 7 4 h15)
    (cut2_0_7_us r 2 h12)
    (cut2_6_7_us r 0 h9)
    (cut0_4_z_6s r 2 h11)
    (cut0_7_z_us r 2 4 h16)
    (cut0_2_z_7s r 2 h13)
    (cut0_6_z_us r 2 0 h19)
    (cut6_4_z_us r 0 6 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut6_2_z_7s r 0 h8)
    (cut6_0_z_us r 0 2 h24)

theorem seed28212 (r : Model) : Yes (asgn r) (seeds 28212) :=
  moveClause r 28212 (sparseMask 0x9300ff028102af03bd059905c7063d068506af07df07f3082d0a1d0a5f0b6330d730db316331673251325332b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 7 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_2_5_7s r h5)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_1_z_us r 4 2 h23)
    (cut7_5_z_us r 4 1 h17)
    (cut2_4_7_5s r h6)
    (cut2_7_z_us r 7 4 h15)
    (cut2_1_7_us r 2 h8)
    (cut2_5_7_us r 1 h11)
    (cut1_4_z_5s r 2 h13)
    (cut1_7_z_us r 2 4 h16)
    (cut1_2_z_7s r 2 h9)
    (cut1_5_z_us r 2 1 h19)
    (cut5_4_z_us r 1 5 h21)
    (cut5_7_z_us r 1 4 h14)
    (cut5_2_z_7s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed28213 (r : Model) : Yes (asgn r) (seeds 28213) :=
  moveClause r 28213 (sparseMask 0x930103029902af03bd05b105c70719075b078107df07f3083d0a2b0a5f0b633119311d316b316f3251325332bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 7 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h7)
    (cut4_2_6_7s r h5)
    (cut4_1_6_us r 2 h12)
    (cut4_6_z_us r 6 1 h18)
    (cut7_4_z_us r 4 6 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_1_z_us r 4 2 h23)
    (cut7_6_z_us r 4 1 h17)
    (cut2_4_7_6s r h6)
    (cut2_7_z_us r 7 4 h15)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h11)
    (cut1_4_z_6s r 2 h13)
    (cut1_7_z_us r 2 4 h16)
    (cut1_2_z_7s r 2 h9)
    (cut1_6_z_us r 2 1 h19)
    (cut6_4_z_us r 1 6 h21)
    (cut6_7_z_us r 1 4 h14)
    (cut6_2_z_7s r 1 h10)
    (cut6_1_z_us r 1 2 h24)

theorem seed28214 (r : Model) : Yes (asgn r) (seeds 28214) :=
  moveClause r 28214 (sparseMask 0x93011302af03bd07df07f3099109b509cd0a4d0a5f0b63318b320332073251325332fb32fd37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h8)
    (cut4_2_10_7s r h5)
    (cut4_1_10_us r 2 h11)
    (cut4_10_z_us r 10 1 h15)
    (cut7_4_z_10s r 4 h7)
    (cut7_2_z_us r 4 7 h19)
    (cut7_1_z_us r 4 2 h20)
    (cut7_10_z_us r 4 1 h14)
    (cut2_4_7_10s r h6)
    (cut2_7_z_us r 7 4 h17)
    (cut2_1_7_us r 2 h9)
    (cut2_10_7_us r 1 h13)
    (cut1_4_z_10s r 2 h12)
    (cut1_7_z_us r 2 4 h18)
    (cut1_2_z_7s r 2 h10)
    (cut1_10_z_us r 2 1 h16)
    (cut10_4_z_up r 1 10)
    (cut10_7_z_up r 1 4)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed28215 (r : Model) : Yes (asgn r) (seeds 28215) :=
  moveClause r 28215 (sparseMask 0x9300ff03bd049704c5059905c7066d068506af07f30807082d0a6d0aed0b633153315731633167322f323132b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 4 7 2 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_2_5_7s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_2_z_us r 4 7 h24)
    (cut7_3_z_us r 4 2 h22)
    (cut7_5_z_us r 4 3 h17)
    (cut2_4_7_5s r h6)
    (cut2_7_z_us r 7 4 h16)
    (cut2_3_7_us r 2 h13)
    (cut2_5_7_us r 3 h11)
    (cut3_4_z_5s r 2 h9)
    (cut3_7_z_us r 2 4 h15)
    (cut3_2_z_7s r 2 h12)
    (cut3_5_z_us r 2 3 h19)
    (cut5_4_z_us r 3 5 h21)
    (cut5_7_z_us r 3 4 h14)
    (cut5_2_z_7s r 3 h10)
    (cut5_3_z_us r 3 2 h23)

theorem seed28216 (r : Model) : Yes (asgn r) (seeds 28216) :=
  moveClause r 28216 (sparseMask 0x9300ff03bd05b105c70609069b06af076f078107f3083d0a970b63316b316f32af32b132b932bb33413557355936573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 4 7 2 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h12)
    (cut4_2_5_7s r h7)
    (cut4_6_5_us r 2 h13)
    (cut4_5_z_6s r 5 h11)
    (cut7_4_z_us r 4 5 h22)
    (cut7_2_z_us r 4 7 h24)
    (cut7_6_z_us r 4 2 h18)
    (cut7_5_z_us r 4 6 h20)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h17)
    (cut2_6_7_us r 2 h15)
    (cut2_5_7_6s r h6)
    (cut6_4_z_us r 2 5 h23)
    (cut6_7_z_us r 2 4 h16)
    (cut6_2_z_7s r 2 h14)
    (cut6_5_z_us r 2 6 h21)
    (cut5_4_6_us r 5 h10)
    (cut5_7_6_us r 4 h9)
    (cut5_2_6_7s r h5)
    (cut5_6_z_us r 6 2 h19)

theorem seed28217 (r : Model) : Yes (asgn r) (seeds 28217) :=
  moveClause r 28217 (sparseMask 0x9300ff03bd03d105c705db061506c107f3084b08d508ef0aa90b63317732b132b332d332d53369336b35573559375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 4 7 2 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_2_5_7s r h7)
    (cut4_8_5_us r 2 h13)
    (cut4_5_z_8s r 5 h12)
    (cut7_4_z_us r 4 5 h22)
    (cut7_2_z_us r 4 7 h24)
    (cut7_8_z_us r 4 2 h16)
    (cut7_5_z_8s r 4 h9)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h19)
    (cut2_8_7_us r 2 h15)
    (cut2_5_7_8s r h6)
    (cut8_4_z_us r 2 5 h21)
    (cut8_7_z_us r 2 4 h18)
    (cut8_2_z_us r 2 7 h23)
    (cut8_5_z_us r 2 8 h20)
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h10)
    (cut5_2_8_7s r h5)
    (cut5_8_z_us r 8 2 h17)

theorem seed28218 (r : Model) : Yes (asgn r) (seeds 28218) :=
  moveClause r 28218 (sparseMask 0x9300ff03bd03e205c705ec061b06d007f30856095709690aaf0b63318132b132b532e332e5337d337f3557355937733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 7 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_2_5_7s r h7)
    (cut4_9_5_us r 2 h13)
    (cut4_5_z_9s r 5 h12)
    (cut7_4_z_us r 4 5 h19)
    (cut7_2_z_us r 4 7 h20)
    (cut7_9_z_us r 4 2 h16)
    (cut7_5_z_9s r 4 h9)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h18)
    (cut2_9_7_us r 2 h15)
    (cut2_5_7_9s r h6)
    (cut9_4_z_up r 2 5 h22)
    (cut9_7_z_up r 2 4 h24)
    (cut9_2_z_up r 2 7 h21)
    (cut9_5_z_up r 2 9 h23)
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h10)
    (cut5_2_9_7s r h5)
    (cut5_9_z_us r 9 2 h17)

theorem seed28219 (r : Model) : Yes (asgn r) (seeds 28219) :=
  moveClause r 28219 (sparseMask 0x93010303bd03e205c705ec06f9079e07f30856096109690aaf0b63318132bd32c132e732e933f933fb3653365537773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7254 r) rfl
  let h8 := neg h (eq7253 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 7 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h14)
    (cut4_2_6_7s r h7)
    (cut4_9_6_us r 2 h13)
    (cut4_6_z_9s r 6 h12)
    (cut7_4_z_us r 4 6 h19)
    (cut7_2_z_us r 4 7 h20)
    (cut7_9_z_us r 4 2 h16)
    (cut7_6_z_9s r 4 h9)
    (cut2_4_7_6s r h8)
    (cut2_7_z_us r 7 4 h18)
    (cut2_9_7_us r 2 h15)
    (cut2_6_7_9s r h6)
    (cut9_4_z_up r 2 6 h22)
    (cut9_7_z_up r 2 4 h24)
    (cut9_2_z_up r 2 7 h21)
    (cut9_6_z_up r 2 9 h23)
    (cut6_4_9_us r 6 h11)
    (cut6_7_9_us r 4 h10)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h17)

theorem seed28220 (r : Model) : Yes (asgn r) (seeds 28220) :=
  moveClause r 28220 (sparseMask 0x93010b03bd03d003e205da05ec07f3084a0856087308ee08f60969096e0aaf0b63318132db32dd32df32ef375b375d377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 7 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_8_us r 4 h11)
    (cut4_2_8_7s r h6)
    (cut4_9_8_us r 2 h9)
    (cut4_8_z_9s r 8 h8)
    (cut7_4_z_8s r 4 h10)
    (cut7_2_z_us r 4 7 h15)
    (cut7_9_z_us r 4 2 h13)
    (cut7_8_z_9p r 4 h22)
    (cut2_4_7_8s r h7)
    (cut2_7_z_us r 7 4 h14)
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut9_4_z_up r 2 8 h19)
    (cut9_7_z_up r 2 4 h21)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut8_4_9_up r 8 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)

theorem seed28221 (r : Model) : Yes (asgn r) (seeds 28221) :=
  moveClause r 28221 (sparseMask 0x9300ff03bd05c7062107f309bf09cd0ab30b63318b32b132b732f332f5339133933557355937873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 4 7 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_2_5_7s r h7)
    (cut4_10_5_us r 2 h13)
    (cut4_5_z_10s r 5 h12)
    (cut7_4_z_us r 4 5 h19)
    (cut7_2_z_us r 4 7 h20)
    (cut7_10_z_us r 4 2 h16)
    (cut7_5_z_10s r 4 h9)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h18)
    (cut2_10_7_us r 2 h15)
    (cut2_5_7_10s r h6)
    (cut10_4_z_up r 2 5)
    (cut10_7_z_up r 2 4)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h10)
    (cut5_2_10_7s r h5)
    (cut5_10_z_us r 10 2 h17)

theorem seed28222 (r : Model) : Yes (asgn r) (seeds 28222) :=
  moveClause r 28222 (sparseMask 0xcd00ff0145018f04c5059905c70625068506af07cb0807082d09e90b630b81308b309130b730b93259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 4 7 3 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_3_5_7s r h5)
    (cut4_0_5_us r 3 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_0_z_us r 4 3 h23)
    (cut7_5_z_us r 4 0 h17)
    (cut3_4_7_5s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_0_7_us r 3 h12)
    (cut3_5_7_us r 0 h9)
    (cut0_4_z_5s r 3 h11)
    (cut0_7_z_us r 3 4 h16)
    (cut0_3_z_7s r 3 h13)
    (cut0_5_z_us r 3 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_7_z_us r 0 4 h14)
    (cut5_3_z_7s r 0 h8)
    (cut5_0_z_us r 0 3 h24)

theorem seed28223 (r : Model) : Yes (asgn r) (seeds 28223) :=
  moveClause r 28223 (sparseMask 0xcd0103016d018f04c505b105c70703075b078107cb0807083d09e90b630bc7308b309130bb30bd325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1509 r) rfl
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
  fiveTestAlt r.q 4 7 3 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h7)
    (cut4_3_6_7s r h5)
    (cut4_0_6_us r 3 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut7_4_z_us r 4 6 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_0_z_us r 4 3 h23)
    (cut7_6_z_us r 4 0 h17)
    (cut3_4_7_6s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_0_7_us r 3 h12)
    (cut3_6_7_us r 0 h9)
    (cut0_4_z_6s r 3 h11)
    (cut0_7_z_us r 3 4 h16)
    (cut0_3_z_7s r 3 h13)
    (cut0_6_z_us r 3 0 h19)
    (cut6_4_z_us r 0 6 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut6_3_z_7s r 0 h8)
    (cut6_0_z_us r 0 3 h24)

theorem seed28224 (r : Model) : Yes (asgn r) (seeds 28224) :=
  moveClause r 28224 (sparseMask 0xcd00ff028102af04c5059905c7063d068506af07df0807082d0a1d0ac30b6330d730db315131553259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1296 r) rfl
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
  fiveTestAlt r.q 4 7 3 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_3_5_7s r h5)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_1_z_us r 4 3 h23)
    (cut7_5_z_us r 4 1 h17)
    (cut3_4_7_5s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_1_7_us r 3 h10)
    (cut3_5_7_us r 1 h9)
    (cut1_4_z_5s r 3 h13)
    (cut1_7_z_us r 3 4 h16)
    (cut1_3_z_7s r 3 h11)
    (cut1_5_z_us r 3 1 h19)
    (cut5_4_z_us r 1 5 h21)
    (cut5_7_z_us r 1 4 h14)
    (cut5_3_z_7s r 1 h8)
    (cut5_1_z_us r 1 3 h24)

theorem seed28225 (r : Model) : Yes (asgn r) (seeds 28225) :=
  moveClause r 28225 (sparseMask 0xcd0103029902af04c505b105c70719075b078107df0807083d0a2b0ac30b633119311d31513155325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 4 7 3 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h7)
    (cut4_3_6_7s r h5)
    (cut4_1_6_us r 3 h12)
    (cut4_6_z_us r 6 1 h18)
    (cut7_4_z_us r 4 6 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_1_z_us r 4 3 h23)
    (cut7_6_z_us r 4 1 h17)
    (cut3_4_7_6s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_1_7_us r 3 h10)
    (cut3_6_7_us r 1 h9)
    (cut1_4_z_6s r 3 h13)
    (cut1_7_z_us r 3 4 h16)
    (cut1_3_z_7s r 3 h11)
    (cut1_6_z_us r 3 1 h19)
    (cut6_4_z_us r 1 6 h21)
    (cut6_7_z_us r 1 4 h14)
    (cut6_3_z_7s r 1 h8)
    (cut6_1_z_us r 1 3 h24)

theorem seed28226 (r : Model) : Yes (asgn r) (seeds 28226) :=
  moveClause r 28226 (sparseMask 0xcd00ff038f03bd04c5059905c70655068506af07f30807082d0a8b0ad10b6330d930dd315331573259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1351 r) rfl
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
  fiveTestAlt r.q 4 7 3 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h7)
    (cut4_3_5_7s r h5)
    (cut4_2_5_us r 3 h12)
    (cut4_5_z_us r 5 2 h18)
    (cut7_4_z_us r 4 5 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_2_z_us r 4 3 h23)
    (cut7_5_z_us r 4 2 h17)
    (cut3_4_7_5s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_2_7_us r 3 h10)
    (cut3_5_7_us r 2 h9)
    (cut2_4_z_5s r 3 h13)
    (cut2_7_z_us r 3 4 h16)
    (cut2_3_z_7s r 3 h11)
    (cut2_5_z_us r 3 2 h19)
    (cut5_4_z_us r 2 5 h21)
    (cut5_7_z_us r 2 4 h14)
    (cut5_3_z_7s r 2 h8)
    (cut5_2_z_us r 2 3 h24)

theorem seed28227 (r : Model) : Yes (asgn r) (seeds 28227) :=
  moveClause r 28227 (sparseMask 0xcd010303a703bd04c505b105c7072f075b078107f30807083d0a970ad10b63311b311f31533157325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1357 r) rfl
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
  fiveTestAlt r.q 4 7 3 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h7)
    (cut4_3_6_7s r h5)
    (cut4_2_6_us r 3 h12)
    (cut4_6_z_us r 6 2 h18)
    (cut7_4_z_us r 4 6 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_2_z_us r 4 3 h23)
    (cut7_6_z_us r 4 2 h17)
    (cut3_4_7_6s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut3_2_7_us r 3 h10)
    (cut3_6_7_us r 2 h9)
    (cut2_4_z_6s r 3 h13)
    (cut2_7_z_us r 3 4 h16)
    (cut2_3_z_7s r 3 h11)
    (cut2_6_z_us r 3 2 h19)
    (cut6_4_z_us r 2 6 h21)
    (cut6_7_z_us r 2 4 h14)
    (cut6_3_z_7s r 2 h8)
    (cut6_2_z_us r 2 3 h24)

theorem seed28228 (r : Model) : Yes (asgn r) (seeds 28228) :=
  moveClause r 28228 (sparseMask 0xcd010304c504d905c705db06f307910807084b08e308ef0b0b0b63326132bd32bf32d732d933eb33ed36973699379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7288 r) rfl
  let h8 := neg h (eq7287 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6748 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 4 7 3 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h14)
    (cut4_3_6_7s r h7)
    (cut4_8_6_us r 3 h13)
    (cut4_6_z_8s r 6 h12)
    (cut7_4_z_us r 4 6 h22)
    (cut7_3_z_us r 4 7 h24)
    (cut7_8_z_us r 4 3 h16)
    (cut7_6_z_8s r 4 h9)
    (cut3_4_7_6s r h8)
    (cut3_7_z_us r 7 4 h19)
    (cut3_8_7_us r 3 h15)
    (cut3_6_7_8s r h6)
    (cut8_4_z_us r 3 6 h21)
    (cut8_7_z_us r 3 4 h18)
    (cut8_3_z_us r 3 7 h23)
    (cut8_6_z_us r 3 8 h20)
    (cut6_4_8_us r 6 h11)
    (cut6_7_8_us r 4 h10)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h17)

theorem seed28229 (r : Model) : Yes (asgn r) (seeds 28229) :=
  moveClause r 28229 (sparseMask 0xcd00ff04c504ea05c705ec061b06d008070856095709690b110b63326332b132b532e332e5337d337f359f35a137a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq7164 r) rfl
  let h8 := neg h (eq7163 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 7 3 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_3_5_7s r h7)
    (cut4_9_5_us r 3 h13)
    (cut4_5_z_9s r 5 h12)
    (cut7_4_z_us r 4 5 h19)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h16)
    (cut7_5_z_9s r 4 h9)
    (cut3_4_7_5s r h8)
    (cut3_7_z_us r 7 4 h18)
    (cut3_9_7_us r 3 h15)
    (cut3_5_7_9s r h6)
    (cut9_4_z_up r 3 5 h22)
    (cut9_7_z_up r 3 4 h24)
    (cut9_3_z_up r 3 7 h21)
    (cut9_5_z_up r 3 9 h23)
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h10)
    (cut5_3_9_7s r h5)
    (cut5_9_z_us r 9 3 h17)

theorem seed28230 (r : Model) : Yes (asgn r) (seeds 28230) :=
  moveClause r 28230 (sparseMask 0xcd010304c504ea05c705ec06f9079e08070856096109690b110b63326332bd32c132e732e933f933fb3697369937ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7288 r) rfl
  let h8 := neg h (eq7287 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 7 3 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h14)
    (cut4_3_6_7s r h7)
    (cut4_9_6_us r 3 h13)
    (cut4_6_z_9s r 6 h12)
    (cut7_4_z_us r 4 6 h19)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h16)
    (cut7_6_z_9s r 4 h9)
    (cut3_4_7_6s r h8)
    (cut3_7_z_us r 7 4 h18)
    (cut3_9_7_us r 3 h15)
    (cut3_6_7_9s r h6)
    (cut9_4_z_up r 3 6 h22)
    (cut9_7_z_up r 3 4 h24)
    (cut9_3_z_up r 3 7 h21)
    (cut9_6_z_up r 3 9 h23)
    (cut6_4_9_us r 6 h11)
    (cut6_7_9_us r 4 h10)
    (cut6_3_9_7s r h5)
    (cut6_9_z_us r 9 3 h17)

theorem seed28231 (r : Model) : Yes (asgn r) (seeds 28231) :=
  moveClause r 28231 (sparseMask 0xcd00ff04c505c70621080709bf09cd0b150b63326532b132b732f332f533913393359f35a137b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7164 r) rfl
  let h8 := neg h (eq7163 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6750 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 4 7 3 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h14)
    (cut4_3_5_7s r h7)
    (cut4_10_5_us r 3 h13)
    (cut4_5_z_10s r 5 h12)
    (cut7_4_z_us r 4 5 h19)
    (cut7_3_z_us r 4 7 h20)
    (cut7_10_z_us r 4 3 h16)
    (cut7_5_z_10s r 4 h9)
    (cut3_4_7_5s r h8)
    (cut3_7_z_us r 7 4 h18)
    (cut3_10_7_us r 3 h15)
    (cut3_5_7_10s r h6)
    (cut10_4_z_up r 3 5)
    (cut10_7_z_up r 3 4)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h10)
    (cut5_3_10_7s r h5)
    (cut5_10_z_us r 10 3 h17)

theorem seed28232 (r : Model) : Yes (asgn r) (seeds 28232) :=
  moveClause r 28232 (sparseMask 0x527060f06af06e70781082d083d097509c709cd0b6332c332f932fb32fd3351335335ef36fb37db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq7203 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6825 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6797 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 4 7 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h12)
    (cut4_5_10_7s r h6)
    (cut4_6_10_5s r h8)
    (cut4_10_z_6s r 10 h14)
    (cut7_4_z_10s r 4 h11)
    (cut7_5_z_us r 4 7 h20)
    (cut7_6_z_us r 4 5 h19)
    (cut7_10_z_us r 4 6 h15)
    (cut5_4_7_10s r h5)
    (cut5_7_z_us r 7 4 h18)
    (cut5_6_7_us r 5 h10)
    (cut5_10_7_6s r h7)
    (cut6_4_z_10s r 5 h13)
    (cut6_7_z_us r 5 4 h17)
    (cut6_5_z_7s r 5 h9)
    (cut6_10_z_us r 5 6 h16)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed28233 (r : Model) : Yes (asgn r) (seeds 28233) :=
  moveClause r 28233 (sparseMask 0x50f05c705db060f06af06c106f30791082d084b086508e308ef0b6332bd32d732d9335733eb33ed35d136cf36d137e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7316 r) rfl
  let h8 := neg h (eq7315 r) rfl
  let h9 := neg h (eq7188 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6807 r) rfl
  let h15 := neg h (eq6794 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq741 r) rfl
  fiveTest r.q 4 7 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h15)
    (cut4_5_6_7s r h8)
    (cut4_8_6_5s r h9)
    (cut4_6_z_8s r 6 h14)
    (cut7_4_z_us r 4 6 h24)
    (cut7_5_z_us r 4 7 h22)
    (cut7_8_z_us r 4 5 h16)
    (cut7_6_z_8s r 4 h10)
    (cut5_4_7_6s r h7)
    (cut5_7_z_us r 7 4 h19)
    (cut5_8_7_us r 5 h12)
    (cut5_6_7_8s r h6)
    (cut8_4_z_us r 5 6 h23)
    (cut8_7_z_us r 5 4 h18)
    (cut8_5_z_us r 5 7 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut6_4_8_us r 6 h13)
    (cut6_7_8_us r 4 h11)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed28234 (r : Model) : Yes (asgn r) (seeds 28234) :=
  moveClause r 28234 (sparseMask 0x52105da05ec060f06af06c106d0082d084b0856086508ef08f609090968096e0b6332df32eb32ed335735eb37cf37d137eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7444 r) rfl
  let h7 := neg h (eq7443 r) rfl
  let h8 := neg h (eq7201 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6811 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h11)
    (cut4_5_9_7s r h7)
    (cut4_8_9_5s r h8)
    (cut4_9_z_8s r 9 h12)
    (cut7_4_z_9s r 4 h10)
    (cut7_5_z_us r 4 7 h17)
    (cut7_8_z_us r 4 5 h13)
    (cut7_9_z_8p r 4 h23)
    (cut5_4_7_9s r h6)
    (cut5_7_z_us r 7 4 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_9_7_8s r h5)
    (cut8_4_z_9p r 5 h18)
    (cut8_7_z_us r 5 4 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_9_z_up r 5 8 h24)
    (cut9_4_z_up r 8 9 h19)
    (cut9_7_z_up r 8 4 h21)
    (cut9_5_z_up r 8 7 h20)
    (cut9_8_z_up r 8 5 h22)

theorem seed28235 (r : Model) : Yes (asgn r) (seeds 28235) :=
  moveClause r 28235 (sparseMask 0x3d00ff015d018f059905c7068506af0781082d083d0b630b8130df30e73129312b313132b132cb332b332d3351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 4 7 6 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h11)
    (cut4_6_5_7s r h5)
    (cut4_0_5_6s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut7_4_z_us r 4 5 h22)
    (cut7_6_z_us r 4 7 h19)
    (cut7_0_z_us r 4 6 h24)
    (cut7_5_z_us r 4 0 h20)
    (cut6_4_7_us r 5 h10)
    (cut6_7_z_us r 7 4 h17)
    (cut6_0_7_us r 6 h12)
    (cut6_5_7_us r 0 h6)
    (cut0_4_6_5s r h9)
    (cut0_7_6_us r 4 h13)
    (cut0_6_z_7s r 6 h14)
    (cut0_5_6_us r 0 h16)
    (cut5_4_z_us r 0 5 h23)
    (cut5_7_z_us r 0 4 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_0_z_6s r 0 h15)

theorem seed28236 (r : Model) : Yes (asgn r) (seeds 28236) :=
  moveClause r 28236 (sparseMask 0x3d010b015d018f01ab05db07810791083d084b08c508ef0b630c4d3129312b3131313532db32dd33c133c333df37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6925 r) rfl
  let h9 := neg h (eq6924 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 4 7 6 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_8_us r 4 h11)
    (cut4_6_8_7s r h6)
    (cut4_0_8_6s r h8)
    (cut4_8_z_us r 8 0 h17)
    (cut7_4_z_8s r 4 h10)
    (cut7_6_z_us r 4 7 h21)
    (cut7_0_z_us r 4 6 h24)
    (cut7_8_z_us r 4 0 h16)
    (cut6_4_7_8s r h5)
    (cut6_7_z_us r 7 4 h19)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut0_4_6_8s r h9)
    (cut0_7_6_us r 4 h14)
    (cut0_6_z_7s r 6 h15)
    (cut0_8_6_us r 0 h12)
    (cut8_4_z_us r 0 8 h22)
    (cut8_7_z_us r 0 4 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut8_0_z_us r 0 6 h23)

theorem seed28237 (r : Model) : Yes (asgn r) (seeds 28237) :=
  moveClause r 28237 (sparseMask 0xff015d01e502af059905c7068506af0781082d083d0a1d0b6331213125312d3169316d32b132cb3351335334e734e935d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq7072 r) rfl
  let h7 := neg h (eq7071 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 4 7 6 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h11)
    (cut4_6_5_7s r h5)
    (cut4_1_5_6s r h6)
    (cut4_5_z_us r 5 1 h21)
    (cut7_4_z_us r 4 5 h22)
    (cut7_6_z_us r 4 7 h19)
    (cut7_1_z_us r 4 6 h24)
    (cut7_5_z_us r 4 1 h20)
    (cut6_4_7_us r 5 h10)
    (cut6_7_z_us r 7 4 h17)
    (cut6_1_7_us r 6 h12)
    (cut6_5_7_us r 1 h8)
    (cut1_4_6_5s r h7)
    (cut1_7_6_us r 4 h14)
    (cut1_6_z_7s r 6 h13)
    (cut1_5_6_us r 1 h16)
    (cut5_4_z_us r 1 5 h23)
    (cut5_7_z_us r 1 4 h18)
    (cut5_6_z_7s r 1 h9)
    (cut5_1_z_6s r 1 h15)

theorem seed28238 (r : Model) : Yes (asgn r) (seeds 28238) :=
  moveClause r 28238 (sparseMask 0xff015d02f903bd059905c7068506af0781082d083d0a8b0b6331233127312f316b316f32b132cb335133533547354935d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 4 7 6 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_5_us r 4 h11)
    (cut4_6_5_7s r h5)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h21)
    (cut7_4_z_us r 4 5 h22)
    (cut7_6_z_us r 4 7 h19)
    (cut7_2_z_us r 4 6 h24)
    (cut7_5_z_us r 4 2 h20)
    (cut6_4_7_us r 5 h10)
    (cut6_7_z_us r 7 4 h17)
    (cut6_2_7_us r 6 h12)
    (cut6_5_7_us r 2 h8)
    (cut2_4_6_5s r h7)
    (cut2_7_6_us r 4 h14)
    (cut2_6_z_7s r 6 h13)
    (cut2_5_6_us r 2 h16)
    (cut5_4_z_us r 2 5 h23)
    (cut5_7_z_us r 2 4 h18)
    (cut5_6_z_7s r 2 h9)
    (cut5_2_z_6s r 2 h15)

theorem seed28239 (r : Model) : Yes (asgn r) (seeds 28239) :=
  moveClause r 28239 (sparseMask 0x50905c705db061506c106ed07810791083d084b086908ef0b6332b132cb32d332d533453369336b33df35d135d737e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq646 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq7188 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6806 r) rfl
  let h14 := neg h (eq6805 r) rfl
  let h15 := neg h (eq6801 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq741 r) rfl
  fiveTest r.q 4 7 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h16)
    (cut4_6_5_7s r h7)
    (cut4_8_5_6s r h8)
    (cut4_5_z_8s r 5 h14)
    (cut7_4_z_us r 4 5 h24)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h17)
    (cut7_5_z_8s r 4 h10)
    (cut6_4_7_us r 5 h15)
    (cut6_7_z_us r 7 4 h19)
    (cut6_8_7_us r 6 h9)
    (cut6_5_7_8s r h5)
    (cut8_4_z_us r 6 5 h23)
    (cut8_7_z_us r 6 4 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_5_z_us r 6 8 h22)
    (cut5_4_8_us r 5 h13)
    (cut5_7_8_us r 4 h11)
    (cut5_6_8_7s r h6)
    (cut5_8_z_6s r 8 h12)

theorem seed28240 (r : Model) : Yes (asgn r) (seeds 28240) :=
  moveClause r 28240 (sparseMask 0x52105da05ec06ed07810791079e083d084b0856086908ef08f6090909600968096e0b6332df32eb32ed33df36e937d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7328 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h10)
    (cut4_6_9_7s r h6)
    (cut4_8_9_6s r h7)
    (cut4_9_z_8s r 9 h11)
    (cut7_4_z_9s r 4 h9)
    (cut7_6_z_us r 4 7 h16)
    (cut7_8_z_us r 4 6 h12)
    (cut7_9_z_8p r 4 h23)
    (cut6_4_7_9s r h5)
    (cut6_7_z_us r 7 4 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_9_7_8p r h22)
    (cut8_4_z_9p r 6 h17)
    (cut8_7_z_us r 6 4 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_4_z_up r 8 9 h18)
    (cut9_7_z_up r 8 4 h20)
    (cut9_6_z_up r 8 7 h19)
    (cut9_8_z_up r 8 6 h21)

theorem seed28241 (r : Model) : Yes (asgn r) (seeds 28241) :=
  moveClause r 28241 (sparseMask 0x52705d806ed07810791083d084b086908ef097d09c609cc09d00b6332e132fb32fd33df36f337df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7333 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h10)
    (cut4_6_10_7s r h6)
    (cut4_8_10_6s r h7)
    (cut4_10_z_8s r 10 h11)
    (cut7_4_z_10s r 4 h9)
    (cut7_6_z_us r 4 7 h16)
    (cut7_8_z_us r 4 6 h12)
    (cut7_10_z_8p r 4 h19)
    (cut6_4_7_10s r h5)
    (cut6_7_z_us r 7 4 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_4_z_10p r 6 h17)
    (cut8_7_z_us r 6 4 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed28242 (r : Model) : Yes (asgn r) (seeds 28242) :=
  moveClause r 28242 (sparseMask 0x52706ed0781079e083d085609010969098109c409ca0b6332f132fb32fd33e336f537df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7334 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 7 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h10)
    (cut4_6_10_7s r h6)
    (cut4_9_10_6s r h7)
    (cut4_10_z_9s r 10 h11)
    (cut7_4_z_10s r 4 h9)
    (cut7_6_z_us r 4 7 h14)
    (cut7_9_z_us r 4 6 h12)
    (cut7_10_z_9p r 4 h18)
    (cut6_4_7_10s r h5)
    (cut6_7_z_us r 7 4 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_10_7_9p r h17)
    (cut9_4_z_10p r 6)
    (cut9_7_z_up r 6 4 h16)
    (cut9_6_z_up r 6 7 h15)
    (cut9_10_z_up r 6 9)
    (cut10_4_z_up r 9 10)
    (cut10_7_z_up r 9 4)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)

theorem seed28243 (r : Model) : Yes (asgn r) (seeds 28243) :=
  moveClause r 28243 (sparseMask 0xff015d05c706210781083d097509cd0b6332b132cb32f332f5334d3391339333e735d535d737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq7190 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6822 r) rfl
  let h14 := neg h (eq6821 r) rfl
  let h15 := neg h (eq6801 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 4 7 6 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_5_us r 4 h16)
    (cut4_6_5_7s r h7)
    (cut4_10_5_6s r h8)
    (cut4_5_z_10s r 5 h14)
    (cut7_4_z_us r 4 5 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_10_z_us r 4 6 h17)
    (cut7_5_z_10s r 4 h10)
    (cut6_4_7_us r 5 h15)
    (cut6_7_z_us r 7 4 h18)
    (cut6_10_7_us r 6 h9)
    (cut6_5_7_10s r h5)
    (cut10_4_z_up r 6 5)
    (cut10_7_z_up r 6 4)
    (cut10_6_z_up r 6 7)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h13)
    (cut5_7_10_us r 4 h11)
    (cut5_6_10_7s r h6)
    (cut5_10_z_6s r 10 h12)

theorem seed28244 (r : Model) : Yes (asgn r) (seeds 28244) :=
  moveClause r 28244 (sparseMask 0x51b05d806ed0781078e083d0848087908e008ec097509cd09d00b6332db32dd32ff33e736e137c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7324 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_8_us r 4 h11)
    (cut4_6_8_7s r h6)
    (cut4_10_8_6s r h7)
    (cut4_8_z_10s r 8 h9)
    (cut7_4_z_8s r 4 h10)
    (cut7_6_z_us r 4 7 h14)
    (cut7_10_z_us r 4 6 h12)
    (cut7_8_z_10p r 4 h19)
    (cut6_4_7_8s r h5)
    (cut6_7_z_us r 7 4 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut10_4_z_up r 6 8)
    (cut10_7_z_up r 6 4)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_4_10_up r 8 h15)
    (cut8_7_10_up r 4 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed28245 (r : Model) : Yes (asgn r) (seeds 28245) :=
  moveClause r 28245 (sparseMask 0x52105da05ec061506c106d0084b0856086d08ef08f608fd0969096e0b6332b532eb32ed33573369336b336f37d738773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7447 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6817 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h13)
    (cut4_8_9_7s r h7)
    (cut4_5_9_8s r h6)
    (cut4_9_z_5s r 9 h14)
    (cut7_4_z_9s r 4 h12)
    (cut7_8_z_us r 4 7 h16)
    (cut7_5_z_8s r 4 h9)
    (cut7_9_z_us r 4 5 h15)
    (cut8_4_z_9p r 7 h19)
    (cut8_7_z_us r 7 4 h17)
    (cut8_5_z_us r 7 8 h18)
    (cut8_9_z_up r 7 5 h24)
    (cut5_4_8_9s r h5)
    (cut5_7_8_us r 4 h10)
    (cut5_8_z_7s r 8 h11)
    (cut5_9_8_us r 5 h8)
    (cut9_4_z_up r 5 9 h20)
    (cut9_7_z_up r 5 4 h22)
    (cut9_8_z_up r 5 7 h23)
    (cut9_5_z_up r 5 8 h21)

theorem seed28246 (r : Model) : Yes (asgn r) (seeds 28246) :=
  moveClause r 28246 (sparseMask 0x52705d8061506c1084b086d08ef097109cd09d00b6332b732fb32fd33573369336b337337e338833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7453 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6825 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h13)
    (cut4_8_10_7s r h7)
    (cut4_5_10_8s r h6)
    (cut4_10_z_5s r 10 h14)
    (cut7_4_z_10s r 4 h12)
    (cut7_8_z_us r 4 7 h16)
    (cut7_5_z_8s r 4 h9)
    (cut7_10_z_us r 4 5 h15)
    (cut8_4_z_10p r 7 h19)
    (cut8_7_z_us r 7 4 h17)
    (cut8_5_z_us r 7 8 h18)
    (cut8_10_z_up r 7 5 h20)
    (cut5_4_8_10s r h5)
    (cut5_7_8_us r 4 h10)
    (cut5_8_z_7s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut10_8_z_up r 5 7)
    (cut10_5_z_up r 5 8)

theorem seed28247 (r : Model) : Yes (asgn r) (seeds 28247) :=
  moveClause r 28247 (sparseMask 0x52105da05ec06f30791079e084b0856086d08ef08f609010969096e0b6332c132eb32ed33df33eb33ed33f137d7387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7447 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6817 r) rfl
  let h14 := neg h (eq6796 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h13)
    (cut4_8_9_7s r h7)
    (cut4_6_9_8s r h6)
    (cut4_9_z_6s r 9 h14)
    (cut7_4_z_9s r 4 h12)
    (cut7_8_z_us r 4 7 h16)
    (cut7_6_z_8s r 4 h9)
    (cut7_9_z_us r 4 6 h15)
    (cut8_4_z_9p r 7 h19)
    (cut8_7_z_us r 7 4 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_9_z_up r 7 6 h24)
    (cut6_4_8_9s r h5)
    (cut6_7_8_us r 4 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_9_8_us r 6 h8)
    (cut9_4_z_up r 6 9 h20)
    (cut9_7_z_up r 6 4 h22)
    (cut9_8_z_up r 6 7 h23)
    (cut9_6_z_up r 6 8 h21)

theorem seed28248 (r : Model) : Yes (asgn r) (seeds 28248) :=
  moveClause r 28248 (sparseMask 0x52705d806f30791084b086d08ef097509cd09d00b6332c332fb32fd33df33eb33ed33f537e338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7453 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6825 r) rfl
  let h14 := neg h (eq6797 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h13)
    (cut4_8_10_7s r h7)
    (cut4_6_10_8s r h6)
    (cut4_10_z_6s r 10 h14)
    (cut7_4_z_10s r 4 h12)
    (cut7_8_z_us r 4 7 h16)
    (cut7_6_z_8s r 4 h9)
    (cut7_10_z_us r 4 6 h15)
    (cut8_4_z_10p r 7 h19)
    (cut8_7_z_us r 7 4 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_10_z_up r 7 6 h20)
    (cut6_4_8_10s r h5)
    (cut6_7_8_us r 4 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut10_8_z_up r 6 7)
    (cut10_6_z_up r 6 8)

theorem seed28249 (r : Model) : Yes (asgn r) (seeds 28249) :=
  moveClause r 28249 (sparseMask 0x52705d8084b0856086d08ef08f609090968096e098109ca0b6332f132fb32fd37e3388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7453 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 4 7 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h8)
    (cut4_8_10_7s r h6)
    (cut4_9_10_8s r h5)
    (cut4_10_z_9s r 10 h9)
    (cut7_4_z_10s r 4 h7)
    (cut7_8_z_us r 4 7 h10)
    (cut7_9_z_8p r 4 h15)
    (cut7_10_z_9p r 4 h17)
    (cut8_4_z_10p r 7 h12)
    (cut8_7_z_us r 7 4 h11)
    (cut8_9_z_up r 7 8 h16)
    (cut8_10_z_9p r 7)
    (cut9_4_z_10p r 8)
    (cut9_7_z_up r 8 4 h13)
    (cut9_8_z_up r 8 7 h14)
    (cut9_10_z_up r 8 9)
    (cut10_4_z_up r 9 10)
    (cut10_7_z_up r 9 4)
    (cut10_8_z_up r 9 7)
    (cut10_9_z_up r 9 8)

theorem seed28250 (r : Model) : Yes (asgn r) (seeds 28250) :=
  moveClause r 28250 (sparseMask 0x50f05c705db06ff078e084b086d08e008ef097d09cc09d00b6332bd32f732f933f53407340936d336e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq7317 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq741 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h12)
    (cut4_8_6_7s r h6)
    (cut4_10_6_8s r h5)
    (cut4_6_z_10s r 6 h11)
    (cut7_4_z_us r 4 6 h16)
    (cut7_8_z_us r 4 7 h13)
    (cut7_10_z_8p r 4 h19)
    (cut7_6_z_10s r 4 h7)
    (cut8_4_z_us r 7 6 h15)
    (cut8_7_z_us r 7 4 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_6_z_10p r 7 h17)
    (cut10_4_z_up r 8 6)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)
    (cut10_6_z_up r 8 10)
    (cut6_4_10_us r 6 h10)
    (cut6_7_10_us r 4 h8)
    (cut6_8_10_7p r h18)
    (cut6_10_z_8s r 10 h9)

theorem seed28251 (r : Model) : Yes (asgn r) (seeds 28251) :=
  moveClause r 28251 (sparseMask 0x52105da084b086d08ef090f0966097d09cc09d00b6332eb32ed330137d73881) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7447 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_9_us r 4 h9)
    (cut4_8_9_7s r h6)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h7)
    (cut7_4_z_9s r 4 h8)
    (cut7_8_z_us r 4 7 h10)
    (cut7_10_z_8p r 4 h14)
    (cut7_9_z_10p r 4 h13)
    (cut8_4_z_9p r 7 h12)
    (cut8_7_z_us r 7 4 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_4_z_up r 8 9)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed28252 (r : Model) : Yes (asgn r) (seeds 28252) :=
  moveClause r 28252 (sparseMask 0x51b05db05ec061b06c006d0084b0856086508ef08f609050969096e0b6332b332db32dd335b337d337f338337cb38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6809 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_8_us r 4 h13)
    (cut4_9_8_7s r h7)
    (cut4_5_8_9s r h6)
    (cut4_8_z_5s r 8 h14)
    (cut7_4_z_8s r 4 h12)
    (cut7_9_z_us r 4 7 h15)
    (cut7_5_z_9s r 4 h9)
    (cut7_8_z_us r 4 5 h16)
    (cut9_4_z_up r 7 8 h19)
    (cut9_7_z_up r 7 4 h22)
    (cut9_5_z_up r 7 9 h21)
    (cut9_8_z_up r 7 5 h23)
    (cut5_4_9_8s r h5)
    (cut5_7_9_us r 4 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_8_9_us r 5 h8)
    (cut8_4_z_us r 5 8 h18)
    (cut8_7_z_us r 5 4 h17)
    (cut8_9_z_up r 5 7 h24)
    (cut8_5_z_9p r 5 h20)

theorem seed28253 (r : Model) : Yes (asgn r) (seeds 28253) :=
  moveClause r 28253 (sparseMask 0x527061b06d0085609050969097109cd0b6332b732fb32fd335b337d337f338737e538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7454 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6825 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 7 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h13)
    (cut4_9_10_7s r h7)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h14)
    (cut7_4_z_10s r 4 h12)
    (cut7_9_z_us r 4 7 h16)
    (cut7_5_z_9s r 4 h9)
    (cut7_10_z_us r 4 5 h15)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h18)
    (cut9_5_z_up r 7 9 h17)
    (cut9_10_z_up r 7 5)
    (cut5_4_9_10s r h5)
    (cut5_7_9_us r 4 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut10_9_z_up r 5 7)
    (cut10_5_z_up r 5 9)

theorem seed28254 (r : Model) : Yes (asgn r) (seeds 28254) :=
  moveClause r 28254 (sparseMask 0x51b05db05ec06f90790079e084b0856086908ef08f609050969096e0b6332bf32db32dd33e333f933fb33ff37cb387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6809 r) rfl
  let h14 := neg h (eq6795 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_8_us r 4 h13)
    (cut4_9_8_7s r h7)
    (cut4_6_8_9s r h6)
    (cut4_8_z_6s r 8 h14)
    (cut7_4_z_8s r 4 h12)
    (cut7_9_z_us r 4 7 h15)
    (cut7_6_z_9s r 4 h9)
    (cut7_8_z_us r 4 6 h16)
    (cut9_4_z_up r 7 8 h19)
    (cut9_7_z_up r 7 4 h22)
    (cut9_6_z_up r 7 9 h21)
    (cut9_8_z_up r 7 6 h23)
    (cut6_4_9_8s r h5)
    (cut6_7_9_us r 4 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_8_9_us r 6 h8)
    (cut8_4_z_us r 6 8 h18)
    (cut8_7_z_us r 6 4 h17)
    (cut8_9_z_up r 6 7 h24)
    (cut8_6_z_9p r 6 h20)

theorem seed28255 (r : Model) : Yes (asgn r) (seeds 28255) :=
  moveClause r 28255 (sparseMask 0x52706f9079e085609050969097509cd0b6332c332fb32fd33e333f933fb340337e538df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7454 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6825 r) rfl
  let h14 := neg h (eq6797 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 7 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h13)
    (cut4_9_10_7s r h7)
    (cut4_6_10_9s r h6)
    (cut4_10_z_6s r 10 h14)
    (cut7_4_z_10s r 4 h12)
    (cut7_9_z_us r 4 7 h16)
    (cut7_6_z_9s r 4 h9)
    (cut7_10_z_us r 4 6 h15)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h18)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut6_4_9_10s r h5)
    (cut6_7_9_us r 4 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut10_9_z_up r 6 7)
    (cut10_6_z_up r 6 9)

theorem seed28256 (r : Model) : Yes (asgn r) (seeds 28256) :=
  moveClause r 28256 (sparseMask 0x50f05c705da05ec06f30790079e084a0856087308ee08f6090509600969096e0b6332bd32d732d933eb33ed33ff36d536e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq741 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 7 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h12)
    (cut4_9_6_7s r h6)
    (cut4_8_6_9s r h5)
    (cut4_6_z_8s r 6 h11)
    (cut7_4_z_us r 4 6 h14)
    (cut7_9_z_us r 4 7 h13)
    (cut7_8_z_9p r 4 h21)
    (cut7_6_z_8s r 4 h8)
    (cut9_4_z_up r 7 6 h16)
    (cut9_7_z_up r 7 4 h20)
    (cut9_8_z_up r 7 9 h22)
    (cut9_6_z_up r 7 8 h18)
    (cut8_4_9_up r 6 h15)
    (cut8_7_9_up r 4 h19)
    (cut8_9_z_up r 9 7 h24)
    (cut8_6_9_up r 8 h17)
    (cut6_4_8_us r 6 h10)
    (cut6_7_8_us r 4 h9)
    (cut6_9_8_7p r h23)
    (cut6_8_z_9s r 8 h7)

theorem seed28257 (r : Model) : Yes (asgn r) (seeds 28257) :=
  moveClause r 28257 (sparseMask 0x527084a0856087308ee08f609050969096e097d09cc0b6332e132fb32fd37e538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7454 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 4 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_10_us r 4 h8)
    (cut4_9_10_7s r h6)
    (cut4_8_10_9s r h5)
    (cut4_10_z_8s r 10 h9)
    (cut7_4_z_10s r 4 h7)
    (cut7_9_z_us r 4 7 h10)
    (cut7_8_z_9p r 4 h13)
    (cut7_10_z_8p r 4 h16)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_4_9_10p r )
    (cut8_7_9_up r 4 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed28258 (r : Model) : Yes (asgn r) (seeds 28258) :=
  moveClause r 28258 (sparseMask 0x50f05c705ec06ff08560905095e0969098109ca0b6332bd32f732f934033407340936d536eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7329 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq741 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1200 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 7 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h12)
    (cut4_9_6_7s r h6)
    (cut4_10_6_9s r h5)
    (cut4_6_z_10s r 6 h11)
    (cut7_4_z_us r 4 6 h14)
    (cut7_9_z_us r 4 7 h13)
    (cut7_10_z_9p r 4 h18)
    (cut7_6_z_10s r 4 h7)
    (cut9_4_z_up r 7 6 h15)
    (cut9_7_z_up r 7 4 h16)
    (cut9_10_z_up r 7 9)
    (cut9_6_z_10p r 7)
    (cut10_4_z_up r 9 6)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)
    (cut10_6_z_up r 9 10)
    (cut6_4_10_us r 6 h10)
    (cut6_7_10_us r 4 h8)
    (cut6_9_10_7p r h17)
    (cut6_10_z_9s r 10 h9)

theorem seed28259 (r : Model) : Yes (asgn r) (seeds 28259) :=
  moveClause r 28259 (sparseMask 0x51b05d805ec08480856087908ec09050969098109ca0b6332db32dd32ff37cb3881) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7441 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq749 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1068 r) rfl
  let h15 := pos h (eq1143 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 4 7 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h6)
    (cut4_10_8_9s r h5)
    (cut4_8_z_10s r 8 h7)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h10)
    (cut7_10_z_9p r 4 h16)
    (cut7_8_z_10p r 4 h15)
    (cut9_4_z_up r 7 8 h12)
    (cut9_7_z_up r 7 4 h14)
    (cut9_10_z_up r 7 9)
    (cut9_8_z_10p r 7)
    (cut10_4_z_up r 9 8)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)
    (cut10_8_z_up r 9 10)
    (cut8_4_10_up r 8 h11)
    (cut8_7_10_up r 4 h13)
    (cut8_9_10_up r 7)
    (cut8_10_z_9p r 10)

theorem seed28260 (r : Model) : Yes (asgn r) (seeds 28260) :=
  moveClause r 28260 (sparseMask 0x50f05b105c7062106e70781083d097909cd0b6332af32bd335f338b338d3391339333e736d736ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6875 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6787 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 4 7 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_6_us r 4 h14)
    (cut4_10_6_7s r h7)
    (cut4_5_6_10s r h6)
    (cut4_6_z_5s r 6 h15)
    (cut7_4_z_us r 4 6 h19)
    (cut7_10_z_us r 4 7 h16)
    (cut7_5_z_10s r 4 h9)
    (cut7_6_z_us r 4 5 h18)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut5_4_10_6s r h5)
    (cut5_7_10_us r 4 h10)
    (cut5_10_z_7s r 10 h13)
    (cut5_6_10_us r 5 h12)
    (cut6_4_z_us r 5 6 h20)
    (cut6_7_z_us r 5 4 h17)
    (cut6_10_z_7s r 5 h8)
    (cut6_5_z_10s r 5 h11)

theorem seed28261 (r : Model) : Yes (asgn r) (seeds 28261) :=
  moveClause r 28261 (sparseMask 0x52105ec0621085608fd0969097909cd0b6332b532eb32ed335f33913393339b37d938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6817 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 7 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h13)
    (cut4_10_9_7s r h7)
    (cut4_5_9_10s r h6)
    (cut4_9_z_5s r 9 h14)
    (cut7_4_z_9s r 4 h12)
    (cut7_10_z_us r 4 7 h15)
    (cut7_5_z_10s r 4 h9)
    (cut7_9_z_us r 4 5 h16)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut5_4_10_9s r h5)
    (cut5_7_10_us r 4 h10)
    (cut5_10_z_7s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_4_z_up r 5 9 h17)
    (cut9_7_z_up r 5 4 h18)
    (cut9_10_z_up r 5 7)
    (cut9_5_z_10p r 5)

theorem seed28262 (r : Model) : Yes (asgn r) (seeds 28262) :=
  moveClause r 28262 (sparseMask 0x51b05db06ff078e084b086908ef097909cd09d00b6332bf32db32dd33e734073409340d37cd38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6809 r) rfl
  let h14 := neg h (eq6795 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_8_us r 4 h13)
    (cut4_10_8_7s r h7)
    (cut4_6_8_10s r h6)
    (cut4_8_z_6s r 8 h14)
    (cut7_4_z_8s r 4 h12)
    (cut7_10_z_us r 4 7 h15)
    (cut7_6_z_10s r 4 h9)
    (cut7_8_z_us r 4 6 h16)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut10_8_z_up r 7 6)
    (cut6_4_10_8s r h5)
    (cut6_7_10_us r 4 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_8_10_us r 6 h8)
    (cut8_4_z_us r 6 8 h18)
    (cut8_7_z_us r 6 4 h17)
    (cut8_10_z_up r 6 7 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed28263 (r : Model) : Yes (asgn r) (seeds 28263) :=
  moveClause r 28263 (sparseMask 0x52105ec06ff085609010969097909cd0b6332c132eb32ed33e734073409341137d938df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6817 r) rfl
  let h14 := neg h (eq6796 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 7 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h13)
    (cut4_10_9_7s r h7)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h14)
    (cut7_4_z_9s r 4 h12)
    (cut7_10_z_us r 4 7 h15)
    (cut7_6_z_10s r 4 h9)
    (cut7_9_z_us r 4 6 h16)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut6_4_10_9s r h5)
    (cut6_7_10_us r 4 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_9_10_us r 6 h8)
    (cut9_4_z_up r 6 9 h17)
    (cut9_7_z_up r 6 4 h18)
    (cut9_10_z_up r 6 7)
    (cut9_6_z_10p r 6)

theorem seed28264 (r : Model) : Yes (asgn r) (seeds 28264) :=
  moveClause r 28264 (sparseMask 0x50f05c705d806f3078e0848087908ec097909c609cd09d00b6332bd32d732d933eb33ed340d36d736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq741 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h12)
    (cut4_10_6_7s r h6)
    (cut4_8_6_10s r h5)
    (cut4_6_z_8s r 6 h11)
    (cut7_4_z_us r 4 6 h14)
    (cut7_10_z_us r 4 7 h13)
    (cut7_8_z_10p r 4 h18)
    (cut7_6_z_8s r 4 h8)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut10_6_z_up r 7 8)
    (cut8_4_10_up r 6 h15)
    (cut8_7_10_up r 4 h17)
    (cut8_10_z_up r 10 7 h20)
    (cut8_6_10_up r 8 h16)
    (cut6_4_8_us r 6 h10)
    (cut6_7_8_us r 4 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h7)

theorem seed28265 (r : Model) : Yes (asgn r) (seeds 28265) :=
  moveClause r 28265 (sparseMask 0x52105ec08480856087908ec09090968097909cd09d00b6332df32eb32ed37d938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_7_9_us r 4 h8)
    (cut4_10_9_7s r h6)
    (cut4_8_9_10s r h5)
    (cut4_9_z_8s r 9 h9)
    (cut7_4_z_9s r 4 h7)
    (cut7_10_z_us r 4 7 h10)
    (cut7_8_z_10p r 4 h14)
    (cut7_9_z_8p r 4 h15)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_4_10_9p r )
    (cut8_7_10_up r 4 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_4_z_up r 8 9 h11)
    (cut9_7_z_up r 8 4 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed28266 (r : Model) : Yes (asgn r) (seeds 28266) :=
  moveClause r 28266 (sparseMask 0x50f05c706f9090f0966097909c409cd0b6332bd32e732e933f933fb341136d736f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq741 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1251 r) rfl
  fiveTest r.q 4 7 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_6_us r 4 h12)
    (cut4_10_6_7s r h6)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h11)
    (cut7_4_z_us r 4 6 h14)
    (cut7_10_z_us r 4 7 h13)
    (cut7_9_z_10p r 4 h15)
    (cut7_6_z_9s r 4 h8)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut9_4_10_up r 6)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut9_6_10_up r 9)
    (cut6_4_9_us r 6 h10)
    (cut6_7_9_us r 4 h9)
    (cut6_10_9_7p r h16)
    (cut6_9_z_10s r 9 h7)

theorem seed28267 (r : Model) : Yes (asgn r) (seeds 28267) :=
  moveClause r 28267 (sparseMask 0x51b05da084a087308ee090f0966097909cd0b6332db32dd32ef37cd388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq750 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTest r.q 4 7 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h6)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h7)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h10)
    (cut7_9_z_10p r 4 h14)
    (cut7_8_z_9p r 4 h13)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut9_4_10_up r 8)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut9_8_10_up r 9)
    (cut8_4_9_up r 8 h11)
    (cut8_7_9_up r 4 h12)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)

theorem seed28268 (r : Model) : Yes (asgn r) (seeds 28268) :=
  moveClause r 28268 (sparseMask 0x4b00ff014501ab02c3059905db0625068506c1087d088f08d50a4f0b6b0b813093309930b730b9319f31a332b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7092 r) rfl
  let h6 := neg h (eq7091 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 8 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_1_5_8s r h5)
    (cut4_0_5_us r 1 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_1_z_us r 4 8 h22)
    (cut8_0_z_us r 4 1 h23)
    (cut8_5_z_us r 4 0 h17)
    (cut1_4_8_5s r h6)
    (cut1_8_z_us r 8 4 h15)
    (cut1_0_8_us r 1 h12)
    (cut1_5_8_us r 0 h9)
    (cut0_4_z_5s r 1 h11)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h13)
    (cut0_5_z_us r 1 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_8_z_us r 0 4 h14)
    (cut5_1_z_8s r 0 h8)
    (cut5_0_z_us r 0 1 h24)

theorem seed28269 (r : Model) : Yes (asgn r) (seeds 28269) :=
  moveClause r 28269 (sparseMask 0x4b0103016d01ab02c305b105db0703075b0791087d088f08e30a4f0b6b0bc73093309930bb30bd31a731ab32bf36153617) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7223 r) rfl
  let h6 := neg h (eq7222 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 4 8 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_6_us r 4 h7)
    (cut4_1_6_8s r h5)
    (cut4_0_6_us r 1 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut8_4_z_us r 4 6 h20)
    (cut8_1_z_us r 4 8 h22)
    (cut8_0_z_us r 4 1 h23)
    (cut8_6_z_us r 4 0 h17)
    (cut1_4_8_6s r h6)
    (cut1_8_z_us r 8 4 h15)
    (cut1_0_8_us r 1 h12)
    (cut1_6_8_us r 0 h9)
    (cut0_4_z_6s r 1 h11)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h13)
    (cut0_6_z_us r 1 0 h19)
    (cut6_4_z_us r 0 6 h21)
    (cut6_8_z_us r 0 4 h14)
    (cut6_1_z_8s r 0 h8)
    (cut6_0_z_us r 0 1 h24)

theorem seed28270 (r : Model) : Yes (asgn r) (seeds 28270) :=
  moveClause r 28270 (sparseMask 0x4b0107018f01ab02c305c705db07cb081b084b087d088f08ef0a4f0b6b0c0b3093309930bf30c131af31b332cd37173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7352 r) rfl
  let h6 := neg h (eq7351 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 4 8 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_7_us r 4 h7)
    (cut4_1_7_8s r h5)
    (cut4_0_7_us r 1 h10)
    (cut4_7_z_us r 7 0 h18)
    (cut8_4_z_us r 4 7 h20)
    (cut8_1_z_us r 4 8 h22)
    (cut8_0_z_us r 4 1 h23)
    (cut8_7_z_us r 4 0 h17)
    (cut1_4_8_7s r h6)
    (cut1_8_z_us r 8 4 h15)
    (cut1_0_8_us r 1 h12)
    (cut1_7_8_us r 0 h9)
    (cut0_4_z_7s r 1 h11)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h13)
    (cut0_7_z_us r 1 0 h19)
    (cut7_4_z_us r 0 7 h21)
    (cut7_8_z_us r 0 4 h14)
    (cut7_1_z_8s r 0 h8)
    (cut7_0_z_us r 0 1 h24)

theorem seed28271 (r : Model) : Yes (asgn r) (seeds 28271) :=
  moveClause r 28271 (sparseMask 0x4b00ff02c3038f03d1059905db0655068506c1088f08a108d509e30a8b0b6b30d930dd319f31a33267326932b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7092 r) rfl
  let h6 := neg h (eq7091 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 4 8 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_1_5_8s r h5)
    (cut4_2_5_us r 1 h12)
    (cut4_5_z_us r 5 2 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_1_z_us r 4 8 h24)
    (cut8_2_z_us r 4 1 h22)
    (cut8_5_z_us r 4 2 h17)
    (cut1_4_8_5s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut1_2_8_us r 1 h9)
    (cut1_5_8_us r 2 h11)
    (cut2_4_z_5s r 1 h13)
    (cut2_8_z_us r 1 4 h15)
    (cut2_1_z_8s r 1 h8)
    (cut2_5_z_us r 1 2 h19)
    (cut5_4_z_us r 2 5 h21)
    (cut5_8_z_us r 2 4 h14)
    (cut5_1_z_8s r 2 h10)
    (cut5_2_z_us r 2 1 h23)

theorem seed28272 (r : Model) : Yes (asgn r) (seeds 28272) :=
  moveClause r 28272 (sparseMask 0x4b010f02c302d403d103e205da05ec088f08a108f6092f094b096e09e30aaf0b6b31bb31d131d53267326932ef38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h7)
    (cut4_1_9_8s r h5)
    (cut4_2_9_us r 1 h10)
    (cut4_9_z_us r 9 2 h13)
    (cut8_4_z_9p r 4 h21)
    (cut8_1_z_us r 4 8 h18)
    (cut8_2_z_us r 4 1 h17)
    (cut8_9_z_up r 4 2 h24)
    (cut1_4_8_9s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut1_2_8_us r 1 h9)
    (cut1_9_8_us r 2 h12)
    (cut2_4_z_9s r 1 h11)
    (cut2_8_z_us r 1 4 h15)
    (cut2_1_z_8s r 1 h8)
    (cut2_9_z_us r 1 2 h14)
    (cut9_4_z_up r 2 9 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut9_1_z_up r 2 8 h19)
    (cut9_2_z_up r 2 1 h20)

theorem seed28273 (r : Model) : Yes (asgn r) (seeds 28273) :=
  moveClause r 28273 (sparseMask 0x4b00ff02c3049704d9059905db066d068506c1088f08b308d509f90aed0b6b318f3193319f31a3322f323132b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7092 r) rfl
  let h6 := neg h (eq7091 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 4 8 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_1_5_8s r h5)
    (cut4_3_5_us r 1 h8)
    (cut4_5_z_us r 5 3 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_1_z_us r 4 8 h24)
    (cut8_3_z_us r 4 1 h22)
    (cut8_5_z_us r 4 3 h17)
    (cut1_4_8_5s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut3_4_z_5s r 1 h9)
    (cut3_8_z_us r 1 4 h15)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h19)
    (cut5_4_z_us r 3 5 h21)
    (cut5_8_z_us r 3 4 h14)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h23)

theorem seed28274 (r : Model) : Yes (asgn r) (seeds 28274) :=
  moveClause r 28274 (sparseMask 0x4b011302c305d806c1088f08d5097109bf09d00a1d0b6b319f31a332b732f332f532ff3519381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq7096 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h8)
    (cut4_1_10_8s r h5)
    (cut4_5_10_us r 1 h10)
    (cut4_10_z_5s r 10 h11)
    (cut8_4_z_10p r 4 h19)
    (cut8_1_z_us r 4 8 h18)
    (cut8_5_z_us r 4 1 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut1_5_8_us r 1 h13)
    (cut1_10_8_5s r h7)
    (cut5_4_z_10s r 1 h9)
    (cut5_8_z_us r 1 4 h15)
    (cut5_1_z_8s r 1 h12)
    (cut5_10_z_us r 1 5 h14)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)

theorem seed28275 (r : Model) : Yes (asgn r) (seeds 28275) :=
  moveClause r 28275 (sparseMask 0x4b00ff02c305b105db0609069b06c1076f0791088f08e30a2b0b6b31a731ab32af32b332b932bb3345350f35113619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq7092 r) rfl
  let h8 := neg h (eq7091 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6657 r) rfl
  let h15 := neg h (eq6655 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 4 8 1 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h12)
    (cut4_1_5_8s r h7)
    (cut4_6_5_us r 1 h13)
    (cut4_5_z_6s r 5 h11)
    (cut8_4_z_us r 4 5 h22)
    (cut8_1_z_us r 4 8 h24)
    (cut8_6_z_us r 4 1 h18)
    (cut8_5_z_us r 4 6 h20)
    (cut1_4_8_5s r h8)
    (cut1_8_z_us r 8 4 h17)
    (cut1_6_8_us r 1 h15)
    (cut1_5_8_6s r h6)
    (cut6_4_z_us r 1 5 h23)
    (cut6_8_z_us r 1 4 h16)
    (cut6_1_z_8s r 1 h14)
    (cut6_5_z_us r 1 6 h21)
    (cut5_4_6_us r 5 h10)
    (cut5_8_6_us r 4 h9)
    (cut5_1_6_8s r h5)
    (cut5_6_z_us r 6 1 h19)

theorem seed28276 (r : Model) : Yes (asgn r) (seeds 28276) :=
  moveClause r 28276 (sparseMask 0x4b011302c305d80791088f08e3097509c709d00a2b0b6b31a731ab32c332f732f932ff3621381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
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
  fiveTestAlt r.q 4 8 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h8)
    (cut4_1_10_8s r h5)
    (cut4_6_10_us r 1 h10)
    (cut4_10_z_6s r 10 h11)
    (cut8_4_z_10p r 4 h19)
    (cut8_1_z_us r 4 8 h18)
    (cut8_6_z_us r 4 1 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut1_6_8_us r 1 h13)
    (cut1_10_8_6s r h7)
    (cut6_4_z_10s r 1 h9)
    (cut6_8_z_us r 1 4 h15)
    (cut6_1_z_8s r 1 h12)
    (cut6_10_z_us r 1 6 h14)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)

theorem seed28277 (r : Model) : Yes (asgn r) (seeds 28277) :=
  moveClause r 28277 (sparseMask 0x4b00ff02c305c705db060f06af06c1082d084b088f08ef0a370b6b31af31b332b132b332c532c73357350f3511371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7092 r) rfl
  let h8 := neg h (eq7091 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 4 8 1 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h12)
    (cut4_1_5_8s r h7)
    (cut4_7_5_us r 1 h13)
    (cut4_5_z_7s r 5 h11)
    (cut8_4_z_us r 4 5 h22)
    (cut8_1_z_us r 4 8 h24)
    (cut8_7_z_us r 4 1 h18)
    (cut8_5_z_us r 4 7 h20)
    (cut1_4_8_5s r h8)
    (cut1_8_z_us r 8 4 h17)
    (cut1_7_8_us r 1 h15)
    (cut1_5_8_7s r h6)
    (cut7_4_z_us r 1 5 h23)
    (cut7_8_z_us r 1 4 h16)
    (cut7_1_z_8s r 1 h14)
    (cut7_5_z_us r 1 7 h21)
    (cut5_4_7_us r 5 h10)
    (cut5_8_7_us r 4 h9)
    (cut5_1_7_8s r h5)
    (cut5_7_z_us r 7 1 h19)

theorem seed28278 (r : Model) : Yes (asgn r) (seeds 28278) :=
  moveClause r 28278 (sparseMask 0x4b00ff02c302d405db05ec061b06c006d0088f08f60957096e0a490b6b31bb32b332b532e332e53383350f3511380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq7092 r) rfl
  let h8 := neg h (eq7091 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 1 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_1_5_8s r h7)
    (cut4_9_5_us r 1 h12)
    (cut4_5_z_9s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_1_z_us r 4 8 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_5_z_9p r 4 h21)
    (cut1_4_8_5s r h8)
    (cut1_8_z_us r 8 4 h16)
    (cut1_9_8_us r 1 h14)
    (cut1_5_8_9s r h6)
    (cut9_4_z_up r 1 5 h20)
    (cut9_8_z_up r 1 4 h23)
    (cut9_1_z_up r 1 8 h19)
    (cut9_5_z_up r 1 9 h22)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut5_1_9_8s r h5)
    (cut5_9_z_us r 9 1 h15)

theorem seed28279 (r : Model) : Yes (asgn r) (seeds 28279) :=
  moveClause r 28279 (sparseMask 0x4b010302c302d405db05ec06f90790079e088f08f60961096e0a490b6b31bb32bf32c132e732e933ff36153617380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7223 r) rfl
  let h8 := neg h (eq7222 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 1 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h13)
    (cut4_1_6_8s r h7)
    (cut4_9_6_us r 1 h12)
    (cut4_6_z_9s r 6 h11)
    (cut8_4_z_us r 4 6 h17)
    (cut8_1_z_us r 4 8 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_6_z_9p r 4 h21)
    (cut1_4_8_6s r h8)
    (cut1_8_z_us r 8 4 h16)
    (cut1_9_8_us r 1 h14)
    (cut1_6_8_9s r h6)
    (cut9_4_z_up r 1 6 h20)
    (cut9_8_z_up r 1 4 h23)
    (cut9_1_z_up r 1 8 h19)
    (cut9_6_z_up r 1 9 h22)
    (cut6_4_9_us r 6 h10)
    (cut6_8_9_us r 4 h9)
    (cut6_1_9_8s r h5)
    (cut6_9_z_us r 9 1 h15)

theorem seed28280 (r : Model) : Yes (asgn r) (seeds 28280) :=
  moveClause r 28280 (sparseMask 0x4b00ff02c305db062106be088f09bf09d00a4d0b6b31c332b332b732f332f53397350f351138233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7092 r) rfl
  let h8 := neg h (eq7091 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_1_5_8s r h7)
    (cut4_10_5_us r 1 h12)
    (cut4_5_z_10s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_5_z_10p r 4 h19)
    (cut1_4_8_5s r h8)
    (cut1_8_z_us r 8 4 h16)
    (cut1_10_8_us r 1 h14)
    (cut1_5_8_10s r h6)
    (cut10_4_z_up r 1 5)
    (cut10_8_z_up r 1 4)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h9)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)

theorem seed28281 (r : Model) : Yes (asgn r) (seeds 28281) :=
  moveClause r 28281 (sparseMask 0x4b010302c305db06ff078e088f09c709d00a4d0b6b31c332bf32c332f732f9340d3615361738273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7223 r) rfl
  let h8 := neg h (eq7222 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h13)
    (cut4_1_6_8s r h7)
    (cut4_10_6_us r 1 h12)
    (cut4_6_z_10s r 6 h11)
    (cut8_4_z_us r 4 6 h17)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_6_z_10p r 4 h19)
    (cut1_4_8_6s r h8)
    (cut1_8_z_us r 8 4 h16)
    (cut1_10_8_us r 1 h14)
    (cut1_6_8_10s r h6)
    (cut10_4_z_up r 1 6)
    (cut10_8_z_up r 1 4)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut6_4_10_us r 6 h10)
    (cut6_8_10_us r 4 h9)
    (cut6_1_10_8s r h5)
    (cut6_10_z_us r 10 1 h15)

theorem seed28282 (r : Model) : Yes (asgn r) (seeds 28282) :=
  moveClause r 28282 (sparseMask 0x4b010702ac02c305db07c70848088f08ec09cd09d00a4d0b6b31c332cd32d132fb32fd37173719382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_7_us r 4 h11)
    (cut4_1_7_8s r h6)
    (cut4_10_7_us r 1 h10)
    (cut4_7_z_10s r 7 h9)
    (cut8_4_z_us r 4 7 h15)
    (cut8_1_z_us r 4 8 h16)
    (cut8_10_z_up r 4 1 h20)
    (cut8_7_z_10p r 4 h18)
    (cut1_4_8_7s r h7)
    (cut1_8_z_us r 8 4 h14)
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut10_4_z_up r 1 7)
    (cut10_8_z_up r 1 4)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)

theorem seed28283 (r : Model) : Yes (asgn r) (seeds 28283) :=
  moveClause r 28283 (sparseMask 0x9700ff014501ab03d1059905db0625068506c1087d08a108d509d10b6b0b813095309b30b730b931a131a532b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 8 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_2_5_8s r h5)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_2_z_us r 4 8 h22)
    (cut8_0_z_us r 4 2 h23)
    (cut8_5_z_us r 4 0 h17)
    (cut2_4_8_5s r h6)
    (cut2_8_z_us r 8 4 h15)
    (cut2_0_8_us r 2 h12)
    (cut2_5_8_us r 0 h9)
    (cut0_4_z_5s r 2 h11)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h13)
    (cut0_5_z_us r 2 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_8_z_us r 0 4 h14)
    (cut5_2_z_8s r 0 h8)
    (cut5_0_z_us r 0 2 h24)

theorem seed28284 (r : Model) : Yes (asgn r) (seeds 28284) :=
  moveClause r 28284 (sparseMask 0x9700ff028102c303d1059905db063d068506c1088f08a108d50a1d0a5f0b6b30d730db31a131a53267326932b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 8 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_2_5_8s r h5)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_2_z_us r 4 8 h22)
    (cut8_1_z_us r 4 2 h23)
    (cut8_5_z_us r 4 1 h17)
    (cut2_4_8_5s r h6)
    (cut2_8_z_us r 8 4 h15)
    (cut2_1_8_us r 2 h8)
    (cut2_5_8_us r 1 h11)
    (cut1_4_z_5s r 2 h13)
    (cut1_8_z_us r 2 4 h16)
    (cut1_2_z_8s r 2 h9)
    (cut1_5_z_us r 2 1 h19)
    (cut5_4_z_us r 1 5 h21)
    (cut5_8_z_us r 1 4 h14)
    (cut5_2_z_8s r 1 h10)
    (cut5_1_z_us r 1 2 h24)

theorem seed28285 (r : Model) : Yes (asgn r) (seeds 28285) :=
  moveClause r 28285 (sparseMask 0x9700ff03d1049704d9059905db066d068506c108a108b308d50a6d0aed0b6b3191319531a131a5322f323132b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 2 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_2_5_8s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_2_z_us r 4 8 h24)
    (cut8_3_z_us r 4 2 h22)
    (cut8_5_z_us r 4 3 h17)
    (cut2_4_8_5s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut2_3_8_us r 2 h13)
    (cut2_5_8_us r 3 h11)
    (cut3_4_z_5s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut3_2_z_8s r 2 h12)
    (cut3_5_z_us r 2 3 h19)
    (cut5_4_z_us r 3 5 h21)
    (cut5_8_z_us r 3 4 h14)
    (cut5_2_z_8s r 3 h10)
    (cut5_3_z_us r 3 2 h23)

theorem seed28286 (r : Model) : Yes (asgn r) (seeds 28286) :=
  moveClause r 28286 (sparseMask 0x97010f03d103e204d904ea05da05ec08a108b308f6093d094b096e0a6d0b110b6b3191319531bd3283328532ef38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h7)
    (cut4_2_9_8s r h5)
    (cut4_3_9_us r 2 h8)
    (cut4_9_z_us r 9 3 h13)
    (cut8_4_z_9p r 4 h21)
    (cut8_2_z_us r 4 8 h18)
    (cut8_3_z_us r 4 2 h17)
    (cut8_9_z_up r 4 3 h24)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut2_3_8_us r 2 h12)
    (cut2_9_8_us r 3 h10)
    (cut3_4_z_9s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut3_2_z_8s r 2 h11)
    (cut3_9_z_us r 2 3 h14)
    (cut9_4_z_up r 3 9 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut9_2_z_up r 3 8 h19)
    (cut9_3_z_up r 3 2 h20)

theorem seed28287 (r : Model) : Yes (asgn r) (seeds 28287) :=
  moveClause r 28287 (sparseMask 0x97011303d104d905d808a108b309a909b509d00a6d0b150b6b3191319531c5329b329d32ff38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h7)
    (cut4_2_10_8s r h5)
    (cut4_3_10_us r 2 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut8_4_z_10p r 4 h19)
    (cut8_2_z_us r 4 8 h18)
    (cut8_3_z_us r 4 2 h17)
    (cut8_10_z_up r 4 3 h20)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut2_3_8_us r 2 h12)
    (cut2_10_8_us r 3 h10)
    (cut3_4_z_10s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut3_2_z_8s r 2 h11)
    (cut3_10_z_us r 2 3 h14)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed28288 (r : Model) : Yes (asgn r) (seeds 28288) :=
  moveClause r 28288 (sparseMask 0x9700ff03d105b105db0609069b06c1076f079108a108e30a970b6b31a931ad32af32b332b932bb3345356735693669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6658 r) rfl
  let h15 := neg h (eq6656 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 2 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h12)
    (cut4_2_5_8s r h7)
    (cut4_6_5_us r 2 h13)
    (cut4_5_z_6s r 5 h11)
    (cut8_4_z_us r 4 5 h22)
    (cut8_2_z_us r 4 8 h24)
    (cut8_6_z_us r 4 2 h18)
    (cut8_5_z_us r 4 6 h20)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h17)
    (cut2_6_8_us r 2 h15)
    (cut2_5_8_6s r h6)
    (cut6_4_z_us r 2 5 h23)
    (cut6_8_z_us r 2 4 h16)
    (cut6_2_z_8s r 2 h14)
    (cut6_5_z_us r 2 6 h21)
    (cut5_4_6_us r 5 h10)
    (cut5_8_6_us r 4 h9)
    (cut5_2_6_8s r h5)
    (cut5_6_z_us r 6 2 h19)

theorem seed28289 (r : Model) : Yes (asgn r) (seeds 28289) :=
  moveClause r 28289 (sparseMask 0x9700ff03d105c705db060f06af06c1082d084b08a108ef0aa10b6b31b131b532b132b332c532c7335735673569375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 2 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h12)
    (cut4_2_5_8s r h7)
    (cut4_7_5_us r 2 h13)
    (cut4_5_z_7s r 5 h11)
    (cut8_4_z_us r 4 5 h22)
    (cut8_2_z_us r 4 8 h24)
    (cut8_7_z_us r 4 2 h18)
    (cut8_5_z_us r 4 7 h20)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h17)
    (cut2_7_8_us r 2 h15)
    (cut2_5_8_7s r h6)
    (cut7_4_z_us r 2 5 h23)
    (cut7_8_z_us r 2 4 h16)
    (cut7_2_z_8s r 2 h14)
    (cut7_5_z_us r 2 7 h21)
    (cut5_4_7_us r 5 h10)
    (cut5_8_7_us r 4 h9)
    (cut5_2_7_8s r h5)
    (cut5_7_z_us r 7 2 h19)

theorem seed28290 (r : Model) : Yes (asgn r) (seeds 28290) :=
  moveClause r 28290 (sparseMask 0x97010303d105c705db06ed07810791083d084b08a108ef0aa10b6b31b131b532bd32bf32c932cb33df3665366737633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7263 r) rfl
  let h8 := neg h (eq7262 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 2 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h12)
    (cut4_2_6_8s r h7)
    (cut4_7_6_us r 2 h13)
    (cut4_6_z_7s r 6 h11)
    (cut8_4_z_us r 4 6 h22)
    (cut8_2_z_us r 4 8 h24)
    (cut8_7_z_us r 4 2 h18)
    (cut8_6_z_us r 4 7 h20)
    (cut2_4_8_6s r h8)
    (cut2_8_z_us r 8 4 h17)
    (cut2_7_8_us r 2 h15)
    (cut2_6_8_7s r h6)
    (cut7_4_z_us r 2 6 h23)
    (cut7_8_z_us r 2 4 h16)
    (cut7_2_z_8s r 2 h14)
    (cut7_6_z_us r 2 7 h21)
    (cut6_4_7_us r 6 h10)
    (cut6_8_7_us r 4 h9)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h19)

theorem seed28291 (r : Model) : Yes (asgn r) (seeds 28291) :=
  moveClause r 28291 (sparseMask 0x9700ff03d103e205db05ec061b06c006d008a108f60957096e0aaf0b6b31bd32b332b532e332e533833567356938373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 2 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_2_5_8s r h7)
    (cut4_9_5_us r 2 h12)
    (cut4_5_z_9s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_5_z_9p r 4 h21)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut2_9_8_us r 2 h14)
    (cut2_5_8_9s r h6)
    (cut9_4_z_up r 2 5 h20)
    (cut9_8_z_up r 2 4 h23)
    (cut9_2_z_up r 2 8 h19)
    (cut9_5_z_up r 2 9 h22)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut5_2_9_8s r h5)
    (cut5_9_z_us r 9 2 h15)

theorem seed28292 (r : Model) : Yes (asgn r) (seeds 28292) :=
  moveClause r 28292 (sparseMask 0x97010303d103e205db05ec06f90790079e08a108f60961096e0aaf0b6b31bd32bf32c132e732e933ff36653667383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7263 r) rfl
  let h8 := neg h (eq7262 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h13)
    (cut4_2_6_8s r h7)
    (cut4_9_6_us r 2 h12)
    (cut4_6_z_9s r 6 h11)
    (cut8_4_z_us r 4 6 h17)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut8_6_z_9p r 4 h21)
    (cut2_4_8_6s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut2_9_8_us r 2 h14)
    (cut2_6_8_9s r h6)
    (cut9_4_z_up r 2 6 h20)
    (cut9_8_z_up r 2 4 h23)
    (cut9_2_z_up r 2 8 h19)
    (cut9_6_z_up r 2 9 h22)
    (cut6_4_9_us r 6 h10)
    (cut6_8_9_us r 4 h9)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h15)

theorem seed28293 (r : Model) : Yes (asgn r) (seeds 28293) :=
  moveClause r 28293 (sparseMask 0x9700ff03d105db062106be08a109bf09d00ab30b6b31c532b332b732f332f5339735673569384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_2_5_8s r h7)
    (cut4_10_5_us r 2 h12)
    (cut4_5_z_10s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_5_z_10p r 4 h19)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut2_10_8_us r 2 h14)
    (cut2_5_8_10s r h6)
    (cut10_4_z_up r 2 5)
    (cut10_8_z_up r 2 4)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h9)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)

theorem seed28294 (r : Model) : Yes (asgn r) (seeds 28294) :=
  moveClause r 28294 (sparseMask 0xd100ff014501ab04d9059905db0625068506c1087d08b308d509e90b6b0b813097309d30b730b9326f327132b335ab35ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 4 8 3 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_3_5_8s r h5)
    (cut4_0_5_us r 3 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_0_z_us r 4 3 h23)
    (cut8_5_z_us r 4 0 h17)
    (cut3_4_8_5s r h6)
    (cut3_8_z_us r 8 4 h15)
    (cut3_0_8_us r 3 h12)
    (cut3_5_8_us r 0 h9)
    (cut0_4_z_5s r 3 h11)
    (cut0_8_z_us r 3 4 h16)
    (cut0_3_z_8s r 3 h13)
    (cut0_5_z_us r 3 0 h19)
    (cut5_4_z_us r 0 5 h21)
    (cut5_8_z_us r 0 4 h14)
    (cut5_3_z_8s r 0 h8)
    (cut5_0_z_us r 0 3 h24)

theorem seed28295 (r : Model) : Yes (asgn r) (seeds 28295) :=
  moveClause r 28295 (sparseMask 0xd100ff038f03d104d9059905db0655068506c108a108b308d50a8b0ad10b6b30d930dd31913195326f327132b335ab35ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7170 r) rfl
  let h6 := neg h (eq7169 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAlt r.q 4 8 3 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h7)
    (cut4_3_5_8s r h5)
    (cut4_2_5_us r 3 h12)
    (cut4_5_z_us r 5 2 h18)
    (cut8_4_z_us r 4 5 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_2_z_us r 4 3 h23)
    (cut8_5_z_us r 4 2 h17)
    (cut3_4_8_5s r h6)
    (cut3_8_z_us r 8 4 h15)
    (cut3_2_8_us r 3 h10)
    (cut3_5_8_us r 2 h9)
    (cut2_4_z_5s r 3 h13)
    (cut2_8_z_us r 3 4 h16)
    (cut2_3_z_8s r 3 h11)
    (cut2_5_z_us r 3 2 h19)
    (cut5_4_z_us r 2 5 h21)
    (cut5_8_z_us r 2 4 h14)
    (cut5_3_z_8s r 2 h8)
    (cut5_2_z_us r 2 3 h24)

theorem seed28296 (r : Model) : Yes (asgn r) (seeds 28296) :=
  moveClause r 28296 (sparseMask 0xd100ff04d904ea05db05ec061b06c006d008b308f60957096e0b110b6b327b32b332b532e332e5338335ab35ad385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7170 r) rfl
  let h8 := neg h (eq7169 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6761 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 3 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_3_5_8s r h7)
    (cut4_9_5_us r 3 h12)
    (cut4_5_z_9s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_5_z_9p r 4 h21)
    (cut3_4_8_5s r h8)
    (cut3_8_z_us r 8 4 h16)
    (cut3_9_8_us r 3 h14)
    (cut3_5_8_9s r h6)
    (cut9_4_z_up r 3 5 h20)
    (cut9_8_z_up r 3 4 h23)
    (cut9_3_z_up r 3 8 h19)
    (cut9_5_z_up r 3 9 h22)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut5_3_9_8s r h5)
    (cut5_9_z_us r 9 3 h15)

theorem seed28297 (r : Model) : Yes (asgn r) (seeds 28297) :=
  moveClause r 28297 (sparseMask 0xd100ff04d905db062106be08b309bf09d00b150b6b327d32b332b732f332f5339735ab35ad386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7170 r) rfl
  let h8 := neg h (eq7169 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6762 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 3 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_3_5_8s r h7)
    (cut4_10_5_us r 3 h12)
    (cut4_5_z_10s r 5 h11)
    (cut8_4_z_us r 4 5 h17)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_5_z_10p r 4 h19)
    (cut3_4_8_5s r h8)
    (cut3_8_z_us r 8 4 h16)
    (cut3_10_8_us r 3 h14)
    (cut3_5_8_10s r h6)
    (cut10_4_z_up r 3 5)
    (cut10_8_z_up r 3 4)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h9)
    (cut5_3_10_8s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed28298 (r : Model) : Yes (asgn r) (seeds 28298) :=
  moveClause r 28298 (sparseMask 0x52705d8061506c106e7079108d508e3097509c709d00b6b32c332f932ff3363336535ef370138833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7340 r) rfl
  let h8 := neg h (eq7203 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h11)
    (cut4_5_10_8s r h6)
    (cut4_6_10_5s r h8)
    (cut4_10_z_6s r 10 h13)
    (cut8_4_z_10p r 4 h19)
    (cut8_5_z_us r 4 8 h18)
    (cut8_6_z_us r 4 5 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_6_8_us r 5 h10)
    (cut5_10_8_6s r h7)
    (cut6_4_z_10s r 5 h12)
    (cut6_8_z_us r 5 4 h15)
    (cut6_5_z_8s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)

theorem seed28299 (r : Model) : Yes (asgn r) (seeds 28299) :=
  moveClause r 28299 (sparseMask 0x52105da05ec061506c106d007b1084b085608d508ef08f609050969096e0b6b32cf32ed32ef3369336b35e937eb38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7457 r) rfl
  let h8 := neg h (eq7200 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h11)
    (cut4_5_9_8s r h6)
    (cut4_7_9_5s r h8)
    (cut4_9_z_7s r 9 h13)
    (cut8_4_z_9p r 4 h19)
    (cut8_5_z_us r 4 8 h18)
    (cut8_7_z_us r 4 5 h17)
    (cut8_9_z_up r 4 7 h24)
    (cut5_4_8_9s r h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_7_8_us r 5 h10)
    (cut5_9_8_7s r h7)
    (cut7_4_z_9s r 5 h12)
    (cut7_8_z_us r 5 4 h15)
    (cut7_5_z_8s r 5 h9)
    (cut7_9_z_us r 5 7 h14)
    (cut9_4_z_up r 7 9 h20)
    (cut9_8_z_up r 7 4 h23)
    (cut9_5_z_up r 7 8 h21)
    (cut9_7_z_up r 7 5 h22)

theorem seed28300 (r : Model) : Yes (asgn r) (seeds 28300) :=
  moveClause r 28300 (sparseMask 0x52705d8061506c107b1084b08d508ef097909cd09d00b6b32d132fd32ff3369336b35f137ed38833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7458 r) rfl
  let h8 := neg h (eq7204 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6804 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h11)
    (cut4_5_10_8s r h6)
    (cut4_7_10_5s r h8)
    (cut4_10_z_7s r 10 h13)
    (cut8_4_z_10p r 4 h19)
    (cut8_5_z_us r 4 8 h18)
    (cut8_7_z_us r 4 5 h17)
    (cut8_10_z_up r 4 7 h20)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_7_8_us r 5 h10)
    (cut5_10_8_7s r h7)
    (cut7_4_z_10s r 5 h12)
    (cut7_8_z_us r 5 4 h15)
    (cut7_5_z_8s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)

theorem seed28301 (r : Model) : Yes (asgn r) (seeds 28301) :=
  moveClause r 28301 (sparseMask 0x3d00ff016101ab059905db068506c1079108d508e30b6b0b8130df30e731333135313b32b332d9332b332d3363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 4 8 6 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h11)
    (cut4_6_5_8s r h5)
    (cut4_0_5_6s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut8_4_z_us r 4 5 h22)
    (cut8_6_z_us r 4 8 h19)
    (cut8_0_z_us r 4 6 h24)
    (cut8_5_z_us r 4 0 h20)
    (cut6_4_8_us r 5 h10)
    (cut6_8_z_us r 8 4 h17)
    (cut6_0_8_us r 6 h12)
    (cut6_5_8_us r 0 h6)
    (cut0_4_6_5s r h9)
    (cut0_8_6_us r 4 h13)
    (cut0_6_z_8s r 6 h14)
    (cut0_5_6_us r 0 h16)
    (cut5_4_z_us r 0 5 h23)
    (cut5_8_z_us r 0 4 h18)
    (cut5_6_z_8s r 0 h7)
    (cut5_0_z_6s r 0 h15)

theorem seed28302 (r : Model) : Yes (asgn r) (seeds 28302) :=
  moveClause r 28302 (sparseMask 0xff016102f903d1059905db068506c1079108d508e30a8b0b6b31233127313931a931ad32b332d9336333653547354935df) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 6 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h11)
    (cut4_6_5_8s r h5)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h21)
    (cut8_4_z_us r 4 5 h22)
    (cut8_6_z_us r 4 8 h19)
    (cut8_2_z_us r 4 6 h24)
    (cut8_5_z_us r 4 2 h20)
    (cut6_4_8_us r 5 h10)
    (cut6_8_z_us r 8 4 h17)
    (cut6_2_8_us r 6 h12)
    (cut6_5_8_us r 2 h8)
    (cut2_4_6_5s r h7)
    (cut2_8_6_us r 4 h14)
    (cut2_6_z_8s r 6 h13)
    (cut2_5_6_us r 2 h16)
    (cut5_4_z_us r 2 5 h23)
    (cut5_8_z_us r 2 4 h18)
    (cut5_6_z_8s r 2 h9)
    (cut5_2_z_6s r 2 h15)

theorem seed28303 (r : Model) : Yes (asgn r) (seeds 28303) :=
  moveClause r 28303 (sparseMask 0x51505c705db060906af06c106f3079107b1084b08e308ef0b6b32b132cd334133453363336533eb33ed36cf36d137c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7316 r) rfl
  let h8 := neg h (eq7315 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6802 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq741 r) rfl
  fiveTest r.q 4 8 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_7_us r 4 h15)
    (cut4_6_7_8s r h6)
    (cut4_5_7_6s r h8)
    (cut4_7_z_5s r 7 h16)
    (cut8_4_z_us r 4 7 h23)
    (cut8_6_z_us r 4 8 h20)
    (cut8_5_z_us r 4 6 h21)
    (cut8_7_z_us r 4 5 h19)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h18)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h10)
    (cut5_4_6_7s r h7)
    (cut5_8_6_us r 4 h13)
    (cut5_6_z_8s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_4_z_us r 5 7 h24)
    (cut7_8_z_us r 5 4 h17)
    (cut7_6_z_8s r 5 h9)
    (cut7_5_z_us r 5 6 h22)

theorem seed28304 (r : Model) : Yes (asgn r) (seeds 28304) :=
  moveClause r 28304 (sparseMask 0x52105da05ec060906c106d006f30791079e08e308f608fd096e0b6b32b532ef334533493363336533f136e336e5387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7326 r) rfl
  let h8 := neg h (eq7325 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6819 r) rfl
  let h15 := neg h (eq6790 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h14)
    (cut4_6_9_8s r h6)
    (cut4_5_9_6s r h8)
    (cut4_9_z_5s r 9 h15)
    (cut8_4_z_9p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut8_5_z_us r 4 6 h18)
    (cut8_9_z_up r 4 5 h24)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h9)
    (cut5_4_6_9s r h7)
    (cut5_8_6_us r 4 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_9_6_us r 5 h12)
    (cut9_4_z_up r 5 9 h20)
    (cut9_8_z_up r 5 4 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut9_5_z_up r 5 6 h21)

theorem seed28305 (r : Model) : Yes (asgn r) (seeds 28305) :=
  moveClause r 28305 (sparseMask 0x52705d8060906c106f3079108e3097109d00b6b32b732ff3345334d3363336533f536ed36ef38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7331 r) rfl
  let h8 := neg h (eq7330 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6827 r) rfl
  let h15 := neg h (eq6791 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h14)
    (cut4_6_10_8s r h6)
    (cut4_5_10_6s r h8)
    (cut4_10_z_5s r 10 h15)
    (cut8_4_z_10p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut8_5_z_us r 4 6 h18)
    (cut8_10_z_up r 4 5 h20)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h9)
    (cut5_4_6_10s r h7)
    (cut5_8_6_us r 4 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)

theorem seed28306 (r : Model) : Yes (asgn r) (seeds 28306) :=
  moveClause r 28306 (sparseMask 0x52105da05ec06f30791079e07b5084b085608e308ef08f6090509600969096e0b6b32cf32ed32ef33eb33ed36e7387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7327 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h10)
    (cut4_6_9_8s r h6)
    (cut4_7_9_6s r h7)
    (cut4_9_z_7s r 9 h12)
    (cut8_4_z_9p r 4 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_7_z_us r 4 6 h16)
    (cut8_9_z_up r 4 7 h24)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_9_8_7p r h23)
    (cut7_4_z_9s r 6 h11)
    (cut7_8_z_us r 6 4 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_9_z_us r 6 7 h13)
    (cut9_4_z_up r 7 9 h19)
    (cut9_8_z_up r 7 4 h22)
    (cut9_6_z_up r 7 8 h20)
    (cut9_7_z_up r 7 6 h21)

theorem seed28307 (r : Model) : Yes (asgn r) (seeds 28307) :=
  moveClause r 28307 (sparseMask 0x52705d806f3079107b5084b08e308ef097909c609cd09d00b6b32d132fd32ff33eb33ed36f138873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7332 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h10)
    (cut4_6_10_8s r h6)
    (cut4_7_10_6s r h7)
    (cut4_10_z_7s r 10 h12)
    (cut8_4_z_10p r 4 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_7_z_us r 4 6 h16)
    (cut8_10_z_up r 4 7 h20)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_10_8_7p r h19)
    (cut7_4_z_10s r 6 h11)
    (cut7_8_z_us r 6 4 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed28308 (r : Model) : Yes (asgn r) (seeds 28308) :=
  moveClause r 28308 (sparseMask 0xff016105db05ec061b06c006d00791079e08e308f60901096e0b6b32b332d932e332e53349338333f135d335df388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq7189 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6808 r) rfl
  let h15 := neg h (eq6789 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 6 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h15)
    (cut4_6_5_8s r h7)
    (cut4_9_5_6s r h8)
    (cut4_5_z_9s r 5 h13)
    (cut8_4_z_us r 4 5 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut8_5_z_9p r 4 h20)
    (cut6_4_8_us r 5 h14)
    (cut6_8_z_us r 8 4 h16)
    (cut6_9_8_us r 6 h9)
    (cut6_5_8_9s r h5)
    (cut9_4_z_up r 6 5 h19)
    (cut9_8_z_up r 6 4 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_5_z_up r 6 9 h21)
    (cut5_4_9_us r 5 h12)
    (cut5_8_9_us r 4 h10)
    (cut5_6_9_8s r h6)
    (cut5_9_z_6s r 9 h11)

theorem seed28309 (r : Model) : Yes (asgn r) (seeds 28309) :=
  moveClause r 28309 (sparseMask 0x51505db05ec06f307800791079e07c1083c084a085608e308ee08f609010969096e0b6b32cd32eb32ed33f136d537c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7318 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_7_us r 4 h11)
    (cut4_6_7_8s r h6)
    (cut4_9_7_6s r h7)
    (cut4_7_z_9s r 7 h10)
    (cut8_4_z_us r 4 7 h15)
    (cut8_6_z_us r 4 8 h14)
    (cut8_9_z_up r 4 6 h24)
    (cut8_7_z_9p r 4 h20)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h13)
    (cut6_9_8_us r 6 h8)
    (cut6_7_8_9p r h19)
    (cut9_4_z_up r 6 7 h16)
    (cut9_8_z_up r 6 4 h23)
    (cut9_6_z_up r 6 8 h18)
    (cut9_7_z_up r 6 9 h21)
    (cut7_4_9_us r 7 h9)
    (cut7_8_9_up r 4 h22)
    (cut7_6_9_8p r h17)
    (cut7_9_z_us r 9 6 h12)

theorem seed28310 (r : Model) : Yes (asgn r) (seeds 28310) :=
  moveClause r 28310 (sparseMask 0x52705d806f30791079e08e308f60901096e098109c20b6b32f132ff33f136f538873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7334 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq749 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  fiveTest r.q 4 8 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h9)
    (cut4_6_10_8s r h6)
    (cut4_9_10_6s r h7)
    (cut4_10_z_9s r 10 h10)
    (cut8_4_z_10p r 4 h13)
    (cut8_6_z_us r 4 8 h12)
    (cut8_9_z_up r 4 6 h16)
    (cut8_10_z_9p r 4)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h11)
    (cut6_9_8_us r 6 h8)
    (cut6_10_8_9p r h17)
    (cut9_4_z_10p r 6)
    (cut9_8_z_up r 6 4 h15)
    (cut9_6_z_up r 6 8 h14)
    (cut9_10_z_up r 6 9)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)

theorem seed28311 (r : Model) : Yes (asgn r) (seeds 28311) :=
  moveClause r 28311 (sparseMask 0xff016105db062106be079108e3097509d00b6b32b332d932f332f5334d339733f535d535df38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq7190 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6822 r) rfl
  let h13 := neg h (eq6821 r) rfl
  let h14 := neg h (eq6808 r) rfl
  let h15 := neg h (eq6789 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 6 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h15)
    (cut4_6_5_8s r h7)
    (cut4_10_5_6s r h8)
    (cut4_5_z_10s r 5 h13)
    (cut8_4_z_us r 4 5 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_5_z_10p r 4 h19)
    (cut6_4_8_us r 5 h14)
    (cut6_8_z_us r 8 4 h16)
    (cut6_10_8_us r 6 h9)
    (cut6_5_8_10s r h5)
    (cut10_4_z_up r 6 5)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h12)
    (cut5_8_10_us r 4 h10)
    (cut5_6_10_8s r h6)
    (cut5_10_z_6s r 10 h11)

theorem seed28312 (r : Model) : Yes (asgn r) (seeds 28312) :=
  moveClause r 28312 (sparseMask 0x51505db06f3077e079107c7083a084808e308ec097509cd09d00b6b32cd32fb32fd33f536d737c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_7_us r 4 h11)
    (cut4_6_7_8s r h6)
    (cut4_10_7_6s r h7)
    (cut4_7_z_10s r 7 h10)
    (cut8_4_z_us r 4 7 h15)
    (cut8_6_z_us r 4 8 h14)
    (cut8_10_z_up r 4 6 h20)
    (cut8_7_z_10p r 4 h18)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h13)
    (cut6_10_8_us r 6 h8)
    (cut6_7_8_10p r h17)
    (cut10_4_z_up r 6 7)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)
    (cut10_7_z_up r 6 10)
    (cut7_4_10_us r 7 h9)
    (cut7_8_10_up r 4 h19)
    (cut7_6_10_8p r h16)
    (cut7_10_z_us r 10 6 h12)

theorem seed28313 (r : Model) : Yes (asgn r) (seeds 28313) :=
  moveClause r 28313 (sparseMask 0x52105da06f3079108e3090f095c097509d00b6b32ef330133f536eb387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7329 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_9_us r 4 h10)
    (cut4_6_9_8s r h6)
    (cut4_10_9_6s r h7)
    (cut4_9_z_10s r 9 h9)
    (cut8_4_z_9p r 4 h13)
    (cut8_6_z_us r 4 8 h12)
    (cut8_10_z_up r 4 6 h15)
    (cut8_9_z_10p r 4)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h11)
    (cut6_10_8_us r 6 h8)
    (cut6_9_8_10p r h14)
    (cut10_4_z_up r 6 9)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)

theorem seed28314 (r : Model) : Yes (asgn r) (seeds 28314) :=
  moveClause r 28314 (sparseMask 0x4700ff018301ab059905db068506c1084b08d508ef0b6b0b8130e930f131713173317932b332dd332f33313369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6852 r) rfl
  let h9 := neg h (eq6851 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 4 8 7 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut4_0_5_7s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut8_0_z_us r 4 7 h24)
    (cut8_5_z_us r 4 0 h20)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)
    (cut7_0_8_us r 7 h12)
    (cut7_5_8_us r 0 h6)
    (cut0_4_7_5s r h9)
    (cut0_8_7_us r 4 h13)
    (cut0_7_z_8s r 7 h14)
    (cut0_5_7_us r 0 h16)
    (cut5_4_z_us r 0 5 h23)
    (cut5_8_z_us r 0 4 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_0_z_7s r 0 h15)

theorem seed28315 (r : Model) : Yes (asgn r) (seeds 28315) :=
  moveClause r 28315 (sparseMask 0x470103018301ab05b105db075b0791084b08e308ef0b6b0bc73129313131713173317932bf32dd33bd33bf33eb33ed36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6923 r) rfl
  let h9 := neg h (eq6922 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 4 8 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_6_us r 4 h11)
    (cut4_7_6_8s r h5)
    (cut4_0_6_7s r h8)
    (cut4_6_z_us r 6 0 h21)
    (cut8_4_z_us r 4 6 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut8_0_z_us r 4 7 h24)
    (cut8_6_z_us r 4 0 h20)
    (cut7_4_8_us r 6 h10)
    (cut7_8_z_us r 8 4 h17)
    (cut7_0_8_us r 7 h12)
    (cut7_6_8_us r 0 h6)
    (cut0_4_7_6s r h9)
    (cut0_8_7_us r 4 h13)
    (cut0_7_z_8s r 7 h14)
    (cut0_6_7_us r 0 h16)
    (cut6_4_z_us r 0 6 h23)
    (cut6_8_z_us r 0 4 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed28316 (r : Model) : Yes (asgn r) (seeds 28316) :=
  moveClause r 28316 (sparseMask 0xff018301eb02c3059905db068506c1084b08d508ef0a1d0b6b31613165317531af31b332b332dd3369336b34fb34fd35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq7082 r) rfl
  let h7 := neg h (eq7081 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 4 8 7 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut4_1_5_7s r h6)
    (cut4_5_z_us r 5 1 h21)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut8_1_z_us r 4 7 h24)
    (cut8_5_z_us r 4 1 h20)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)
    (cut7_1_8_us r 7 h12)
    (cut7_5_8_us r 1 h8)
    (cut1_4_7_5s r h7)
    (cut1_8_7_us r 4 h14)
    (cut1_7_z_8s r 7 h13)
    (cut1_5_7_us r 1 h16)
    (cut5_4_z_us r 1 5 h23)
    (cut5_8_z_us r 1 4 h18)
    (cut5_7_z_8s r 1 h9)
    (cut5_1_z_7s r 1 h15)

theorem seed28317 (r : Model) : Yes (asgn r) (seeds 28317) :=
  moveClause r 28317 (sparseMask 0xff018302ff03d1059905db068506c1084b08d508ef0a8b0b6b31633167317731b131b532b332dd3369336b3557355935e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 4 8 7 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h21)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut8_2_z_us r 4 7 h24)
    (cut8_5_z_us r 4 2 h20)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)
    (cut7_2_8_us r 7 h12)
    (cut7_5_8_us r 2 h8)
    (cut2_4_7_5s r h7)
    (cut2_8_7_us r 4 h14)
    (cut2_7_z_8s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut5_4_z_us r 2 5 h23)
    (cut5_8_z_us r 2 4 h18)
    (cut5_7_z_8s r 2 h9)
    (cut5_2_z_7s r 2 h15)

theorem seed28318 (r : Model) : Yes (asgn r) (seeds 28318) :=
  moveClause r 28318 (sparseMask 0x52105c605da05ec060f06c106d007bb084b085608ef08f608fd0968096e0b6b32b532ef3357335b3369336b37cf37d1387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7444 r) rfl
  let h7 := neg h (eq7443 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6819 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h12)
    (cut4_7_9_8s r h5)
    (cut4_5_9_7s r h7)
    (cut4_9_z_5s r 9 h13)
    (cut8_4_z_9p r 4 h18)
    (cut8_7_z_us r 4 8 h15)
    (cut8_5_z_us r 4 7 h16)
    (cut8_9_z_up r 4 5 h24)
    (cut7_4_8_9p r h17)
    (cut7_8_z_us r 8 4 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_9_8_up r 5 h23)
    (cut5_4_7_9s r h6)
    (cut5_8_7_us r 4 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_9_7_us r 5 h10)
    (cut9_4_z_up r 5 9 h19)
    (cut9_8_z_up r 5 4 h22)
    (cut9_7_z_up r 5 8 h21)
    (cut9_5_z_up r 5 7 h20)

theorem seed28319 (r : Model) : Yes (asgn r) (seeds 28319) :=
  moveClause r 28319 (sparseMask 0x52705c405d8060f06c107bb084b08ef097109cc09d00b6b32b732ff3357335f3369336b37db37dd388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6827 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h12)
    (cut4_7_10_8s r h5)
    (cut4_5_10_7s r h7)
    (cut4_10_z_5s r 10 h13)
    (cut8_4_z_10p r 4 h18)
    (cut8_7_z_us r 4 8 h15)
    (cut8_5_z_us r 4 7 h16)
    (cut8_10_z_up r 4 5 h20)
    (cut7_4_8_10p r h17)
    (cut7_8_z_us r 8 4 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut5_4_7_10s r h6)
    (cut5_8_7_us r 4 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

end ElevenFiveSAT
