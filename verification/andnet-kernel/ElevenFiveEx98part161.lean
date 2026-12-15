import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25760 (r : Model) : Yes (asgn r) (seeds 25760) :=
  moveClause r 25760 (sparseMask 0x1eb02c005d807bb0848087908ec09b509cc09d00a0d0b753159315d318931af31b332db32dd32ff3753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_10_7_us r 4 h11)
    (cut1_8_7_10s r h5)
    (cut1_7_z_8s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_10_z_us r 1 4 h14)
    (cut4_8_z_10s r 1 h6)
    (cut4_7_z_8s r 1 h8)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut8_1_10_up r 7 h15)
    (cut8_4_10_up r 1 h16)
    (cut8_10_z_up r 10 4 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_1_8_us r 7 h9)
    (cut7_4_8_us r 1 h7)
    (cut7_10_8_up r 4 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed25761 (r : Model) : Yes (asgn r) (seeds 25761) :=
  moveClause r 25761 (sparseMask 0x1f702d405d805ec0879090909b509d00a0d0b7531bb31cf31d331f732df32ff38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h10)
    (cut1_10_9_us r 4 h8)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut4_1_z_9s r 1 h9)
    (cut4_10_z_us r 1 4 h12)
    (cut4_8_z_10s r 1 h6)
    (cut4_9_z_8s r 1 h7)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_1_10_9p r )
    (cut8_4_10_up r 1 h14)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_4_z_up r 8 1 h15)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed25762 (r : Model) : Yes (asgn r) (seeds 25762) :=
  moveClause r 25762 (sparseMask 0x26704190547090f099109b50a0d0ac30b7531c731cb322732833285329532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h15)
    (cut1_10_z_us r 3 4 h14)
    (cut1_9_z_10s r 3 h10)
    (cut1_3_z_9s r 3 h12)
    (cut4_1_z_us r 1 3 h16)
    (cut4_10_z_us r 1 4 h13)
    (cut4_9_z_10s r 1 h5)
    (cut4_3_z_9s r 1 h8)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)
    (cut10_9_z_up r 4 10)
    (cut10_3_z_up r 4 9)
    (cut9_1_10_up r 3)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut9_3_10_up r 9)
    (cut3_1_9_us r 3 h11)
    (cut3_4_9_us r 1 h9)
    (cut3_10_9_us r 4 h7)
    (cut3_9_z_10s r 9 h6)

theorem seed25763 (r : Model) : Yes (asgn r) (seeds 25763) :=
  moveClause r 25763 (sparseMask 0x1eb07c1090f096609b509ca0a0d0b753159315d318931e731eb32eb32ed33013755) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 1 4 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_10_7_us r 4 h11)
    (cut1_9_7_10s r h5)
    (cut1_7_z_9s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_10_z_us r 1 4 h14)
    (cut4_9_z_10s r 1 h6)
    (cut4_7_z_9s r 1 h8)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_1_10_up r 7)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_1_9_us r 7 h9)
    (cut7_4_9_us r 1 h7)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed25764 (r : Model) : Yes (asgn r) (seeds 25764) :=
  moveClause r 25764 (sparseMask 0x37008b0145016d0299038f03a706250655069b07030719076f09d10a1d0bc730713077307b308130e53121312534df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7068 r) rfl
  let h6 := neg h (eq7067 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6508 r) rfl
  let h11 := neg h (eq6505 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 1 5 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h8)
    (cut1_2_6_5s r h6)
    (cut1_0_6_us r 2 h10)
    (cut1_6_z_us r 6 0 h15)
    (cut5_1_z_6s r 1 h7)
    (cut5_2_z_us r 1 5 h21)
    (cut5_0_z_us r 1 2 h24)
    (cut5_6_z_us r 1 0 h14)
    (cut2_1_5_6s r h5)
    (cut2_5_z_us r 5 1 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_6_5_us r 0 h9)
    (cut0_1_z_6s r 2 h11)
    (cut0_5_z_us r 2 1 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_6_z_us r 2 0 h16)
    (cut6_1_z_us r 0 6 h22)
    (cut6_5_z_us r 0 1 h17)
    (cut6_2_z_us r 0 5 h20)
    (cut6_0_z_us r 0 2 h23)

theorem seed25765 (r : Model) : Yes (asgn r) (seeds 25765) :=
  moveClause r 25765 (sparseMask 0x41008b0145018f02af038f03bd0625065506af07cb07df082d09d10a1d0c0b307130773087308d30ef3161316534f334f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7078 r) rfl
  let h6 := neg h (eq7077 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 1 5 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h8)
    (cut1_2_7_5s r h6)
    (cut1_0_7_us r 2 h10)
    (cut1_7_z_us r 7 0 h15)
    (cut5_1_z_7s r 1 h7)
    (cut5_2_z_us r 1 5 h21)
    (cut5_0_z_us r 1 2 h24)
    (cut5_7_z_us r 1 0 h14)
    (cut2_1_5_7s r h5)
    (cut2_5_z_us r 5 1 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_7_5_us r 0 h9)
    (cut0_1_z_7s r 2 h11)
    (cut0_5_z_us r 2 1 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_7_z_us r 2 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_5_z_us r 0 1 h17)
    (cut7_2_z_us r 0 5 h20)
    (cut7_0_z_us r 0 2 h23)

theorem seed25766 (r : Model) : Yes (asgn r) (seeds 25766) :=
  moveClause r 25766 (sparseMask 0x4b008b014501ab02c3038f03d10625065506c1087d088f08d509d10a1d0c4d307130773093309930f9319f31a335073509) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7088 r) rfl
  let h6 := neg h (eq7087 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 1 5 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h8)
    (cut1_2_8_5s r h6)
    (cut1_0_8_us r 2 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut5_1_z_8s r 1 h7)
    (cut5_2_z_us r 1 5 h21)
    (cut5_0_z_us r 1 2 h24)
    (cut5_8_z_us r 1 0 h14)
    (cut2_1_5_8s r h5)
    (cut2_5_z_us r 5 1 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_8_5_us r 0 h9)
    (cut0_1_z_8s r 2 h11)
    (cut0_5_z_us r 2 1 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_8_z_us r 2 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_5_z_us r 0 1 h17)
    (cut8_2_z_us r 0 5 h20)
    (cut8_0_z_us r 0 2 h23)

theorem seed25767 (r : Model) : Yes (asgn r) (seeds 25767) :=
  moveClause r 25767 (sparseMask 0x41008b02af038f03bd049704c50655066d06af07df0807082d0a1d0a6d0b0330d130d530ef315131553161316534f334f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7078 r) rfl
  let h6 := neg h (eq7077 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6614 r) rfl
  let h10 := neg h (eq6612 r) rfl
  let h11 := neg h (eq6563 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 5 2 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h8)
    (cut1_2_7_5s r h6)
    (cut1_3_7_us r 2 h10)
    (cut1_7_z_us r 7 3 h16)
    (cut5_1_z_7s r 1 h7)
    (cut5_2_z_us r 1 5 h23)
    (cut5_3_z_us r 1 2 h21)
    (cut5_7_z_us r 1 3 h14)
    (cut2_1_5_7s r h5)
    (cut2_5_z_us r 5 1 h19)
    (cut2_3_5_us r 2 h13)
    (cut2_7_5_us r 3 h11)
    (cut3_1_z_7s r 2 h9)
    (cut3_5_z_us r 2 1 h18)
    (cut3_2_z_5s r 2 h12)
    (cut3_7_z_us r 2 3 h15)
    (cut7_1_z_us r 3 7 h24)
    (cut7_5_z_us r 3 1 h17)
    (cut7_2_z_us r 3 5 h22)
    (cut7_3_z_us r 3 2 h20)

theorem seed25768 (r : Model) : Yes (asgn r) (seeds 25768) :=
  moveClause r 25768 (sparseMask 0x55008b02d4038f03e2049704ea0655066d06d00921093d09570a1d0a6d0b1130d130d5310331c731cb31d731db351b351d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7098 r) rfl
  let h6 := neg h (eq7097 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h8)
    (cut1_2_9_5s r h6)
    (cut1_3_9_us r 2 h10)
    (cut1_9_z_us r 9 3 h16)
    (cut5_1_z_9s r 1 h7)
    (cut5_2_z_us r 1 5 h20)
    (cut5_3_z_us r 1 2 h19)
    (cut5_9_z_us r 1 3 h14)
    (cut2_1_5_9s r h5)
    (cut2_5_z_us r 5 1 h18)
    (cut2_3_5_us r 2 h13)
    (cut2_9_5_us r 3 h11)
    (cut3_1_z_9s r 2 h9)
    (cut3_5_z_us r 2 1 h17)
    (cut3_2_z_5s r 2 h12)
    (cut3_9_z_us r 2 3 h15)
    (cut9_1_z_up r 3 9 h21)
    (cut9_5_z_up r 3 1 h24)
    (cut9_2_z_up r 3 5 h22)
    (cut9_3_z_up r 3 2 h23)

theorem seed25769 (r : Model) : Yes (asgn r) (seeds 25769) :=
  moveClause r 25769 (sparseMask 0x37008b0299038f03a7059905b106550685069b0719075b076f0a1d0a7d0b5930d930dd30e53119311d3121312534df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7068 r) rfl
  let h6 := neg h (eq7067 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6586 r) rfl
  let h10 := neg h (eq6584 r) rfl
  let h11 := neg h (eq6558 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 5 2 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h8)
    (cut1_2_6_5s r h6)
    (cut1_4_6_us r 2 h10)
    (cut1_6_z_us r 6 4 h16)
    (cut5_1_z_6s r 1 h7)
    (cut5_2_z_us r 1 5 h23)
    (cut5_4_z_us r 1 2 h21)
    (cut5_6_z_us r 1 4 h14)
    (cut2_1_5_6s r h5)
    (cut2_5_z_us r 5 1 h19)
    (cut2_4_5_us r 2 h13)
    (cut2_6_5_us r 4 h11)
    (cut4_1_z_6s r 2 h9)
    (cut4_5_z_us r 2 1 h18)
    (cut4_2_z_5s r 2 h12)
    (cut4_6_z_us r 2 4 h15)
    (cut6_1_z_us r 4 6 h24)
    (cut6_5_z_us r 4 1 h17)
    (cut6_2_z_us r 4 5 h22)
    (cut6_4_z_us r 4 2 h20)

theorem seed25770 (r : Model) : Yes (asgn r) (seeds 25770) :=
  moveClause r 25770 (sparseMask 0x4b008b02c3038f03d1059905db0655068506c1088f08c508d50a1d0a7d0b6b30d930dd30f93197319b319f31a335073509) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7088 r) rfl
  let h6 := neg h (eq7087 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 5 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h8)
    (cut1_2_8_5s r h6)
    (cut1_4_8_us r 2 h10)
    (cut1_8_z_us r 8 4 h16)
    (cut5_1_z_8s r 1 h7)
    (cut5_2_z_us r 1 5 h23)
    (cut5_4_z_us r 1 2 h21)
    (cut5_8_z_us r 1 4 h14)
    (cut2_1_5_8s r h5)
    (cut2_5_z_us r 5 1 h19)
    (cut2_4_5_us r 2 h13)
    (cut2_8_5_us r 4 h11)
    (cut4_1_z_8s r 2 h9)
    (cut4_5_z_us r 2 1 h18)
    (cut4_2_z_5s r 2 h12)
    (cut4_8_z_us r 2 4 h15)
    (cut8_1_z_us r 4 8 h24)
    (cut8_5_z_us r 4 1 h17)
    (cut8_2_z_us r 4 5 h22)
    (cut8_4_z_us r 4 2 h20)

theorem seed25771 (r : Model) : Yes (asgn r) (seeds 25771) :=
  moveClause r 25771 (sparseMask 0x281029902f3038f03a7050f05b1063d0655069b0719075b076f0a1d0a970b2530e53119311d322b322d32b932bb35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6586 r) rfl
  let h12 := neg h (eq6584 r) rfl
  let h13 := neg h (eq6558 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 2 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h19)
    (cut1_2_z_5s r 4 h10)
    (cut1_6_z_us r 4 2 h16)
    (cut1_4_z_6s r 4 h12)
    (cut5_1_z_us r 1 4 h24)
    (cut5_2_z_us r 1 5 h22)
    (cut5_6_z_us r 1 2 h14)
    (cut5_4_z_6s r 1 h7)
    (cut2_1_5_us r 4 h9)
    (cut2_5_z_us r 5 1 h18)
    (cut2_6_5_us r 2 h13)
    (cut2_4_5_6s r h6)
    (cut6_1_z_us r 2 4 h23)
    (cut6_5_z_us r 2 1 h17)
    (cut6_2_z_us r 2 5 h21)
    (cut6_4_z_us r 2 6 h20)
    (cut4_1_6_us r 4 h11)
    (cut4_5_6_us r 1 h8)
    (cut4_2_6_5s r h5)
    (cut4_6_z_us r 6 2 h15)

theorem seed25772 (r : Model) : Yes (asgn r) (seeds 25772) :=
  moveClause r 25772 (sparseMask 0x1eb02af02f3038f03a703bd0655069b06af076f078107b5083d0a1d0a9730e5312d316131653169316d334134f334f5354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq7078 r) rfl
  let h7 := neg h (eq7077 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 2 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h12)
    (cut1_2_7_5s r h7)
    (cut1_6_7_us r 2 h10)
    (cut1_7_z_6s r 7 h13)
    (cut5_1_z_7s r 1 h11)
    (cut5_2_z_us r 1 5 h23)
    (cut5_6_z_us r 1 2 h17)
    (cut5_7_z_6s r 1 h8)
    (cut2_1_5_7s r h6)
    (cut2_5_z_us r 5 1 h20)
    (cut2_6_5_us r 2 h14)
    (cut2_7_5_6s r h5)
    (cut6_1_z_7s r 2 h9)
    (cut6_5_z_us r 2 1 h19)
    (cut6_2_z_us r 2 5 h22)
    (cut6_7_z_us r 2 6 h15)
    (cut7_1_z_us r 6 7 h24)
    (cut7_5_z_us r 6 1 h18)
    (cut7_2_z_us r 6 5 h21)
    (cut7_6_z_us r 6 2 h16)

theorem seed25773 (r : Model) : Yes (asgn r) (seeds 25773) :=
  moveClause r 25773 (sparseMask 0x1fd02f3038f03a70655069b076f097509c70a1d0a9730e5314b320b320f32133217334d352f35313551) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq7108 r) rfl
  let h7 := neg h (eq7107 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 5 2 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_2_10_5s r h7)
    (cut1_6_10_us r 2 h10)
    (cut1_10_z_6s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_2_z_us r 1 5 h20)
    (cut5_6_z_us r 1 2 h16)
    (cut5_10_z_6s r 1 h8)
    (cut2_1_5_10s r h6)
    (cut2_5_z_us r 5 1 h18)
    (cut2_6_5_us r 2 h14)
    (cut2_10_5_6s r h5)
    (cut6_1_z_10s r 2 h9)
    (cut6_5_z_us r 2 1 h17)
    (cut6_2_z_us r 2 5 h19)
    (cut6_10_z_us r 2 6 h15)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)

theorem seed25774 (r : Model) : Yes (asgn r) (seeds 25774) :=
  moveClause r 25774 (sparseMask 0x28102af02f3038f03bd051505c7063d065506af07df081b082d0a1d0aa10b2530ef3159315d322b322d32c532c735573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6618 r) rfl
  let h12 := neg h (eq6616 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 2 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h19)
    (cut1_2_z_5s r 4 h10)
    (cut1_7_z_us r 4 2 h16)
    (cut1_4_z_7s r 4 h12)
    (cut5_1_z_us r 1 4 h24)
    (cut5_2_z_us r 1 5 h22)
    (cut5_7_z_us r 1 2 h14)
    (cut5_4_z_7s r 1 h7)
    (cut2_1_5_us r 4 h9)
    (cut2_5_z_us r 5 1 h18)
    (cut2_7_5_us r 2 h13)
    (cut2_4_5_7s r h6)
    (cut7_1_z_us r 2 4 h23)
    (cut7_5_z_us r 2 1 h17)
    (cut7_2_z_us r 2 5 h21)
    (cut7_4_z_us r 2 7 h20)
    (cut4_1_7_us r 4 h11)
    (cut4_5_7_us r 1 h8)
    (cut4_2_7_5s r h5)
    (cut4_7_z_us r 7 2 h15)

theorem seed25775 (r : Model) : Yes (asgn r) (seeds 25775) :=
  moveClause r 25775 (sparseMask 0x1fd02f3038f03bd065506af082d097909cd0a1d0aa130ef3189320b320f321b321f335f352f35313561) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq7108 r) rfl
  let h7 := neg h (eq7107 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 5 2 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_2_10_5s r h7)
    (cut1_7_10_us r 2 h10)
    (cut1_10_z_7s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_2_z_us r 1 5 h20)
    (cut5_7_z_us r 1 2 h16)
    (cut5_10_z_7s r 1 h8)
    (cut2_1_5_10s r h6)
    (cut2_5_z_us r 5 1 h18)
    (cut2_7_5_us r 2 h14)
    (cut2_10_5_7s r h5)
    (cut7_1_z_10s r 2 h9)
    (cut7_5_z_us r 2 1 h17)
    (cut7_2_z_us r 2 5 h19)
    (cut7_10_z_us r 2 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)

theorem seed25776 (r : Model) : Yes (asgn r) (seeds 25776) :=
  moveClause r 25776 (sparseMask 0x37008b02c3038f03d1065506c106f3079108d508e30a1d0aa930f931213125313731a731ab31ad3363336534df34e1356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq7068 r) rfl
  let h7 := neg h (eq7067 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 5 2 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h15)
    (cut1_2_6_5s r h7)
    (cut1_8_6_us r 2 h13)
    (cut1_6_z_8s r 6 h12)
    (cut5_1_z_6s r 1 h14)
    (cut5_2_z_us r 1 5 h23)
    (cut5_8_z_us r 1 2 h18)
    (cut5_6_z_8s r 1 h9)
    (cut2_1_5_6s r h6)
    (cut2_5_z_us r 5 1 h21)
    (cut2_8_5_us r 2 h16)
    (cut2_6_5_8s r h5)
    (cut8_1_z_us r 2 6 h24)
    (cut8_5_z_us r 2 1 h20)
    (cut8_2_z_us r 2 5 h22)
    (cut8_6_z_us r 2 8 h19)
    (cut6_1_8_us r 6 h11)
    (cut6_5_8_us r 1 h8)
    (cut6_2_8_us r 5 h10)
    (cut6_8_z_us r 8 2 h17)

theorem seed25777 (r : Model) : Yes (asgn r) (seeds 25777) :=
  moveClause r 25777 (sparseMask 0x41008b02c3038f03d1065506c107bb084b08d508ef0a1d0aa930f931613165317531af31b331b53369336b34f334f5356d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7138 r) rfl
  let h6 := neg h (eq7078 r) rfl
  let h7 := neg h (eq7077 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6630 r) rfl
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
  fiveTestAlt r.q 1 5 2 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h15)
    (cut1_2_7_5s r h7)
    (cut1_8_7_us r 2 h13)
    (cut1_7_z_8s r 7 h12)
    (cut5_1_z_7s r 1 h14)
    (cut5_2_z_us r 1 5 h23)
    (cut5_8_z_us r 1 2 h18)
    (cut5_7_z_8s r 1 h9)
    (cut2_1_5_7s r h6)
    (cut2_5_z_us r 5 1 h21)
    (cut2_8_5_us r 2 h16)
    (cut2_7_5_8s r h5)
    (cut8_1_z_us r 2 7 h24)
    (cut8_5_z_us r 2 1 h20)
    (cut8_2_z_us r 2 5 h22)
    (cut8_7_z_us r 2 8 h19)
    (cut7_1_8_us r 7 h11)
    (cut7_5_8_us r 1 h8)
    (cut7_2_8_us r 5 h10)
    (cut7_8_z_us r 8 2 h17)

theorem seed25778 (r : Model) : Yes (asgn r) (seeds 25778) :=
  moveClause r 25778 (sparseMask 0x1eb02f3038f065507c709bf09cd0a1d0ab3310d316131653189321b321f32213391339334f334f5358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq7078 r) rfl
  let h7 := neg h (eq7077 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 5 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h15)
    (cut1_2_7_5s r h7)
    (cut1_10_7_us r 2 h13)
    (cut1_7_z_10s r 7 h12)
    (cut5_1_z_7s r 1 h14)
    (cut5_2_z_us r 1 5 h20)
    (cut5_10_z_us r 1 2 h18)
    (cut5_7_z_10s r 1 h9)
    (cut2_1_5_7s r h6)
    (cut2_5_z_us r 5 1 h19)
    (cut2_10_5_us r 2 h16)
    (cut2_7_5_10s r h5)
    (cut10_1_z_up r 2 7)
    (cut10_5_z_up r 2 1)
    (cut10_2_z_up r 2 5)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_us r 7 h11)
    (cut7_5_10_us r 1 h8)
    (cut7_2_10_us r 5 h10)
    (cut7_10_z_us r 10 2 h17)

theorem seed25779 (r : Model) : Yes (asgn r) (seeds 25779) :=
  moveClause r 25779 (sparseMask 0x41008b038f065507c709bf09cd0a1d0ab3310d316131653189321b321f32213391339334f334f5358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq7078 r) rfl
  let h7 := neg h (eq7077 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 1 5 2 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h15)
    (cut1_2_7_5s r h7)
    (cut1_10_7_us r 2 h13)
    (cut1_7_z_10s r 7 h12)
    (cut5_1_z_7s r 1 h14)
    (cut5_2_z_us r 1 5 h20)
    (cut5_10_z_us r 1 2 h18)
    (cut5_7_z_10s r 1 h9)
    (cut2_1_5_7s r h6)
    (cut2_5_z_us r 5 1 h19)
    (cut2_10_5_us r 2 h16)
    (cut2_7_5_10s r h5)
    (cut10_1_z_up r 2 7)
    (cut10_5_z_up r 2 1)
    (cut10_2_z_up r 2 5)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_us r 7 h11)
    (cut7_5_10_us r 1 h8)
    (cut7_2_10_us r 5 h10)
    (cut7_10_z_us r 10 2 h17)

theorem seed25780 (r : Model) : Yes (asgn r) (seeds 25780) :=
  moveClause r 25780 (sparseMask 0x4b008b02c0038f03ce065506be087909bf09d00a1d0ab3310d319f31a331c33223339735073509358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq7088 r) rfl
  let h7 := neg h (eq7087 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 5 2 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h12)
    (cut1_2_8_5s r h7)
    (cut1_10_8_us r 2 h10)
    (cut1_8_z_10s r 8 h9)
    (cut5_1_z_8s r 1 h11)
    (cut5_2_z_us r 1 5 h16)
    (cut5_10_z_us r 1 2 h14)
    (cut5_8_z_10s r 1 h8)
    (cut2_1_5_8s r h6)
    (cut2_5_z_us r 5 1 h15)
    (cut2_10_5_us r 2 h13)
    (cut2_8_5_10s r h5)
    (cut10_1_z_up r 2 8)
    (cut10_5_z_up r 2 1)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h19)
    (cut8_2_10_up r 5 h18)
    (cut8_10_z_up r 10 2 h20)

theorem seed25781 (r : Model) : Yes (asgn r) (seeds 25781) :=
  moveClause r 25781 (sparseMask 0x3700c50145016d0299049704af0625066d069b07030719076f09e90a1d0bc730733079307b308131213125323334e334e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1509 r) rfl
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
  fiveTestAlt r.q 1 5 3 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h9)
    (cut1_3_6_5s r h6)
    (cut1_0_6_us r 3 h10)
    (cut1_6_z_us r 6 0 h15)
    (cut5_1_z_6s r 1 h8)
    (cut5_3_z_us r 1 5 h21)
    (cut5_0_z_us r 1 3 h24)
    (cut5_6_z_us r 1 0 h14)
    (cut3_1_5_6s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_6_5_us r 0 h7)
    (cut0_1_z_6s r 3 h11)
    (cut0_5_z_us r 3 1 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_6_z_us r 3 0 h16)
    (cut6_1_z_us r 0 6 h22)
    (cut6_5_z_us r 0 1 h17)
    (cut6_3_z_us r 0 5 h20)
    (cut6_0_z_us r 0 3 h23)

theorem seed25782 (r : Model) : Yes (asgn r) (seeds 25782) :=
  moveClause r 25782 (sparseMask 0x4100c50145018f02af049704c50625066d06af07cb07df082d09e90a1d0c0b307330793087308d31613165323534f734f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 1 5 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h9)
    (cut1_3_7_5s r h6)
    (cut1_0_7_us r 3 h10)
    (cut1_7_z_us r 7 0 h15)
    (cut5_1_z_7s r 1 h8)
    (cut5_3_z_us r 1 5 h21)
    (cut5_0_z_us r 1 3 h24)
    (cut5_7_z_us r 1 0 h14)
    (cut3_1_5_7s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_7_5_us r 0 h7)
    (cut0_1_z_7s r 3 h11)
    (cut0_5_z_us r 3 1 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_5_z_us r 0 1 h17)
    (cut7_3_z_us r 0 5 h20)
    (cut7_0_z_us r 0 3 h23)

theorem seed25783 (r : Model) : Yes (asgn r) (seeds 25783) :=
  moveClause r 25783 (sparseMask 0x4b00c5014501ab02c3049704d90625066d06c1087d088f08d509e90a1d0c4d3073307930933099319f31a33237350b350d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 1 5 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h9)
    (cut1_3_8_5s r h6)
    (cut1_0_8_us r 3 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut5_1_z_8s r 1 h8)
    (cut5_3_z_us r 1 5 h21)
    (cut5_0_z_us r 1 3 h24)
    (cut5_8_z_us r 1 0 h14)
    (cut3_1_5_8s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_8_5_us r 0 h7)
    (cut0_1_z_8s r 3 h11)
    (cut0_5_z_us r 3 1 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_8_z_us r 3 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_5_z_us r 0 1 h17)
    (cut8_3_z_us r 0 5 h20)
    (cut8_0_z_us r 0 3 h23)

theorem seed25784 (r : Model) : Yes (asgn r) (seeds 25784) :=
  moveClause r 25784 (sparseMask 0x5500c5014501c002d4049704ea0625066d06d009130921095709e90a1d0c8d30733079309f30a531d731db3239351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h9)
    (cut1_3_9_5s r h6)
    (cut1_0_9_us r 3 h10)
    (cut1_9_z_us r 9 0 h15)
    (cut5_1_z_9s r 1 h8)
    (cut5_3_z_us r 1 5 h19)
    (cut5_0_z_us r 1 3 h20)
    (cut5_9_z_us r 1 0 h14)
    (cut3_1_5_9s r h5)
    (cut3_5_z_us r 5 1 h17)
    (cut3_0_5_us r 3 h12)
    (cut3_9_5_us r 0 h7)
    (cut0_1_z_9s r 3 h11)
    (cut0_5_z_us r 3 1 h18)
    (cut0_3_z_5s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_1_z_up r 0 9 h22)
    (cut9_5_z_up r 0 1 h24)
    (cut9_3_z_up r 0 5 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed25785 (r : Model) : Yes (asgn r) (seeds 25785) :=
  moveClause r 25785 (sparseMask 0x4100c502af038f03bd049704c50655066d06af07df07f3082d0a1d0aa10ad130d130d53161316532353251325334f734f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7080 r) rfl
  let h6 := neg h (eq7079 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 5 3 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h11)
    (cut1_3_7_5s r h6)
    (cut1_2_7_us r 3 h8)
    (cut1_7_z_us r 7 2 h16)
    (cut5_1_z_7s r 1 h10)
    (cut5_3_z_us r 1 5 h21)
    (cut5_2_z_us r 1 3 h23)
    (cut5_7_z_us r 1 2 h14)
    (cut3_1_5_7s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_2_5_us r 3 h12)
    (cut3_7_5_us r 2 h9)
    (cut2_1_z_7s r 3 h7)
    (cut2_5_z_us r 3 1 h19)
    (cut2_3_z_5s r 3 h13)
    (cut2_7_z_us r 3 2 h15)
    (cut7_1_z_us r 2 7 h24)
    (cut7_5_z_us r 2 1 h17)
    (cut7_3_z_us r 2 5 h20)
    (cut7_2_z_us r 2 3 h22)

theorem seed25786 (r : Model) : Yes (asgn r) (seeds 25786) :=
  moveClause r 25786 (sparseMask 0x4b00c502c3038f03d1049704d90655066d06c1088f08a108d50a1d0aa90ad130d130d5319f31a3323732673269350b350d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1366 r) rfl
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
  fiveTestAlt r.q 1 5 3 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h11)
    (cut1_3_8_5s r h6)
    (cut1_2_8_us r 3 h8)
    (cut1_8_z_us r 8 2 h16)
    (cut5_1_z_8s r 1 h10)
    (cut5_3_z_us r 1 5 h21)
    (cut5_2_z_us r 1 3 h23)
    (cut5_8_z_us r 1 2 h14)
    (cut3_1_5_8s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_2_5_us r 3 h12)
    (cut3_8_5_us r 2 h9)
    (cut2_1_z_8s r 3 h7)
    (cut2_5_z_us r 3 1 h19)
    (cut2_3_z_5s r 3 h13)
    (cut2_8_z_us r 3 2 h15)
    (cut8_1_z_us r 2 8 h24)
    (cut8_5_z_us r 2 1 h17)
    (cut8_3_z_us r 2 5 h20)
    (cut8_2_z_us r 2 3 h22)

theorem seed25787 (r : Model) : Yes (asgn r) (seeds 25787) :=
  moveClause r 25787 (sparseMask 0x5500c502d4038f03e2049704ea0655066d06d00921092f09570a1d0aaf0ad130d130d531d731db3239327f3281351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h11)
    (cut1_3_9_5s r h6)
    (cut1_2_9_us r 3 h8)
    (cut1_9_z_us r 9 2 h16)
    (cut5_1_z_9s r 1 h10)
    (cut5_3_z_us r 1 5 h19)
    (cut5_2_z_us r 1 3 h20)
    (cut5_9_z_us r 1 2 h14)
    (cut3_1_5_9s r h5)
    (cut3_5_z_us r 5 1 h17)
    (cut3_2_5_us r 3 h12)
    (cut3_9_5_us r 2 h9)
    (cut2_1_z_9s r 3 h7)
    (cut2_5_z_us r 3 1 h18)
    (cut2_3_z_5s r 3 h13)
    (cut2_9_z_us r 3 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_5_z_up r 2 1 h24)
    (cut9_3_z_up r 2 5 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed25788 (r : Model) : Yes (asgn r) (seeds 25788) :=
  moveClause r 25788 (sparseMask 0x5f00c5038f04970655066d0991099d09bf0a1d0ab30ad130d130d5320b320f323b3297329935333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 1 5 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_3_10_5s r h6)
    (cut1_2_10_us r 3 h8)
    (cut1_10_z_us r 10 2 h16)
    (cut5_1_z_10s r 1 h10)
    (cut5_3_z_us r 1 5 h19)
    (cut5_2_z_us r 1 3 h20)
    (cut5_10_z_us r 1 2 h14)
    (cut3_1_5_10s r h5)
    (cut3_5_z_us r 5 1 h17)
    (cut3_2_5_us r 3 h12)
    (cut3_10_5_us r 2 h9)
    (cut2_1_z_10s r 3 h7)
    (cut2_5_z_us r 3 1 h18)
    (cut2_3_z_5s r 3 h13)
    (cut2_10_z_us r 3 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)

theorem seed25789 (r : Model) : Yes (asgn r) (seeds 25789) :=
  moveClause r 25789 (sparseMask 0x5f00c504970599066d0685099109b509bf0a1d0adf0b7532033207320b320f322f3231323b35333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 1 5 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_3_10_5s r h6)
    (cut1_4_10_us r 3 h13)
    (cut1_10_z_us r 10 4 h16)
    (cut5_1_z_10s r 1 h10)
    (cut5_3_z_us r 1 5 h20)
    (cut5_4_z_us r 1 3 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut3_1_5_10s r h5)
    (cut3_5_z_us r 5 1 h18)
    (cut3_4_5_us r 3 h9)
    (cut3_10_5_us r 4 h7)
    (cut4_1_z_10s r 3 h12)
    (cut4_5_z_us r 3 1 h17)
    (cut4_3_z_5s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_1_z_up r 4 10)
    (cut10_5_z_up r 4 1)
    (cut10_3_z_up r 4 5)
    (cut10_4_z_up r 4 3)

theorem seed25790 (r : Model) : Yes (asgn r) (seeds 25790) :=
  moveClause r 25790 (sparseMask 0x28102990401049704af050f05b1063d066d069b0719075b076f0a1d0af90b2530cf30d33119311d323332b932bb35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7158 r) rfl
  let h6 := neg h (eq7157 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h19)
    (cut1_3_z_5s r 4 h13)
    (cut1_6_z_us r 4 3 h16)
    (cut1_4_z_6s r 4 h11)
    (cut5_1_z_us r 1 4 h24)
    (cut5_3_z_us r 1 5 h22)
    (cut5_6_z_us r 1 3 h14)
    (cut5_4_z_6s r 1 h7)
    (cut3_1_5_us r 4 h12)
    (cut3_5_z_us r 5 1 h18)
    (cut3_6_5_us r 3 h9)
    (cut3_4_5_6s r h6)
    (cut6_1_z_us r 3 4 h23)
    (cut6_5_z_us r 3 1 h17)
    (cut6_3_z_us r 3 5 h21)
    (cut6_4_z_us r 3 6 h20)
    (cut4_1_6_us r 4 h10)
    (cut4_5_6_us r 1 h8)
    (cut4_3_6_5s r h5)
    (cut4_6_z_us r 6 3 h15)

theorem seed25791 (r : Model) : Yes (asgn r) (seeds 25791) :=
  moveClause r 25791 (sparseMask 0x1eb02af0401049704af04c5066d069b06af076f078107b5083d0a1d0af9312d316131653169316d3233334134f734f93597) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq7080 r) rfl
  let h7 := neg h (eq7079 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 3 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h13)
    (cut1_3_7_5s r h7)
    (cut1_6_7_us r 3 h11)
    (cut1_7_z_6s r 7 h14)
    (cut5_1_z_7s r 1 h12)
    (cut5_3_z_us r 1 5 h23)
    (cut5_6_z_us r 1 3 h17)
    (cut5_7_z_6s r 1 h8)
    (cut3_1_5_7s r h6)
    (cut3_5_z_us r 5 1 h20)
    (cut3_6_5_us r 3 h9)
    (cut3_7_5_6s r h5)
    (cut6_1_z_7s r 3 h10)
    (cut6_5_z_us r 3 1 h19)
    (cut6_3_z_us r 3 5 h22)
    (cut6_7_z_us r 3 6 h15)
    (cut7_1_z_us r 6 7 h24)
    (cut7_5_z_us r 6 1 h18)
    (cut7_3_z_us r 6 5 h21)
    (cut7_6_z_us r 6 3 h16)

theorem seed25792 (r : Model) : Yes (asgn r) (seeds 25792) :=
  moveClause r 25792 (sparseMask 0x1f102c30401049704af04d9066d069b06c1076f0791086908e30a1d0af93137319f31a331a731ab32333345350b350d3599) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7160 r) rfl
  let h6 := neg h (eq7090 r) rfl
  let h7 := neg h (eq7089 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 5 3 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_3_8_5s r h7)
    (cut1_6_8_us r 3 h11)
    (cut1_8_z_6s r 8 h14)
    (cut5_1_z_8s r 1 h12)
    (cut5_3_z_us r 1 5 h23)
    (cut5_6_z_us r 1 3 h17)
    (cut5_8_z_6s r 1 h8)
    (cut3_1_5_8s r h6)
    (cut3_5_z_us r 5 1 h20)
    (cut3_6_5_us r 3 h9)
    (cut3_8_5_6s r h5)
    (cut6_1_z_8s r 3 h10)
    (cut6_5_z_us r 3 1 h19)
    (cut6_3_z_us r 3 5 h22)
    (cut6_8_z_us r 3 6 h15)
    (cut8_1_z_us r 6 8 h24)
    (cut8_5_z_us r 6 1 h18)
    (cut8_3_z_us r 6 5 h21)
    (cut8_6_z_us r 6 3 h16)

theorem seed25793 (r : Model) : Yes (asgn r) (seeds 25793) :=
  moveClause r 25793 (sparseMask 0x28102af0401049704c5051505c7063d066d06af07df081b082d0a1d0b030b2530cf30d33159315d323532c532c7359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 3 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h19)
    (cut1_3_z_5s r 4 h13)
    (cut1_7_z_us r 4 3 h16)
    (cut1_4_z_7s r 4 h11)
    (cut5_1_z_us r 1 4 h24)
    (cut5_3_z_us r 1 5 h22)
    (cut5_7_z_us r 1 3 h14)
    (cut5_4_z_7s r 1 h7)
    (cut3_1_5_us r 4 h12)
    (cut3_5_z_us r 5 1 h18)
    (cut3_7_5_us r 3 h9)
    (cut3_4_5_7s r h6)
    (cut7_1_z_us r 3 4 h23)
    (cut7_5_z_us r 3 1 h17)
    (cut7_3_z_us r 3 5 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut4_1_7_us r 4 h10)
    (cut4_5_7_us r 1 h8)
    (cut4_3_7_5s r h5)
    (cut4_7_z_us r 7 3 h15)

theorem seed25794 (r : Model) : Yes (asgn r) (seeds 25794) :=
  moveClause r 25794 (sparseMask 0x4b00c502c3049704c504d9066d06af06c1082d084b086d08ef0a1d0b033175319f31a331af31b332353357350b350d35a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7166 r) rfl
  let h6 := neg h (eq7090 r) rfl
  let h7 := neg h (eq7089 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 5 3 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_3_8_5s r h7)
    (cut1_7_8_us r 3 h11)
    (cut1_8_z_7s r 8 h14)
    (cut5_1_z_8s r 1 h12)
    (cut5_3_z_us r 1 5 h23)
    (cut5_7_z_us r 1 3 h17)
    (cut5_8_z_7s r 1 h8)
    (cut3_1_5_8s r h6)
    (cut3_5_z_us r 5 1 h20)
    (cut3_7_5_us r 3 h9)
    (cut3_8_5_7s r h5)
    (cut7_1_z_8s r 3 h10)
    (cut7_5_z_us r 3 1 h19)
    (cut7_3_z_us r 3 5 h22)
    (cut7_8_z_us r 3 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_5_z_us r 7 1 h18)
    (cut8_3_z_us r 7 5 h21)
    (cut8_7_z_us r 7 3 h16)

theorem seed25795 (r : Model) : Yes (asgn r) (seeds 25795) :=
  moveClause r 25795 (sparseMask 0x5500c502d4049704c504ea066d06af06d0082d0856090509690a1d0b03317f31d731db31e731eb3235335b351f352135a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq7100 r) rfl
  let h7 := neg h (eq7099 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 5 3 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_3_9_5s r h7)
    (cut1_7_9_us r 3 h11)
    (cut1_9_z_7s r 9 h14)
    (cut5_1_z_9s r 1 h12)
    (cut5_3_z_us r 1 5 h20)
    (cut5_7_z_us r 1 3 h16)
    (cut5_9_z_7s r 1 h8)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h18)
    (cut3_7_5_us r 3 h9)
    (cut3_9_5_7s r h5)
    (cut7_1_z_9s r 3 h10)
    (cut7_5_z_us r 3 1 h17)
    (cut7_3_z_us r 3 5 h19)
    (cut7_9_z_us r 3 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_5_z_up r 7 1 h23)
    (cut9_3_z_up r 7 5 h22)
    (cut9_7_z_up r 7 3 h24)

theorem seed25796 (r : Model) : Yes (asgn r) (seeds 25796) :=
  moveClause r 25796 (sparseMask 0x1fd0401049704c5066d06af082d097909cd0a1d0b033189320b320f321b321f3235335f3533353535a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq7110 r) rfl
  let h7 := neg h (eq7109 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 1 5 3 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_3_10_5s r h7)
    (cut1_7_10_us r 3 h11)
    (cut1_10_z_7s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_3_z_us r 1 5 h20)
    (cut5_7_z_us r 1 3 h16)
    (cut5_10_z_7s r 1 h8)
    (cut3_1_5_10s r h6)
    (cut3_5_z_us r 5 1 h18)
    (cut3_7_5_us r 3 h9)
    (cut3_10_5_7s r h5)
    (cut7_1_z_10s r 3 h10)
    (cut7_5_z_us r 3 1 h17)
    (cut7_3_z_us r 3 5 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)

theorem seed25797 (r : Model) : Yes (asgn r) (seeds 25797) :=
  moveClause r 25797 (sparseMask 0x5500c502c202d4049704d904ea066d06c106d008d508f60909096e0a1d0b0b31bb31d731db31ef3237336f351f352135b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq7100 r) rfl
  let h7 := neg h (eq7099 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 5 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h12)
    (cut1_3_9_5s r h7)
    (cut1_8_9_us r 3 h10)
    (cut1_9_z_8s r 9 h13)
    (cut5_1_z_9s r 1 h11)
    (cut5_3_z_us r 1 5 h18)
    (cut5_8_z_us r 1 3 h14)
    (cut5_9_z_8s r 1 h8)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h16)
    (cut3_8_5_us r 3 h9)
    (cut3_9_5_8s r h5)
    (cut8_1_z_9p r 3 h19)
    (cut8_5_z_us r 3 1 h15)
    (cut8_3_z_us r 3 5 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_5_z_up r 8 1 h22)
    (cut9_3_z_up r 8 5 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed25798 (r : Model) : Yes (asgn r) (seeds 25798) :=
  moveClause r 25798 (sparseMask 0x28102d4030b03e20401049704ea063d066d06d00921092f09570a1d0a5f0b1130cf30d331d931dd3239327f328135733575) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7142 r) rfl
  let h6 := neg h (eq7141 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 3 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h18)
    (cut1_3_z_5s r 2 h13)
    (cut1_9_z_us r 2 3 h16)
    (cut1_2_z_9s r 2 h8)
    (cut5_1_z_us r 1 2 h20)
    (cut5_3_z_us r 1 5 h19)
    (cut5_9_z_us r 1 3 h14)
    (cut5_2_z_9s r 1 h10)
    (cut3_1_5_us r 2 h12)
    (cut3_5_z_us r 5 1 h17)
    (cut3_9_5_us r 3 h9)
    (cut3_2_5_9s r h5)
    (cut9_1_z_up r 3 2 h21)
    (cut9_5_z_up r 3 1 h24)
    (cut9_3_z_up r 3 5 h23)
    (cut9_2_z_up r 3 9 h22)
    (cut2_1_9_us r 2 h7)
    (cut2_5_9_us r 1 h11)
    (cut2_3_9_5s r h6)
    (cut2_9_z_us r 9 3 h15)

theorem seed25799 (r : Model) : Yes (asgn r) (seeds 25799) :=
  moveClause r 25799 (sparseMask 0x4100c502d4049704ea066d06d007c10856095709690a1d0b1131613165317f31e731eb32393291337d337f34f734f935bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7178 r) rfl
  let h6 := neg h (eq7080 r) rfl
  let h7 := neg h (eq7079 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 5 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h16)
    (cut1_3_7_5s r h7)
    (cut1_9_7_us r 3 h14)
    (cut1_7_z_9s r 7 h13)
    (cut5_1_z_7s r 1 h15)
    (cut5_3_z_us r 1 5 h20)
    (cut5_9_z_us r 1 3 h18)
    (cut5_7_z_9s r 1 h9)
    (cut3_1_5_7s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut3_9_5_us r 3 h11)
    (cut3_7_5_9s r h5)
    (cut9_1_z_up r 3 7 h21)
    (cut9_5_z_up r 3 1 h23)
    (cut9_3_z_up r 3 5 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_1_9_us r 7 h12)
    (cut7_5_9_us r 1 h8)
    (cut7_3_9_us r 5 h10)
    (cut7_9_z_us r 9 3 h17)

theorem seed25800 (r : Model) : Yes (asgn r) (seeds 25800) :=
  moveClause r 25800 (sparseMask 0x4b00c502c202d4049704d804ea066d06c006d0087308f60957096e0a1d0b11319f31a331bb31ef32393383350b350d35bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq7090 r) rfl
  let h7 := neg h (eq7089 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 5 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_3_8_5s r h7)
    (cut1_9_8_us r 3 h11)
    (cut1_8_z_9s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_9_z_us r 1 3 h14)
    (cut5_8_z_9s r 1 h8)
    (cut3_1_5_8s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_9_5_us r 3 h9)
    (cut3_8_5_9s r h5)
    (cut9_1_z_up r 3 8 h18)
    (cut9_5_z_up r 3 1 h22)
    (cut9_3_z_up r 3 5 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_5_9_up r 1 h21)
    (cut8_3_9_up r 5 h19)
    (cut8_9_z_up r 9 3 h24)

theorem seed25801 (r : Model) : Yes (asgn r) (seeds 25801) :=
  moveClause r 25801 (sparseMask 0x281031104010497063d066d0991099d09bf0a1d0a5f0b1530cf30d3320d3211323b3297329935833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 3 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h18)
    (cut1_3_z_5s r 2 h13)
    (cut1_10_z_us r 2 3 h16)
    (cut1_2_z_10s r 2 h8)
    (cut5_1_z_us r 1 2 h20)
    (cut5_3_z_us r 1 5 h19)
    (cut5_10_z_us r 1 3 h14)
    (cut5_2_z_10s r 1 h10)
    (cut3_1_5_us r 2 h12)
    (cut3_5_z_us r 5 1 h17)
    (cut3_10_5_us r 3 h9)
    (cut3_2_5_10s r h5)
    (cut10_1_z_up r 3 2)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_2_z_up r 3 10)
    (cut2_1_10_us r 2 h7)
    (cut2_5_10_us r 1 h11)
    (cut2_3_10_5s r h6)
    (cut2_10_z_us r 10 3 h15)

theorem seed25802 (r : Model) : Yes (asgn r) (seeds 25802) :=
  moveClause r 25802 (sparseMask 0x281040104970527063d066d099109b509bf0a1d0b150b2530cf30d332033207323b32f332f535c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq6822 r) rfl
  let h8 := neg h (eq6821 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h18)
    (cut1_3_z_5s r 4 h13)
    (cut1_10_z_us r 4 3 h16)
    (cut1_4_z_10s r 4 h11)
    (cut5_1_z_us r 1 4 h20)
    (cut5_3_z_us r 1 5 h19)
    (cut5_10_z_us r 1 3 h14)
    (cut5_4_z_10s r 1 h7)
    (cut3_1_5_us r 4 h12)
    (cut3_5_z_us r 5 1 h17)
    (cut3_10_5_us r 3 h9)
    (cut3_4_5_10s r h6)
    (cut10_1_z_up r 3 4)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut4_1_10_us r 4 h10)
    (cut4_5_10_us r 1 h8)
    (cut4_3_10_5s r h5)
    (cut4_10_z_us r 10 3 h15)

theorem seed25803 (r : Model) : Yes (asgn r) (seeds 25803) :=
  moveClause r 25803 (sparseMask 0x1e504010497066d06ff09bf09c70a1d0b1531213125314b32133217323b32a5338b338d34e334e535c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq7070 r) rfl
  let h7 := neg h (eq7069 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 1 5 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h16)
    (cut1_3_6_5s r h7)
    (cut1_10_6_us r 3 h14)
    (cut1_6_z_10s r 6 h13)
    (cut5_1_z_6s r 1 h15)
    (cut5_3_z_us r 1 5 h20)
    (cut5_10_z_us r 1 3 h18)
    (cut5_6_z_10s r 1 h9)
    (cut3_1_5_6s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut3_10_5_us r 3 h11)
    (cut3_6_5_10s r h5)
    (cut10_1_z_up r 3 6)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_6_z_up r 3 10)
    (cut6_1_10_us r 6 h12)
    (cut6_5_10_us r 1 h8)
    (cut6_3_10_us r 5 h10)
    (cut6_10_z_us r 10 3 h17)

theorem seed25804 (r : Model) : Yes (asgn r) (seeds 25804) :=
  moveClause r 25804 (sparseMask 0x1eb04010497066d07c709bf09cd0a1d0b15316131653189321b321f323b32a93391339334f734f935c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTest r.q 1 5 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h16)
    (cut1_3_7_5s r h7)
    (cut1_10_7_us r 3 h14)
    (cut1_7_z_10s r 7 h13)
    (cut5_1_z_7s r 1 h15)
    (cut5_3_z_us r 1 5 h20)
    (cut5_10_z_us r 1 3 h18)
    (cut5_7_z_10s r 1 h9)
    (cut3_1_5_7s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut3_10_5_us r 3 h11)
    (cut3_7_5_10s r h5)
    (cut10_1_z_up r 3 7)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut7_1_10_us r 7 h12)
    (cut7_5_10_us r 1 h8)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h17)

theorem seed25805 (r : Model) : Yes (asgn r) (seeds 25805) :=
  moveClause r 25805 (sparseMask 0x4100c50497066d07c709bf09cd0a1d0b15316131653189321b321f323b32a93391339334f734f935c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 1 5 3 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h16)
    (cut1_3_7_5s r h7)
    (cut1_10_7_us r 3 h14)
    (cut1_7_z_10s r 7 h13)
    (cut5_1_z_7s r 1 h15)
    (cut5_3_z_us r 1 5 h20)
    (cut5_10_z_us r 1 3 h18)
    (cut5_7_z_10s r 1 h9)
    (cut3_1_5_7s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut3_10_5_us r 3 h11)
    (cut3_7_5_10s r h5)
    (cut10_1_z_up r 3 7)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut7_1_10_us r 7 h12)
    (cut7_5_10_us r 1 h8)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h17)

theorem seed25806 (r : Model) : Yes (asgn r) (seeds 25806) :=
  moveClause r 25806 (sparseMask 0x1f102c00401049704d6066d06be087909bf09d00a1d0b15319f31a331c33223323b3397350b350d35cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq7090 r) rfl
  let h7 := neg h (eq7089 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_3_8_5s r h7)
    (cut1_10_8_us r 3 h11)
    (cut1_8_z_10s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut5_8_z_10s r 1 h8)
    (cut3_1_5_8s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_8_5_10s r h5)
    (cut10_1_z_up r 3 8)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h19)
    (cut8_3_10_up r 5 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed25807 (r : Model) : Yes (asgn r) (seeds 25807) :=
  moveClause r 25807 (sparseMask 0x4b00c502c0049704d6066d06be087909bf09d00a1d0b15319f31a331c33223323b3397350b350d35cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq7090 r) rfl
  let h7 := neg h (eq7089 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 5 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_3_8_5s r h7)
    (cut1_10_8_us r 3 h11)
    (cut1_8_z_10s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut5_8_z_10s r 1 h8)
    (cut3_1_5_8s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_8_5_10s r h5)
    (cut10_1_z_up r 3 8)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h19)
    (cut8_3_10_up r 5 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed25808 (r : Model) : Yes (asgn r) (seeds 25808) :=
  moveClause r 25808 (sparseMask 0x1f704010497066d090f09bf0a1d0b1531d731db31f73227323b339b351f352135cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq7100 r) rfl
  let h7 := neg h (eq7099 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTest r.q 1 5 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_3_9_5s r h7)
    (cut1_10_9_us r 3 h11)
    (cut1_9_z_10s r 9 h10)
    (cut5_1_z_9s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut5_9_z_10s r 1 h8)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_9_5_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)

theorem seed25809 (r : Model) : Yes (asgn r) (seeds 25809) :=
  moveClause r 25809 (sparseMask 0x5500c50497066d090f09bf0a1d0b1531d731db31f73227323b339b351f352135cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq7100 r) rfl
  let h7 := neg h (eq7099 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTestAlt r.q 1 5 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_3_9_5s r h7)
    (cut1_10_9_us r 3 h11)
    (cut1_9_z_10s r 9 h10)
    (cut5_1_z_9s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut5_9_z_10s r 1 h8)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_9_5_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)

theorem seed25810 (r : Model) : Yes (asgn r) (seeds 25810) :=
  moveClause r 25810 (sparseMask 0x4100ff0145018f02af059905c70625068506af07cb07df082d09fd0a1d0c0b3087308d30b730b93161316532b134fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 1 5 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h9)
    (cut1_4_7_5s r h6)
    (cut1_0_7_us r 4 h12)
    (cut1_7_z_us r 7 0 h15)
    (cut5_1_z_7s r 1 h8)
    (cut5_4_z_us r 1 5 h21)
    (cut5_0_z_us r 1 4 h24)
    (cut5_7_z_us r 1 0 h14)
    (cut4_1_5_7s r h5)
    (cut4_5_z_us r 5 1 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_7_5_us r 0 h7)
    (cut0_1_z_7s r 4 h13)
    (cut0_5_z_us r 4 1 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_1_z_us r 0 7 h22)
    (cut7_5_z_us r 0 1 h17)
    (cut7_4_z_us r 0 5 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed25811 (r : Model) : Yes (asgn r) (seeds 25811) :=
  moveClause r 25811 (sparseMask 0x4b00ff014501ab02c3059905db0625068506c1087d088f08d509fd0a1d0c4d3093309930b730b9319f31a332b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 1 5 4 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h9)
    (cut1_4_8_5s r h6)
    (cut1_0_8_us r 4 h12)
    (cut1_8_z_us r 8 0 h15)
    (cut5_1_z_8s r 1 h8)
    (cut5_4_z_us r 1 5 h21)
    (cut5_0_z_us r 1 4 h24)
    (cut5_8_z_us r 1 0 h14)
    (cut4_1_5_8s r h5)
    (cut4_5_z_us r 5 1 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_8_5_us r 0 h7)
    (cut0_1_z_8s r 4 h13)
    (cut0_5_z_us r 4 1 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_8_z_us r 4 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_5_z_us r 0 1 h17)
    (cut8_4_z_us r 0 5 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed25812 (r : Model) : Yes (asgn r) (seeds 25812) :=
  moveClause r 25812 (sparseMask 0x5500ff014501c002d4059905ec0625068506d009130921095709fd0a1d0c8d309f30a530b730b931d731db32b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 4 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h9)
    (cut1_4_9_5s r h6)
    (cut1_0_9_us r 4 h12)
    (cut1_9_z_us r 9 0 h15)
    (cut5_1_z_9s r 1 h8)
    (cut5_4_z_us r 1 5 h19)
    (cut5_0_z_us r 1 4 h20)
    (cut5_9_z_us r 1 0 h14)
    (cut4_1_5_9s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_0_5_us r 4 h10)
    (cut4_9_5_us r 0 h7)
    (cut0_1_z_9s r 4 h13)
    (cut0_5_z_us r 4 1 h18)
    (cut0_4_z_5s r 4 h11)
    (cut0_9_z_us r 4 0 h16)
    (cut9_1_z_up r 0 9 h22)
    (cut9_5_z_up r 0 1 h24)
    (cut9_4_z_up r 0 5 h23)
    (cut9_0_z_up r 0 4 h21)

theorem seed25813 (r : Model) : Yes (asgn r) (seeds 25813) :=
  moveClause r 25813 (sparseMask 0x5f00ff01450599062506850985099109bf09fd0a1d0ccb30ab30b130b730b9320b320f32b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAlt r.q 1 5 4 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h9)
    (cut1_4_10_5s r h6)
    (cut1_0_10_us r 4 h12)
    (cut1_10_z_us r 10 0 h15)
    (cut5_1_z_10s r 1 h8)
    (cut5_4_z_us r 1 5 h19)
    (cut5_0_z_us r 1 4 h20)
    (cut5_10_z_us r 1 0 h14)
    (cut4_1_5_10s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_0_5_us r 4 h10)
    (cut4_10_5_us r 0 h7)
    (cut0_1_z_10s r 4 h13)
    (cut0_5_z_us r 4 1 h18)
    (cut0_4_z_5s r 4 h11)
    (cut0_10_z_us r 4 0 h16)
    (cut10_1_z_up r 0 10)
    (cut10_5_z_up r 0 1)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)

theorem seed25814 (r : Model) : Yes (asgn r) (seeds 25814) :=
  moveClause r 25814 (sparseMask 0x4100ff02af038f03bd059905c70655068506af07df07f3082d0a1d0aa10b3330d930dd316131653251325332b134fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1362 r) rfl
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
  fiveTestAlt r.q 1 5 4 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h11)
    (cut1_4_7_5s r h6)
    (cut1_2_7_us r 4 h9)
    (cut1_7_z_us r 7 2 h16)
    (cut5_1_z_7s r 1 h10)
    (cut5_4_z_us r 1 5 h21)
    (cut5_2_z_us r 1 4 h23)
    (cut5_7_z_us r 1 2 h14)
    (cut4_1_5_7s r h5)
    (cut4_5_z_us r 5 1 h18)
    (cut4_2_5_us r 4 h12)
    (cut4_7_5_us r 2 h7)
    (cut2_1_z_7s r 4 h8)
    (cut2_5_z_us r 4 1 h19)
    (cut2_4_z_5s r 4 h13)
    (cut2_7_z_us r 4 2 h15)
    (cut7_1_z_us r 2 7 h24)
    (cut7_5_z_us r 2 1 h17)
    (cut7_4_z_us r 2 5 h20)
    (cut7_2_z_us r 2 4 h22)

theorem seed25815 (r : Model) : Yes (asgn r) (seeds 25815) :=
  moveClause r 25815 (sparseMask 0x4b00ff02c3038f03d1059905db0655068506c1088f08a108d50a1d0aa90b3330d930dd319f31a33267326932b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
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
  fiveTestAlt r.q 1 5 4 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h11)
    (cut1_4_8_5s r h6)
    (cut1_2_8_us r 4 h9)
    (cut1_8_z_us r 8 2 h16)
    (cut5_1_z_8s r 1 h10)
    (cut5_4_z_us r 1 5 h21)
    (cut5_2_z_us r 1 4 h23)
    (cut5_8_z_us r 1 2 h14)
    (cut4_1_5_8s r h5)
    (cut4_5_z_us r 5 1 h18)
    (cut4_2_5_us r 4 h12)
    (cut4_8_5_us r 2 h7)
    (cut2_1_z_8s r 4 h8)
    (cut2_5_z_us r 4 1 h19)
    (cut2_4_z_5s r 4 h13)
    (cut2_8_z_us r 4 2 h15)
    (cut8_1_z_us r 2 8 h24)
    (cut8_5_z_us r 2 1 h17)
    (cut8_4_z_us r 2 5 h20)
    (cut8_2_z_us r 2 4 h22)

theorem seed25816 (r : Model) : Yes (asgn r) (seeds 25816) :=
  moveClause r 25816 (sparseMask 0x1f702d4038f03e20509059905ec0655068506d00921092f09570a1d0aaf0b3330d930dd31d731db327f328132b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 4 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h11)
    (cut1_4_9_5s r h6)
    (cut1_2_9_us r 4 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut5_1_z_9s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_2_z_us r 1 4 h20)
    (cut5_9_z_us r 1 2 h14)
    (cut4_1_5_9s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_2_5_us r 4 h12)
    (cut4_9_5_us r 2 h7)
    (cut2_1_z_9s r 4 h8)
    (cut2_5_z_us r 4 1 h18)
    (cut2_4_z_5s r 4 h13)
    (cut2_9_z_us r 4 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_5_z_up r 2 1 h24)
    (cut9_4_z_up r 2 5 h23)
    (cut9_2_z_up r 2 4 h22)

theorem seed25817 (r : Model) : Yes (asgn r) (seeds 25817) :=
  moveClause r 25817 (sparseMask 0x5500ff02d4038f03e2059905ec0655068506d00921092f09570a1d0aaf0b3330d930dd31d731db327f328132b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 4 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h11)
    (cut1_4_9_5s r h6)
    (cut1_2_9_us r 4 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut5_1_z_9s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_2_z_us r 1 4 h20)
    (cut5_9_z_us r 1 2 h14)
    (cut4_1_5_9s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_2_5_us r 4 h12)
    (cut4_9_5_us r 2 h7)
    (cut2_1_z_9s r 4 h8)
    (cut2_5_z_us r 4 1 h18)
    (cut2_4_z_5s r 4 h13)
    (cut2_9_z_us r 4 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_5_z_up r 2 1 h24)
    (cut9_4_z_up r 2 5 h23)
    (cut9_2_z_up r 2 4 h22)

theorem seed25818 (r : Model) : Yes (asgn r) (seeds 25818) :=
  moveClause r 25818 (sparseMask 0x1fd038f05090599065506850991099d09bf0a1d0ab30b3330d930dd320b320f3297329932b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 5 4 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_4_10_5s r h6)
    (cut1_2_10_us r 4 h9)
    (cut1_10_z_us r 10 2 h16)
    (cut5_1_z_10s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_2_z_us r 1 4 h20)
    (cut5_10_z_us r 1 2 h14)
    (cut4_1_5_10s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_2_5_us r 4 h12)
    (cut4_10_5_us r 2 h7)
    (cut2_1_z_10s r 4 h8)
    (cut2_5_z_us r 4 1 h18)
    (cut2_4_z_5s r 4 h13)
    (cut2_10_z_us r 4 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed25819 (r : Model) : Yes (asgn r) (seeds 25819) :=
  moveClause r 25819 (sparseMask 0x5f00ff038f0599065506850991099d09bf0a1d0ab30b3330d930dd320b320f3297329932b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 1 5 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_4_10_5s r h6)
    (cut1_2_10_us r 4 h9)
    (cut1_10_z_us r 10 2 h16)
    (cut5_1_z_10s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_2_z_us r 1 4 h20)
    (cut5_10_z_us r 1 2 h14)
    (cut4_1_5_10s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_2_5_us r 4 h12)
    (cut4_10_5_us r 2 h7)
    (cut2_1_z_10s r 4 h8)
    (cut2_5_z_us r 4 1 h18)
    (cut2_4_z_5s r 4 h13)
    (cut2_10_z_us r 4 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed25820 (r : Model) : Yes (asgn r) (seeds 25820) :=
  moveClause r 25820 (sparseMask 0x4b00ff02c3049704d9059905db066d068506c1088f08b308d50a1d0b0b0b41318f3193319f31a3322f323132b3350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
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
  fiveTestAlt r.q 1 5 4 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h11)
    (cut1_4_8_5s r h6)
    (cut1_3_8_us r 4 h13)
    (cut1_8_z_us r 8 3 h16)
    (cut5_1_z_8s r 1 h10)
    (cut5_4_z_us r 1 5 h21)
    (cut5_3_z_us r 1 4 h23)
    (cut5_8_z_us r 1 3 h14)
    (cut4_1_5_8s r h5)
    (cut4_5_z_us r 5 1 h18)
    (cut4_3_5_us r 4 h8)
    (cut4_8_5_us r 3 h7)
    (cut3_1_z_8s r 4 h12)
    (cut3_5_z_us r 4 1 h19)
    (cut3_4_z_5s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_1_z_us r 3 8 h24)
    (cut8_5_z_us r 3 1 h17)
    (cut8_4_z_us r 3 5 h20)
    (cut8_3_z_us r 3 4 h22)

theorem seed25821 (r : Model) : Yes (asgn r) (seeds 25821) :=
  moveClause r 25821 (sparseMask 0x5500ff02d4049704ea059905ec066d068506d00921093d09570a1d0b110b4131c731cb31d731db322f323132b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 4 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h11)
    (cut1_4_9_5s r h6)
    (cut1_3_9_us r 4 h13)
    (cut1_9_z_us r 9 3 h16)
    (cut5_1_z_9s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_3_z_us r 1 4 h20)
    (cut5_9_z_us r 1 3 h14)
    (cut4_1_5_9s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_9_5_us r 3 h7)
    (cut3_1_z_9s r 4 h12)
    (cut3_5_z_us r 4 1 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_1_z_up r 3 9 h21)
    (cut9_5_z_up r 3 1 h24)
    (cut9_4_z_up r 3 5 h23)
    (cut9_3_z_up r 3 4 h22)

theorem seed25822 (r : Model) : Yes (asgn r) (seeds 25822) :=
  moveClause r 25822 (sparseMask 0x5f00ff04970599066d0685099109a909bf0a1d0b150b4131fb31ff320b320f322f323132b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 1 5 4 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_4_10_5s r h6)
    (cut1_3_10_us r 4 h13)
    (cut1_10_z_us r 10 3 h16)
    (cut5_1_z_10s r 1 h10)
    (cut5_4_z_us r 1 5 h19)
    (cut5_3_z_us r 1 4 h20)
    (cut5_10_z_us r 1 3 h14)
    (cut4_1_5_10s r h5)
    (cut4_5_z_us r 5 1 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_10_5_us r 3 h7)
    (cut3_1_z_10s r 4 h12)
    (cut3_5_z_us r 4 1 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_1_z_up r 3 10)
    (cut10_5_z_up r 3 1)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed25823 (r : Model) : Yes (asgn r) (seeds 25823) :=
  moveClause r 25823 (sparseMask 0x2810299040704af0509059905b1063d0685069b07190745076f0a1d0ac30b5930d730db311131153245324732af35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq517 r) rfl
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
  fiveTest r.q 1 5 4 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h19)
    (cut1_4_z_5s r 3 h13)
    (cut1_6_z_us r 3 4 h16)
    (cut1_3_z_6s r 3 h11)
    (cut5_1_z_us r 1 3 h24)
    (cut5_4_z_us r 1 5 h21)
    (cut5_6_z_us r 1 4 h14)
    (cut5_3_z_6s r 1 h8)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h7)
    (cut4_3_5_6s r h5)
    (cut6_1_z_us r 4 3 h23)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h20)
    (cut6_3_z_us r 4 6 h22)
    (cut3_1_6_us r 3 h10)
    (cut3_5_6_us r 1 h9)
    (cut3_4_6_5s r h6)
    (cut3_6_z_us r 6 4 h15)

theorem seed25824 (r : Model) : Yes (asgn r) (seeds 25824) :=
  moveClause r 25824 (sparseMask 0x4100ff02af059905b105c70685069b06af076f078107b5083d0a1d0b59312d316131653169316d32af334134fb34fd35cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq7082 r) rfl
  let h7 := neg h (eq7081 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 5 4 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h13)
    (cut1_4_7_5s r h7)
    (cut1_6_7_us r 4 h11)
    (cut1_7_z_6s r 7 h14)
    (cut5_1_z_7s r 1 h12)
    (cut5_4_z_us r 1 5 h23)
    (cut5_6_z_us r 1 4 h17)
    (cut5_7_z_6s r 1 h8)
    (cut4_1_5_7s r h6)
    (cut4_5_z_us r 5 1 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_7_5_6s r h5)
    (cut6_1_z_7s r 4 h10)
    (cut6_5_z_us r 4 1 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_7_z_us r 4 6 h15)
    (cut7_1_z_us r 6 7 h24)
    (cut7_5_z_us r 6 1 h18)
    (cut7_4_z_us r 6 5 h21)
    (cut7_6_z_us r 6 4 h16)

theorem seed25825 (r : Model) : Yes (asgn r) (seeds 25825) :=
  moveClause r 25825 (sparseMask 0x4b00ff02c3059905b105db0685069b06c1076f0791086908e30a1d0b593137319f31a331a731ab32af3345350f351135d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 5 4 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_4_8_5s r h7)
    (cut1_6_8_us r 4 h11)
    (cut1_8_z_6s r 8 h14)
    (cut5_1_z_8s r 1 h12)
    (cut5_4_z_us r 1 5 h23)
    (cut5_6_z_us r 1 4 h17)
    (cut5_8_z_6s r 1 h8)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_8_5_6s r h5)
    (cut6_1_z_8s r 4 h10)
    (cut6_5_z_us r 4 1 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_8_z_us r 4 6 h15)
    (cut8_1_z_us r 6 8 h24)
    (cut8_5_z_us r 6 1 h18)
    (cut8_4_z_us r 6 5 h21)
    (cut8_6_z_us r 6 4 h16)

theorem seed25826 (r : Model) : Yes (asgn r) (seeds 25826) :=
  moveClause r 25826 (sparseMask 0x1f702d40509059905b105ec0685069b06d0076f079e090109610a1d0b59314131d731db31df31e332af33493523352535d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7189 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_4_9_5s r h7)
    (cut1_6_9_us r 4 h11)
    (cut1_9_z_6s r 9 h14)
    (cut5_1_z_9s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_6_z_us r 1 4 h16)
    (cut5_9_z_6s r 1 h8)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_9_5_6s r h5)
    (cut6_1_z_9s r 4 h10)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_9_z_us r 4 6 h15)
    (cut9_1_z_up r 6 9 h21)
    (cut9_5_z_up r 6 1 h23)
    (cut9_4_z_up r 6 5 h22)
    (cut9_6_z_up r 6 4 h24)

theorem seed25827 (r : Model) : Yes (asgn r) (seeds 25827) :=
  moveClause r 25827 (sparseMask 0x5500ff02d4059905b105ec0685069b06d0076f079e090109610a1d0b59314131d731db31df31e332af33493523352535d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7189 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 5 4 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_4_9_5s r h7)
    (cut1_6_9_us r 4 h11)
    (cut1_9_z_6s r 9 h14)
    (cut5_1_z_9s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_6_z_us r 1 4 h16)
    (cut5_9_z_6s r 1 h8)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_9_5_6s r h5)
    (cut6_1_z_9s r 4 h10)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_9_z_us r 4 6 h15)
    (cut9_1_z_up r 6 9 h21)
    (cut9_5_z_up r 6 1 h23)
    (cut9_4_z_up r 6 5 h22)
    (cut9_6_z_up r 6 4 h24)

theorem seed25828 (r : Model) : Yes (asgn r) (seeds 25828) :=
  moveClause r 25828 (sparseMask 0x1fd0509059905b10685069b076f097509c70a1d0b59314b320b320f3213321732af334d3537353935d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTest r.q 1 5 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_4_10_5s r h7)
    (cut1_6_10_us r 4 h11)
    (cut1_10_z_6s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_6_z_us r 1 4 h16)
    (cut5_10_z_6s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_10_5_6s r h5)
    (cut6_1_z_10s r 4 h10)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_10_z_us r 4 6 h15)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed25829 (r : Model) : Yes (asgn r) (seeds 25829) :=
  moveClause r 25829 (sparseMask 0x5f00ff059905b10685069b076f097509c70a1d0b59314b320b320f3213321732af334d3537353935d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 1 5 4 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_4_10_5s r h7)
    (cut1_6_10_us r 4 h11)
    (cut1_10_z_6s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_6_z_us r 1 4 h16)
    (cut5_10_z_6s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_10_5_6s r h5)
    (cut6_1_z_10s r 4 h10)
    (cut6_5_z_us r 4 1 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_10_z_us r 4 6 h15)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed25830 (r : Model) : Yes (asgn r) (seeds 25830) :=
  moveClause r 25830 (sparseMask 0x4b00ff02c3059905c705db068506af06c1082d084b086d08ef0a1d0b633175319f31a331af31b332b13357350f351135d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 5 4 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_4_8_5s r h7)
    (cut1_7_8_us r 4 h11)
    (cut1_8_z_7s r 8 h14)
    (cut5_1_z_8s r 1 h12)
    (cut5_4_z_us r 1 5 h23)
    (cut5_7_z_us r 1 4 h17)
    (cut5_8_z_7s r 1 h8)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h20)
    (cut4_7_5_us r 4 h9)
    (cut4_8_5_7s r h5)
    (cut7_1_z_8s r 4 h10)
    (cut7_5_z_us r 4 1 h19)
    (cut7_4_z_us r 4 5 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_5_z_us r 7 1 h18)
    (cut8_4_z_us r 7 5 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed25831 (r : Model) : Yes (asgn r) (seeds 25831) :=
  moveClause r 25831 (sparseMask 0x5500ff02d4059905c705ec068506af06d0082d0856090509690a1d0b63317f31d731db31e731eb32b1335b3523352535db) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7193 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 5 4 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_4_9_5s r h7)
    (cut1_7_9_us r 4 h11)
    (cut1_9_z_7s r 9 h14)
    (cut5_1_z_9s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_7_z_us r 1 4 h16)
    (cut5_9_z_7s r 1 h8)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_7_5_us r 4 h9)
    (cut4_9_5_7s r h5)
    (cut7_1_z_9s r 4 h10)
    (cut7_5_z_us r 4 1 h17)
    (cut7_4_z_us r 4 5 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_1_z_up r 7 9 h21)
    (cut9_5_z_up r 7 1 h23)
    (cut9_4_z_up r 7 5 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed25832 (r : Model) : Yes (asgn r) (seeds 25832) :=
  moveClause r 25832 (sparseMask 0x1fd0509059905c7068506af082d097909cd0a1d0b633189320b320f321b321f32b1335f3537353935dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7194 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTest r.q 1 5 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_4_10_5s r h7)
    (cut1_7_10_us r 4 h11)
    (cut1_10_z_7s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_7_z_us r 1 4 h16)
    (cut5_10_z_7s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_7_5_us r 4 h9)
    (cut4_10_5_7s r h5)
    (cut7_1_z_10s r 4 h10)
    (cut7_5_z_us r 4 1 h17)
    (cut7_4_z_us r 4 5 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)

theorem seed25833 (r : Model) : Yes (asgn r) (seeds 25833) :=
  moveClause r 25833 (sparseMask 0x5f00ff059905c7068506af082d097909cd0a1d0b633189320b320f321b321f32b1335f3537353935dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7194 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 1 5 4 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_4_10_5s r h7)
    (cut1_7_10_us r 4 h11)
    (cut1_10_z_7s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_4_z_us r 1 5 h20)
    (cut5_7_z_us r 1 4 h16)
    (cut5_10_z_7s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h18)
    (cut4_7_5_us r 4 h9)
    (cut4_10_5_7s r h5)
    (cut7_1_z_10s r 4 h10)
    (cut7_5_z_us r 4 1 h17)
    (cut7_4_z_us r 4 5 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)

theorem seed25834 (r : Model) : Yes (asgn r) (seeds 25834) :=
  moveClause r 25834 (sparseMask 0x5500ff02c202d4059905db05ec068506c106d008d508f60909096e0a1d0b6b31bb31d731db31ef32b3336f3523352535e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7197 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 5 4 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h12)
    (cut1_4_9_5s r h7)
    (cut1_8_9_us r 4 h10)
    (cut1_9_z_8s r 9 h13)
    (cut5_1_z_9s r 1 h11)
    (cut5_4_z_us r 1 5 h18)
    (cut5_8_z_us r 1 4 h14)
    (cut5_9_z_8s r 1 h8)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h16)
    (cut4_8_5_us r 4 h9)
    (cut4_9_5_8s r h5)
    (cut8_1_z_9p r 4 h19)
    (cut8_5_z_us r 4 1 h15)
    (cut8_4_z_us r 4 5 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_5_z_up r 8 1 h22)
    (cut9_4_z_up r 8 5 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed25835 (r : Model) : Yes (asgn r) (seeds 25835) :=
  moveClause r 25835 (sparseMask 0x5f00ff02c0059905db068506c108d5097d09d00a1d0b6b31c3320b320f322332b333733537353935e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7198 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 5 4 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_4_10_5s r h7)
    (cut1_8_10_us r 4 h10)
    (cut1_10_z_8s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_4_z_us r 1 5 h18)
    (cut5_8_z_us r 1 4 h14)
    (cut5_10_z_8s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h16)
    (cut4_8_5_us r 4 h9)
    (cut4_10_5_8s r h5)
    (cut8_1_z_10p r 4 h19)
    (cut8_5_z_us r 4 1 h15)
    (cut8_4_z_us r 4 5 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)

theorem seed25836 (r : Model) : Yes (asgn r) (seeds 25836) :=
  moveClause r 25836 (sparseMask 0x28102d4030b03e20509059905ec063d068506d00921092f09570a1d0a5f0b7130d730db31d931dd327f328132b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h18)
    (cut1_4_z_5s r 2 h13)
    (cut1_9_z_us r 2 4 h16)
    (cut1_2_z_9s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_4_z_us r 1 5 h19)
    (cut5_9_z_us r 1 4 h14)
    (cut5_2_z_9s r 1 h10)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut4_9_5_us r 4 h7)
    (cut4_2_5_9s r h5)
    (cut9_1_z_up r 4 2 h21)
    (cut9_5_z_up r 4 1 h24)
    (cut9_4_z_up r 4 5 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut2_1_9_us r 2 h8)
    (cut2_5_9_us r 1 h11)
    (cut2_4_9_5s r h6)
    (cut2_9_z_us r 9 4 h15)

theorem seed25837 (r : Model) : Yes (asgn r) (seeds 25837) :=
  moveClause r 25837 (sparseMask 0x28102d4041904ea0509059905ec063d068506d00921093d09570a1d0ac30b7130d730db31c731cb3287328932b535b735b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7176 r) rfl
  let h6 := neg h (eq7175 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h18)
    (cut1_4_z_5s r 3 h13)
    (cut1_9_z_us r 3 4 h16)
    (cut1_3_z_9s r 3 h11)
    (cut5_1_z_us r 1 3 h20)
    (cut5_4_z_us r 1 5 h19)
    (cut5_9_z_us r 1 4 h14)
    (cut5_3_z_9s r 1 h8)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut4_9_5_us r 4 h7)
    (cut4_3_5_9s r h5)
    (cut9_1_z_up r 4 3 h21)
    (cut9_5_z_up r 4 1 h24)
    (cut9_4_z_up r 4 5 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut3_1_9_us r 3 h10)
    (cut3_5_9_us r 1 h9)
    (cut3_4_9_5s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed25838 (r : Model) : Yes (asgn r) (seeds 25838) :=
  moveClause r 25838 (sparseMask 0x1e502d40509059905ec068506d006f9079e095709610a1d0b7131213125314131df31e332b532e93377337934e734e935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq7072 r) rfl
  let h7 := neg h (eq7071 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h16)
    (cut1_4_6_5s r h7)
    (cut1_9_6_us r 4 h14)
    (cut1_6_z_9s r 6 h13)
    (cut5_1_z_6s r 1 h15)
    (cut5_4_z_us r 1 5 h20)
    (cut5_9_z_us r 1 4 h18)
    (cut5_6_z_9s r 1 h9)
    (cut4_1_5_6s r h6)
    (cut4_5_z_us r 5 1 h19)
    (cut4_9_5_us r 4 h11)
    (cut4_6_5_9s r h5)
    (cut9_1_z_up r 4 6 h21)
    (cut9_5_z_up r 4 1 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_6_z_up r 4 9 h24)
    (cut6_1_9_us r 6 h12)
    (cut6_5_9_us r 1 h8)
    (cut6_4_9_us r 5 h10)
    (cut6_9_z_us r 9 4 h17)

theorem seed25839 (r : Model) : Yes (asgn r) (seeds 25839) :=
  moveClause r 25839 (sparseMask 0x4b00ff02c202d4059905da05ec068506c006d0087308f60957096e0a1d0b71319f31a331bb31ef32b53383350f351135eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 5 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_4_8_5s r h7)
    (cut1_9_8_us r 4 h11)
    (cut1_8_z_9s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_4_z_us r 1 5 h16)
    (cut5_9_z_us r 1 4 h14)
    (cut5_8_z_9s r 1 h8)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut9_1_z_up r 4 8 h18)
    (cut9_5_z_up r 4 1 h22)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_5_9_up r 1 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed25840 (r : Model) : Yes (asgn r) (seeds 25840) :=
  moveClause r 25840 (sparseMask 0x5f00ff059905ec068506d0095709810a1d0b7131f7320b320f322732b533873537353935ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq7112 r) rfl
  let h7 := neg h (eq7111 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 5 4 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_4_10_5s r h7)
    (cut1_9_10_us r 4 h10)
    (cut1_10_z_9s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_4_z_us r 1 5 h16)
    (cut5_9_z_us r 1 4 h14)
    (cut5_10_z_9s r 1 h8)
    (cut4_1_5_10s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_10_5_9s r h5)
    (cut9_1_z_10p r 4)
    (cut9_5_z_up r 4 1 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_5_z_up r 9 1)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed25841 (r : Model) : Yes (asgn r) (seeds 25841) :=
  moveClause r 25841 (sparseMask 0x281031105090599063d06850991099d09bf0a1d0a5f0b7530d730db320d32113297329932b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h18)
    (cut1_4_z_5s r 2 h13)
    (cut1_10_z_us r 2 4 h16)
    (cut1_2_z_10s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_4_z_us r 1 5 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut5_2_z_10s r 1 h10)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut4_10_5_us r 4 h7)
    (cut4_2_5_10s r h5)
    (cut10_1_z_up r 4 2)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut2_1_10_us r 2 h8)
    (cut2_5_10_us r 1 h11)
    (cut2_4_10_5s r h6)
    (cut2_10_z_us r 10 4 h15)

theorem seed25842 (r : Model) : Yes (asgn r) (seeds 25842) :=
  moveClause r 25842 (sparseMask 0x281041f05090599063d0685099109a909bf0a1d0ac30b7530d730db31fb31ff329f32a132b735c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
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
  fiveTest r.q 1 5 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h18)
    (cut1_4_z_5s r 3 h13)
    (cut1_10_z_us r 3 4 h16)
    (cut1_3_z_10s r 3 h11)
    (cut5_1_z_us r 1 3 h20)
    (cut5_4_z_us r 1 5 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut5_3_z_10s r 1 h8)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut4_10_5_us r 4 h7)
    (cut4_3_5_10s r h5)
    (cut10_1_z_up r 4 3)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h10)
    (cut3_5_10_us r 1 h9)
    (cut3_4_10_5s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed25843 (r : Model) : Yes (asgn r) (seeds 25843) :=
  moveClause r 25843 (sparseMask 0x1e505090599068506ff09bf09c70a1d0b7531213125314b3213321732b732f9338b338d34e734e935ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq7072 r) rfl
  let h7 := neg h (eq7071 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTest r.q 1 5 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h16)
    (cut1_4_6_5s r h7)
    (cut1_10_6_us r 4 h14)
    (cut1_6_z_10s r 6 h13)
    (cut5_1_z_6s r 1 h15)
    (cut5_4_z_us r 1 5 h20)
    (cut5_10_z_us r 1 4 h18)
    (cut5_6_z_10s r 1 h9)
    (cut4_1_5_6s r h6)
    (cut4_5_z_us r 5 1 h19)
    (cut4_10_5_us r 4 h11)
    (cut4_6_5_10s r h5)
    (cut10_1_z_up r 4 6)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut6_1_10_us r 6 h12)
    (cut6_5_10_us r 1 h8)
    (cut6_4_10_us r 5 h10)
    (cut6_10_z_us r 10 4 h17)

theorem seed25844 (r : Model) : Yes (asgn r) (seeds 25844) :=
  moveClause r 25844 (sparseMask 0x4b00ff02c0059905d8068506be087909bf09d00a1d0b75319f31a331c3322332b73397350f351135f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 5 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_4_8_5s r h7)
    (cut1_10_8_us r 4 h11)
    (cut1_8_z_10s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_4_z_us r 1 5 h16)
    (cut5_10_z_us r 1 4 h14)
    (cut5_8_z_10s r 1 h8)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut10_1_z_up r 4 8)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed25845 (r : Model) : Yes (asgn r) (seeds 25845) :=
  moveClause r 25845 (sparseMask 0x5500ff05990685090f09bf0a1d0b7531d731db31f7322732b7339b3523352535f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAlt r.q 1 5 4 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_4_9_5s r h7)
    (cut1_10_9_us r 4 h11)
    (cut1_9_z_10s r 9 h10)
    (cut5_1_z_9s r 1 h12)
    (cut5_4_z_us r 1 5 h16)
    (cut5_10_z_us r 1 4 h14)
    (cut5_9_z_10s r 1 h8)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut10_1_z_up r 4 9)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)

theorem seed25846 (r : Model) : Yes (asgn r) (seeds 25846) :=
  moveClause r 25846 (sparseMask 0x2670281029902f903a70547059905b1063d0685069b06e7076f0a1d0a7d0b2530e330e5311b311f31233127323d323f32af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6731 r) rfl
  let h7 := neg h (eq6730 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 5 6 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 4 1 h17)
    (cut1_6_z_5s r 4 h13)
    (cut1_2_z_6s r 4 h7)
    (cut1_4_z_us r 4 2 h20)
    (cut5_1_z_us r 1 4 h23)
    (cut5_6_z_us r 1 5 h14)
    (cut5_2_z_6s r 1 h8)
    (cut5_4_z_us r 1 2 h19)
    (cut6_1_z_us r 5 4 h22)
    (cut6_5_z_us r 5 1 h15)
    (cut6_2_z_us r 5 6 h21)
    (cut6_4_z_us r 5 2 h18)
    (cut2_1_6_us r 4 h6)
    (cut2_5_6_us r 1 h9)
    (cut2_6_z_5s r 6 h12)
    (cut2_4_6_us r 2 h11)
    (cut4_1_z_us r 2 4 h24)
    (cut4_5_z_us r 2 1 h16)
    (cut4_6_z_5s r 2 h5)
    (cut4_2_z_6s r 2 h10)

theorem seed25847 (r : Model) : Yes (asgn r) (seeds 25847) :=
  moveClause r 25847 (sparseMask 0x281029902af040d04c5063d069b06af06e7076f078107b5083d0a1d0ac330e3312d3151315532493259325b325f334135a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq800 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h20)
    (cut1_6_z_5s r 3 h14)
    (cut1_7_z_6s r 3 h13)
    (cut1_3_z_7s r 3 h12)
    (cut5_1_z_us r 1 3 h24)
    (cut5_6_z_us r 1 5 h17)
    (cut5_7_z_6s r 1 h6)
    (cut5_3_z_7s r 1 h8)
    (cut6_1_z_us r 5 3 h23)
    (cut6_5_z_us r 5 1 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut6_3_z_7s r 5 h7)
    (cut7_1_z_us r 6 3 h22)
    (cut7_5_z_us r 6 1 h18)
    (cut7_6_z_us r 6 5 h16)
    (cut7_3_z_us r 6 7 h21)
    (cut3_1_7_us r 3 h11)
    (cut3_5_7_us r 1 h9)
    (cut3_6_7_5s r h5)
    (cut3_7_z_6s r 7 h10)

theorem seed25848 (r : Model) : Yes (asgn r) (seeds 25848) :=
  moveClause r 25848 (sparseMask 0x1fd069b06af06e7076f078107b5083d097909cd0a1d3189320b320f3217321f3341335f33e7353b3649) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 1 5 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_6_10_5s r h6)
    (cut1_7_10_6s r h5)
    (cut1_10_z_7s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_6_z_us r 1 5 h18)
    (cut5_7_z_6s r 1 h9)
    (cut5_10_z_7s r 1 h8)
    (cut6_1_z_10s r 5 h11)
    (cut6_5_z_us r 5 1 h20)
    (cut6_7_z_us r 5 6 h16)
    (cut6_10_z_7s r 5 h7)
    (cut7_1_z_10s r 6 h10)
    (cut7_5_z_us r 6 1 h19)
    (cut7_6_z_us r 6 5 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_6_z_up r 7 5)
    (cut10_7_z_up r 7 6)

theorem seed25849 (r : Model) : Yes (asgn r) (seeds 25849) :=
  moveClause r 25849 (sparseMask 0x1fd02c0069b06c106e7076f0791086908e3097d09d00a1d31c3320b320f32173345337333f5353b364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_6_10_5s r h6)
    (cut1_8_10_6s r h5)
    (cut1_10_z_8s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_6_z_us r 1 5 h16)
    (cut5_8_z_6s r 1 h9)
    (cut5_10_z_8s r 1 h8)
    (cut6_1_z_10s r 5 h10)
    (cut6_5_z_us r 5 1 h18)
    (cut6_8_z_us r 5 6 h14)
    (cut6_10_z_8s r 5 h7)
    (cut8_1_z_10p r 6 h19)
    (cut8_5_z_us r 6 1 h17)
    (cut8_6_z_us r 6 5 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)

theorem seed25850 (r : Model) : Yes (asgn r) (seeds 25850) :=
  moveClause r 25850 (sparseMask 0x1f102c202d4069b06c006d006e7076f0790079e087308f609010961096e0a1d319f31a331ab31ef3349338333ff3513361f) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7227 r) rfl
  let h6 := neg h (eq7093 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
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
  fiveTest r.q 1 5 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_6_8_5s r h6)
    (cut1_9_8_6s r h5)
    (cut1_8_z_9s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_6_z_us r 1 5 h15)
    (cut5_9_z_6s r 1 h9)
    (cut5_8_z_9s r 1 h8)
    (cut6_1_z_8s r 5 h11)
    (cut6_5_z_us r 5 1 h16)
    (cut6_9_z_us r 5 6 h14)
    (cut6_8_z_9s r 5 h7)
    (cut9_1_z_up r 6 8 h18)
    (cut9_5_z_up r 6 1 h20)
    (cut9_6_z_up r 6 5 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_5_9_up r 1 h19)
    (cut8_6_9_up r 5 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed25851 (r : Model) : Yes (asgn r) (seeds 25851) :=
  moveClause r 25851 (sparseMask 0x1fd069b06d006e7076f079e0901096109810a1d31f7320b320f3217334933873403353b364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h12)
    (cut1_6_10_5s r h6)
    (cut1_9_10_6s r h5)
    (cut1_10_z_9s r 10 h13)
    (cut5_1_z_10s r 1 h11)
    (cut5_6_z_us r 1 5 h15)
    (cut5_9_z_6s r 1 h9)
    (cut5_10_z_9s r 1 h8)
    (cut6_1_z_10s r 5 h10)
    (cut6_5_z_us r 5 1 h16)
    (cut6_9_z_us r 5 6 h14)
    (cut6_10_z_9s r 5 h7)
    (cut9_1_z_10p r 6)
    (cut9_5_z_up r 6 1 h17)
    (cut9_6_z_up r 6 5 h18)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_5_z_up r 9 1)
    (cut10_6_z_up r 9 5)
    (cut10_9_z_up r 9 6)

theorem seed25852 (r : Model) : Yes (asgn r) (seeds 25852) :=
  moveClause r 25852 (sparseMask 0x28102990311063d069b06e7076f097509c70a1d0a5f30e3314b314d320d3211321932973299334d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h18)
    (cut1_6_z_5s r 2 h14)
    (cut1_10_z_6s r 2 h13)
    (cut1_2_z_10s r 2 h8)
    (cut5_1_z_us r 1 2 h20)
    (cut5_6_z_us r 1 5 h16)
    (cut5_10_z_6s r 1 h6)
    (cut5_2_z_10s r 1 h10)
    (cut6_1_z_us r 5 2 h19)
    (cut6_5_z_us r 5 1 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_2_z_10s r 5 h9)
    (cut10_1_z_up r 6 2)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)
    (cut10_2_z_up r 6 10)
    (cut2_1_10_us r 2 h7)
    (cut2_5_10_us r 1 h11)
    (cut2_6_10_5s r h5)
    (cut2_10_z_6s r 10 h12)

theorem seed25853 (r : Model) : Yes (asgn r) (seeds 25853) :=
  moveClause r 25853 (sparseMask 0x2810299041f063d069b06e7076f097509c70a1d0ac330e3314b31fb31ff324f329f32a132a5334d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h18)
    (cut1_6_z_5s r 3 h14)
    (cut1_10_z_6s r 3 h13)
    (cut1_3_z_10s r 3 h12)
    (cut5_1_z_us r 1 3 h20)
    (cut5_6_z_us r 1 5 h16)
    (cut5_10_z_6s r 1 h6)
    (cut5_3_z_10s r 1 h8)
    (cut6_1_z_us r 5 3 h19)
    (cut6_5_z_us r 5 1 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_3_z_10s r 5 h7)
    (cut10_1_z_up r 6 3)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)
    (cut10_3_z_up r 6 10)
    (cut3_1_10_us r 3 h11)
    (cut3_5_10_us r 1 h9)
    (cut3_6_10_5s r h5)
    (cut3_10_z_6s r 10 h10)

theorem seed25854 (r : Model) : Yes (asgn r) (seeds 25854) :=
  moveClause r 25854 (sparseMask 0x28102990527063d069b06e7076f097509c70a1d0b2530e3314b3203320732c332f332f532f9334d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h18)
    (cut1_6_z_5s r 4 h14)
    (cut1_10_z_6s r 4 h13)
    (cut1_4_z_10s r 4 h12)
    (cut5_1_z_us r 1 4 h20)
    (cut5_6_z_us r 1 5 h16)
    (cut5_10_z_6s r 1 h6)
    (cut5_4_z_10s r 1 h8)
    (cut6_1_z_us r 5 4 h19)
    (cut6_5_z_us r 5 1 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_4_z_10s r 5 h7)
    (cut10_1_z_up r 6 4)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)
    (cut10_4_z_up r 6 10)
    (cut4_1_10_us r 4 h11)
    (cut4_5_10_us r 1 h9)
    (cut4_6_10_5s r h5)
    (cut4_10_z_6s r 10 h10)

theorem seed25855 (r : Model) : Yes (asgn r) (seeds 25855) :=
  moveClause r 25855 (sparseMask 0x1eb069b06e7076f07c7097509c709cd0a1d31613165316d321b321f334d339133933407340934ff360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq7083 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 1 5 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_7_us r 1 h16)
    (cut1_6_7_5s r h6)
    (cut1_10_7_6s r h5)
    (cut1_7_z_10s r 7 h13)
    (cut5_1_z_7s r 1 h15)
    (cut5_6_z_us r 1 5 h19)
    (cut5_10_z_6s r 1 h11)
    (cut5_7_z_10s r 1 h10)
    (cut6_1_z_7s r 5 h14)
    (cut6_5_z_us r 5 1 h20)
    (cut6_10_z_us r 5 6 h18)
    (cut6_7_z_10s r 5 h8)
    (cut10_1_z_up r 6 7)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h12)
    (cut7_5_10_us r 1 h9)
    (cut7_6_10_us r 5 h7)
    (cut7_10_z_us r 10 6 h17)

theorem seed25856 (r : Model) : Yes (asgn r) (seeds 25856) :=
  moveClause r 25856 (sparseMask 0x1f102c0069b06be06e7076f078e0879097509c709d00a1d319f31a331ab3223334d3397340d35133621) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq7093 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_6_8_5s r h6)
    (cut1_10_8_6s r h5)
    (cut1_8_z_10s r 8 h10)
    (cut5_1_z_8s r 1 h12)
    (cut5_6_z_us r 1 5 h15)
    (cut5_10_z_6s r 1 h9)
    (cut5_8_z_10s r 1 h8)
    (cut6_1_z_8s r 5 h11)
    (cut6_5_z_us r 5 1 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut6_8_z_10s r 5 h7)
    (cut10_1_z_up r 6 8)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)
    (cut10_8_z_up r 6 10)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h18)
    (cut8_6_10_up r 5 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed25857 (r : Model) : Yes (asgn r) (seeds 25857) :=
  moveClause r 25857 (sparseMask 0x267028102af02ff03bd0547059905c7063d068506af07b1082d0a1d0a7d0b2530ed30ef315b315f316331673251325332b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq677 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 5 7 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 4 1 h17)
    (cut1_7_z_5s r 4 h13)
    (cut1_2_z_7s r 4 h7)
    (cut1_4_z_us r 4 2 h20)
    (cut5_1_z_us r 1 4 h23)
    (cut5_7_z_us r 1 5 h14)
    (cut5_2_z_7s r 1 h8)
    (cut5_4_z_us r 1 2 h19)
    (cut7_1_z_us r 5 4 h22)
    (cut7_5_z_us r 5 1 h15)
    (cut7_2_z_us r 5 7 h21)
    (cut7_4_z_us r 5 2 h18)
    (cut2_1_7_us r 4 h6)
    (cut2_5_7_us r 1 h9)
    (cut2_7_z_5s r 7 h12)
    (cut2_4_7_us r 2 h11)
    (cut4_1_z_us r 2 4 h24)
    (cut4_5_z_us r 2 1 h16)
    (cut4_7_z_5s r 2 h5)
    (cut4_2_z_7s r 2 h10)

theorem seed25858 (r : Model) : Yes (asgn r) (seeds 25858) :=
  moveClause r 25858 (sparseMask 0x1e5029902af040d04c5069b06af0719076f078107b1082d083d0a1d0af93121312532353259325b325d325f34eb35fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq7073 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 5 7 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h14)
    (cut1_7_6_5s r h7)
    (cut1_3_6_7s r h6)
    (cut1_6_z_us r 6 3 h19)
    (cut5_1_z_6s r 1 h13)
    (cut5_7_z_us r 1 5 h16)
    (cut5_3_z_7s r 1 h10)
    (cut5_6_z_us r 1 3 h18)
    (cut7_1_z_us r 5 6 h23)
    (cut7_5_z_us r 5 1 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut7_6_z_us r 5 3 h17)
    (cut3_1_7_6s r h5)
    (cut3_5_7_us r 1 h11)
    (cut3_7_z_5s r 7 h12)
    (cut3_6_7_us r 3 h9)
    (cut6_1_z_us r 3 6 h24)
    (cut6_5_z_us r 3 1 h21)
    (cut6_7_z_us r 3 5 h15)
    (cut6_3_z_7s r 3 h8)

theorem seed25859 (r : Model) : Yes (asgn r) (seeds 25859) :=
  moveClause r 25859 (sparseMask 0x28102af02f903bd063d06af06ed078107b1082d083d0a1d0a5f30ed312331273169316b316d316f323d323f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h21)
    (cut1_7_z_5s r 2 h16)
    (cut1_6_z_7s r 2 h13)
    (cut1_2_z_6s r 2 h9)
    (cut5_1_z_us r 1 2 h24)
    (cut5_7_z_us r 1 5 h18)
    (cut5_6_z_7s r 1 h7)
    (cut5_2_z_6s r 1 h14)
    (cut7_1_z_us r 5 2 h23)
    (cut7_5_z_us r 5 1 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_2_z_us r 5 6 h22)
    (cut6_1_7_us r 2 h11)
    (cut6_5_7_us r 1 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_2_7_us r 6 h10)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h15)
    (cut2_7_6_5s r h5)
    (cut2_6_z_7s r 6 h12)

theorem seed25860 (r : Model) : Yes (asgn r) (seeds 25860) :=
  moveClause r 25860 (sparseMask 0x28102af040704c5063d06af06ed078107b1082d083d0a1d0ac330ed311131153169316d32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 7 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h21)
    (cut1_7_z_5s r 3 h16)
    (cut1_6_z_7s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut5_1_z_us r 1 3 h24)
    (cut5_7_z_us r 1 5 h18)
    (cut5_6_z_7s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut7_1_z_us r 5 3 h23)
    (cut7_5_z_us r 5 1 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_3_z_us r 5 6 h22)
    (cut6_1_7_us r 3 h12)
    (cut6_5_7_us r 1 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_3_7_us r 6 h8)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_7_6_5s r h5)
    (cut3_6_z_7s r 6 h9)

theorem seed25861 (r : Model) : Yes (asgn r) (seeds 25861) :=
  moveClause r 25861 (sparseMask 0x1f102c306af06c106ed0781079107b1082d083d084b086908ef0a1d3137319f31a331b333453351335333df3515371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7094 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 5 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h14)
    (cut1_7_8_5s r h7)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut5_1_z_8s r 1 h13)
    (cut5_7_z_us r 1 5 h19)
    (cut5_6_z_7s r 1 h10)
    (cut5_8_z_6s r 1 h11)
    (cut7_1_z_8s r 5 h12)
    (cut7_5_z_us r 5 1 h23)
    (cut7_6_z_us r 5 7 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut6_1_7_8s r h5)
    (cut6_5_7_us r 1 h9)
    (cut6_7_z_us r 7 5 h18)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h24)
    (cut8_5_z_us r 6 1 h22)
    (cut8_7_z_us r 6 5 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed25862 (r : Model) : Yes (asgn r) (seeds 25862) :=
  moveClause r 25862 (sparseMask 0x1fd06af06ed078107b1082d083d097509cd0a1d314b320b320f321f334d3351335333e7353d374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7114 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6707 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 1 5 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h14)
    (cut1_7_10_5s r h7)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h15)
    (cut5_1_z_10s r 1 h13)
    (cut5_7_z_us r 1 5 h18)
    (cut5_6_z_7s r 1 h10)
    (cut5_10_z_6s r 1 h11)
    (cut7_1_z_10s r 5 h12)
    (cut7_5_z_us r 5 1 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_10_z_us r 5 6 h16)
    (cut6_1_7_10s r h5)
    (cut6_5_7_us r 1 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut6_10_7_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_7_z_up r 6 5)
    (cut10_6_z_up r 6 7)

theorem seed25863 (r : Model) : Yes (asgn r) (seeds 25863) :=
  moveClause r 25863 (sparseMask 0x1fd02c006af06c107b1082d084b086d08ef097d09cc09d00a1d31c3320b320f321f33573373353d3753) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_7_10_5s r h6)
    (cut1_8_10_7s r h5)
    (cut1_10_z_8s r 10 h12)
    (cut5_1_z_10s r 1 h10)
    (cut5_7_z_us r 1 5 h15)
    (cut5_8_z_7s r 1 h8)
    (cut5_10_z_8s r 1 h7)
    (cut7_1_z_10s r 5 h9)
    (cut7_5_z_us r 5 1 h17)
    (cut7_8_z_us r 5 7 h13)
    (cut7_10_z_8p r 5 h19)
    (cut8_1_z_10p r 7 h18)
    (cut8_5_z_us r 7 1 h16)
    (cut8_7_z_us r 7 5 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)

theorem seed25864 (r : Model) : Yes (asgn r) (seeds 25864) :=
  moveClause r 25864 (sparseMask 0x1fd06af06d007b1082d085609050969098109ca0a1d31f7320b320f321f335b3387353d3755) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 5 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h11)
    (cut1_7_10_5s r h6)
    (cut1_9_10_7s r h5)
    (cut1_10_z_9s r 10 h12)
    (cut5_1_z_10s r 1 h10)
    (cut5_7_z_us r 1 5 h14)
    (cut5_9_z_7s r 1 h8)
    (cut5_10_z_9s r 1 h7)
    (cut7_1_z_10s r 5 h9)
    (cut7_5_z_us r 5 1 h15)
    (cut7_9_z_us r 5 7 h13)
    (cut7_10_z_9p r 5 h18)
    (cut9_1_z_10p r 7)
    (cut9_5_z_up r 7 1 h16)
    (cut9_7_z_up r 7 5 h17)
    (cut9_10_z_up r 7 9)
    (cut10_1_z_up r 9 10)
    (cut10_5_z_up r 9 1)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)

theorem seed25865 (r : Model) : Yes (asgn r) (seeds 25865) :=
  moveClause r 25865 (sparseMask 0x28102af041f063d06af07b1082d097909cd0a1d0ac330ed318931fb31ff3265329f32a132a9335f35c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h18)
    (cut1_7_z_5s r 3 h14)
    (cut1_10_z_7s r 3 h13)
    (cut1_3_z_10s r 3 h12)
    (cut5_1_z_us r 1 3 h20)
    (cut5_7_z_us r 1 5 h16)
    (cut5_10_z_7s r 1 h6)
    (cut5_3_z_10s r 1 h8)
    (cut7_1_z_us r 5 3 h19)
    (cut7_5_z_us r 5 1 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut7_3_z_10s r 5 h7)
    (cut10_1_z_up r 7 3)
    (cut10_5_z_up r 7 1)
    (cut10_7_z_up r 7 5)
    (cut10_3_z_up r 7 10)
    (cut3_1_10_us r 3 h11)
    (cut3_5_10_us r 1 h9)
    (cut3_7_10_5s r h5)
    (cut3_10_z_7s r 10 h10)

theorem seed25866 (r : Model) : Yes (asgn r) (seeds 25866) :=
  moveClause r 25866 (sparseMask 0x1e502af06af06ff07b1082d097909cd0a1d3121312532133217335f338b338d33e73407340934eb360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq7073 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h16)
    (cut1_7_6_5s r h6)
    (cut1_10_6_7s r h5)
    (cut1_6_z_10s r 6 h14)
    (cut5_1_z_6s r 1 h15)
    (cut5_7_z_us r 1 5 h18)
    (cut5_10_z_7s r 1 h12)
    (cut5_6_z_10s r 1 h11)
    (cut7_1_z_us r 5 6 h20)
    (cut7_5_z_us r 5 1 h19)
    (cut7_10_z_us r 5 7 h17)
    (cut7_6_z_10s r 5 h7)
    (cut10_1_z_up r 7 6)
    (cut10_5_z_up r 7 1)
    (cut10_7_z_up r 7 5)
    (cut10_6_z_up r 7 10)
    (cut6_1_10_us r 6 h13)
    (cut6_5_10_us r 1 h10)
    (cut6_7_10_us r 5 h8)
    (cut6_10_z_7s r 10 h9)

theorem seed25867 (r : Model) : Yes (asgn r) (seeds 25867) :=
  moveClause r 25867 (sparseMask 0x1f102c006af06be07b1082d0848087908ec097909cd09d00a1d319f31a331b33223335f339735153725) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7094 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_8_us r 1 h12)
    (cut1_7_8_5s r h6)
    (cut1_10_8_7s r h5)
    (cut1_8_z_10s r 8 h9)
    (cut5_1_z_8s r 1 h11)
    (cut5_7_z_us r 1 5 h14)
    (cut5_10_z_7s r 1 h8)
    (cut5_8_z_10s r 1 h7)
    (cut7_1_z_8s r 5 h10)
    (cut7_5_z_us r 5 1 h15)
    (cut7_10_z_us r 5 7 h13)
    (cut7_8_z_10p r 5 h19)
    (cut10_1_z_up r 7 8)
    (cut10_5_z_up r 7 1)
    (cut10_7_z_up r 7 5)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h16)
    (cut8_5_10_up r 1 h17)
    (cut8_7_10_up r 5 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed25868 (r : Model) : Yes (asgn r) (seeds 25868) :=
  moveClause r 25868 (sparseMask 0x1eb02af02c3030503d106af06c107df082d084b086508d508ef0a1d0aa130f93161316531a131a531b131b53501370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq7084 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 8 2 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h13)
    (cut1_8_7_5s r h7)
    (cut1_2_7_8s r h6)
    (cut1_7_z_us r 7 2 h19)
    (cut5_1_z_7s r 1 h12)
    (cut5_8_z_us r 1 5 h16)
    (cut5_2_z_8s r 1 h10)
    (cut5_7_z_us r 1 2 h18)
    (cut8_1_z_us r 5 7 h23)
    (cut8_5_z_us r 5 1 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut8_7_z_us r 5 2 h17)
    (cut2_1_8_7s r h5)
    (cut2_5_8_us r 1 h11)
    (cut2_8_z_5s r 8 h14)
    (cut2_7_8_us r 2 h9)
    (cut7_1_z_us r 2 7 h24)
    (cut7_5_z_us r 2 1 h21)
    (cut7_8_z_us r 2 5 h15)
    (cut7_2_z_8s r 2 h8)

theorem seed25869 (r : Model) : Yes (asgn r) (seeds 25869) :=
  moveClause r 25869 (sparseMask 0x223028102c30331038f03d1041304d9063d065506c1086508d50a1d0a5f0ad130f730f9318f3191319331953237326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 5 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h17)
    (cut1_8_z_5s r 2 h13)
    (cut1_3_z_8s r 2 h11)
    (cut1_2_z_us r 2 3 h21)
    (cut5_1_z_us r 1 2 h23)
    (cut5_8_z_us r 1 5 h14)
    (cut5_3_z_8s r 1 h5)
    (cut5_2_z_us r 1 3 h20)
    (cut8_1_z_us r 5 2 h22)
    (cut8_5_z_us r 5 1 h15)
    (cut8_3_z_us r 5 8 h18)
    (cut8_2_z_us r 5 3 h19)
    (cut3_1_8_us r 2 h9)
    (cut3_5_8_us r 1 h6)
    (cut3_8_z_5s r 8 h7)
    (cut3_2_8_us r 3 h8)
    (cut2_1_z_us r 3 2 h24)
    (cut2_5_z_us r 3 1 h16)
    (cut2_8_z_5s r 3 h12)
    (cut2_3_z_8s r 3 h10)

theorem seed25870 (r : Model) : Yes (asgn r) (seeds 25870) :=
  moveClause r 25870 (sparseMask 0x1e5029902c3041304d9069b06c10719076f0791086508d508e30a1d0af9312131253237326f32713273327534ed36113613) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7221 r) rfl
  let h6 := neg h (eq7220 r) rfl
  let h7 := neg h (eq7074 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 5 8 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h14)
    (cut1_8_6_5s r h7)
    (cut1_3_6_8s r h6)
    (cut1_6_z_us r 6 3 h19)
    (cut5_1_z_6s r 1 h13)
    (cut5_8_z_us r 1 5 h16)
    (cut5_3_z_8s r 1 h10)
    (cut5_6_z_us r 1 3 h18)
    (cut8_1_z_us r 5 6 h23)
    (cut8_5_z_us r 5 1 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut8_6_z_us r 5 3 h17)
    (cut3_1_8_6s r h5)
    (cut3_5_8_us r 1 h11)
    (cut3_8_z_5s r 8 h12)
    (cut3_6_8_us r 3 h9)
    (cut6_1_z_us r 3 6 h24)
    (cut6_5_z_us r 3 1 h21)
    (cut6_8_z_us r 3 5 h15)
    (cut6_3_z_8s r 3 h8)

theorem seed25871 (r : Model) : Yes (asgn r) (seeds 25871) :=
  moveClause r 25871 (sparseMask 0x1e5029902c3051b05db069b06c10719076f0791086508d508e30a1d0b593121312532b332d332d532d732d934ed36153617) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7223 r) rfl
  let h6 := neg h (eq7222 r) rfl
  let h7 := neg h (eq7074 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 5 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h14)
    (cut1_8_6_5s r h7)
    (cut1_4_6_8s r h6)
    (cut1_6_z_us r 6 4 h19)
    (cut5_1_z_6s r 1 h13)
    (cut5_8_z_us r 1 5 h16)
    (cut5_4_z_8s r 1 h10)
    (cut5_6_z_us r 1 4 h18)
    (cut8_1_z_us r 5 6 h23)
    (cut8_5_z_us r 5 1 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut4_1_8_6s r h5)
    (cut4_5_8_us r 1 h11)
    (cut4_8_z_5s r 8 h12)
    (cut4_6_8_us r 4 h9)
    (cut6_1_z_us r 4 6 h24)
    (cut6_5_z_us r 4 1 h21)
    (cut6_8_z_us r 4 5 h15)
    (cut6_4_z_8s r 4 h8)

theorem seed25872 (r : Model) : Yes (asgn r) (seeds 25872) :=
  moveClause r 25872 (sparseMask 0x1eb02af02c306af06c106f3079107b5084b086508d508e308ef0a1d312d3161316533413363336533eb33ed3501371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7084 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h14)
    (cut1_8_7_5s r h7)
    (cut1_6_7_8s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut5_1_z_7s r 1 h13)
    (cut5_8_z_us r 1 5 h18)
    (cut5_6_z_8s r 1 h11)
    (cut5_7_z_6s r 1 h12)
    (cut8_1_z_us r 5 7 h23)
    (cut8_5_z_us r 5 1 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut8_7_z_us r 5 6 h19)
    (cut6_1_8_7s r h5)
    (cut6_5_8_us r 1 h10)
    (cut6_8_z_us r 8 5 h17)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h24)
    (cut7_5_z_us r 6 1 h22)
    (cut7_8_z_us r 6 5 h16)
    (cut7_6_z_8s r 6 h8)

theorem seed25873 (r : Model) : Yes (asgn r) (seeds 25873) :=
  moveClause r 25873 (sparseMask 0x1fd02c006c106f30791086508d508e3097509d00a1d314b320b320f334d3363336533f5353f38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7115 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_8_10_5s r h7)
    (cut1_6_10_8s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_8_z_us r 1 5 h16)
    (cut5_6_z_8s r 1 h10)
    (cut5_10_z_6s r 1 h11)
    (cut8_1_z_10p r 5 h19)
    (cut8_5_z_us r 5 1 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut6_1_8_10s r h5)
    (cut6_5_8_us r 1 h9)
    (cut6_8_z_us r 8 5 h15)
    (cut6_10_8_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_8_z_up r 6 5)
    (cut10_6_z_up r 6 8)

theorem seed25874 (r : Model) : Yes (asgn r) (seeds 25874) :=
  moveClause r 25874 (sparseMask 0x28102c3051505db063d06c107bb084b086508d508ef0a1d0b2530f73159315d31af31b332c532c732db32dd3369336b35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h21)
    (cut1_8_z_5s r 4 h16)
    (cut1_7_z_8s r 4 h13)
    (cut1_4_z_7s r 4 h15)
    (cut5_1_z_us r 1 4 h24)
    (cut5_8_z_us r 1 5 h18)
    (cut5_7_z_8s r 1 h7)
    (cut5_4_z_7s r 1 h10)
    (cut8_1_z_us r 5 4 h23)
    (cut8_5_z_us r 5 1 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut8_4_z_us r 5 7 h22)
    (cut7_1_8_us r 4 h12)
    (cut7_5_8_us r 1 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut7_4_8_us r 7 h8)
    (cut4_1_7_us r 4 h14)
    (cut4_5_7_us r 1 h11)
    (cut4_8_7_5s r h5)
    (cut4_7_z_8s r 7 h9)

theorem seed25875 (r : Model) : Yes (asgn r) (seeds 25875) :=
  moveClause r 25875 (sparseMask 0x28102c302d4030b03d003e2063d06c106d0086508d508f60909096e0a1d0a5f30f731bb31bd31d931dd327f3281336f357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq322 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 5 8 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h16)
    (cut1_8_z_5s r 2 h13)
    (cut1_9_z_8s r 2 h12)
    (cut1_2_z_9s r 2 h8)
    (cut5_1_z_us r 1 2 h18)
    (cut5_8_z_us r 1 5 h14)
    (cut5_9_z_8s r 1 h6)
    (cut5_2_z_9s r 1 h9)
    (cut8_1_z_us r 5 2 h17)
    (cut8_5_z_us r 5 1 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut8_2_z_9p r 5 h20)
    (cut9_1_z_up r 8 2 h19)
    (cut9_5_z_up r 8 1 h22)
    (cut9_8_z_up r 8 5 h23)
    (cut9_2_z_up r 8 9 h21)
    (cut2_1_9_us r 2 h7)
    (cut2_5_9_us r 1 h10)
    (cut2_8_9_5s r h5)
    (cut2_9_z_8s r 9 h11)

theorem seed25876 (r : Model) : Yes (asgn r) (seeds 25876) :=
  moveClause r 25876 (sparseMask 0x1fd02c006c106d0086508d508f60909096e09810a1d31f7320b320f336f3387353f382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7115 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 5 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h10)
    (cut1_8_10_5s r h6)
    (cut1_9_10_8s r h5)
    (cut1_10_z_9s r 10 h11)
    (cut5_1_z_10s r 1 h9)
    (cut5_8_z_us r 1 5 h12)
    (cut5_9_z_8s r 1 h8)
    (cut5_10_z_9s r 1 h7)
    (cut8_1_z_10p r 5 h14)
    (cut8_5_z_us r 5 1 h13)
    (cut8_9_z_up r 5 8 h17)
    (cut8_10_z_9p r 5)
    (cut9_1_z_10p r 8)
    (cut9_5_z_up r 8 1 h15)
    (cut9_8_z_up r 8 5 h16)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_5_z_up r 9 1)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)

theorem seed25877 (r : Model) : Yes (asgn r) (seeds 25877) :=
  moveClause r 25877 (sparseMask 0x28102c3031103ce063d06c1086508d5097d09d00a1d0a5f30f731c331c5320d3211329732993373358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq322 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h16)
    (cut1_8_z_5s r 2 h13)
    (cut1_10_z_8s r 2 h12)
    (cut1_2_z_10s r 2 h8)
    (cut5_1_z_us r 1 2 h18)
    (cut5_8_z_us r 1 5 h14)
    (cut5_10_z_8s r 1 h6)
    (cut5_2_z_10s r 1 h9)
    (cut8_1_z_us r 5 2 h17)
    (cut8_5_z_us r 5 1 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_2_z_10p r 5 h19)
    (cut10_1_z_up r 8 2)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)
    (cut10_2_z_up r 8 10)
    (cut2_1_10_us r 2 h7)
    (cut2_5_10_us r 1 h10)
    (cut2_8_10_5s r h5)
    (cut2_10_z_8s r 10 h11)

theorem seed25878 (r : Model) : Yes (asgn r) (seeds 25878) :=
  moveClause r 25878 (sparseMask 0x1e502c306c106ff078e086508d5097d09d00a1d31213125321332173373338b338d33f5340d34ed3621) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq7074 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h15)
    (cut1_8_6_5s r h6)
    (cut1_10_6_8s r h5)
    (cut1_6_z_10s r 6 h13)
    (cut5_1_z_6s r 1 h14)
    (cut5_8_z_us r 1 5 h16)
    (cut5_10_z_8s r 1 h11)
    (cut5_6_z_10s r 1 h10)
    (cut8_1_z_us r 5 6 h18)
    (cut8_5_z_us r 5 1 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut8_6_z_10p r 5 h19)
    (cut10_1_z_up r 8 6)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)
    (cut10_6_z_up r 8 10)
    (cut6_1_10_us r 6 h12)
    (cut6_5_10_us r 1 h9)
    (cut6_8_10_us r 5 h7)
    (cut6_10_z_8s r 10 h8)

theorem seed25879 (r : Model) : Yes (asgn r) (seeds 25879) :=
  moveClause r 25879 (sparseMask 0x1f702c206c1086508d5090f097d09d00a1d31d731db32273373339b352b3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq7105 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_9_us r 1 h11)
    (cut1_8_9_5s r h6)
    (cut1_10_9_8s r h5)
    (cut1_9_z_10s r 9 h9)
    (cut5_1_z_9s r 1 h10)
    (cut5_8_z_us r 1 5 h12)
    (cut5_10_z_8s r 1 h8)
    (cut5_9_z_10s r 1 h7)
    (cut8_1_z_9p r 5 h14)
    (cut8_5_z_us r 5 1 h13)
    (cut8_10_z_up r 5 8 h15)
    (cut8_9_z_10p r 5)
    (cut10_1_z_up r 8 9)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)

theorem seed25880 (r : Model) : Yes (asgn r) (seeds 25880) :=
  moveClause r 25880 (sparseMask 0x245028102d4030b03e2043f049704ea063d066d06d008fd09570a1d0a6d0ac33101310331c931cd31d931dd3239327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 3 1 h16)
    (cut1_9_z_5s r 3 h13)
    (cut1_2_z_9s r 3 h6)
    (cut1_3_z_us r 3 2 h18)
    (cut5_1_z_us r 1 3 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut5_2_z_9s r 1 h8)
    (cut5_3_z_us r 1 2 h17)
    (cut9_1_z_up r 5 3 h21)
    (cut9_5_z_up r 5 1 h24)
    (cut9_2_z_up r 5 9 h22)
    (cut9_3_z_up r 5 2 h23)
    (cut2_1_9_us r 3 h5)
    (cut2_5_9_us r 1 h9)
    (cut2_9_z_5s r 9 h12)
    (cut2_3_9_us r 2 h11)
    (cut3_1_z_us r 2 3 h20)
    (cut3_5_z_us r 2 1 h15)
    (cut3_9_z_5s r 2 h7)
    (cut3_2_z_9s r 2 h10)

theorem seed25881 (r : Model) : Yes (asgn r) (seeds 25881) :=
  moveClause r 25881 (sparseMask 0x223028102d40331038f03e2041904ea063d065506d008fd09570a1d0a5f0ad13101310331c731c931cb31cd323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h16)
    (cut1_9_z_5s r 2 h13)
    (cut1_3_z_9s r 2 h11)
    (cut1_2_z_us r 2 3 h18)
    (cut5_1_z_us r 1 2 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut5_3_z_9s r 1 h5)
    (cut5_2_z_us r 1 3 h17)
    (cut9_1_z_up r 5 2 h21)
    (cut9_5_z_up r 5 1 h24)
    (cut9_3_z_up r 5 9 h23)
    (cut9_2_z_up r 5 3 h22)
    (cut3_1_9_us r 2 h9)
    (cut3_5_9_us r 1 h6)
    (cut3_9_z_5s r 9 h7)
    (cut3_2_9_us r 3 h8)
    (cut2_1_z_us r 3 2 h20)
    (cut2_5_z_us r 3 1 h15)
    (cut2_9_z_5s r 3 h12)
    (cut2_3_z_9s r 3 h10)

theorem seed25882 (r : Model) : Yes (asgn r) (seeds 25882) :=
  moveClause r 25882 (sparseMask 0x267028102d4041904ea0547059905ec063d068506d008fd09570a1d0adf0b25310131c731cb3239328332853287328932b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6768 r) rfl
  let h7 := neg h (eq6767 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 4 1 h16)
    (cut1_9_z_5s r 4 h13)
    (cut1_3_z_9s r 4 h12)
    (cut1_4_z_us r 4 3 h18)
    (cut5_1_z_us r 1 4 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut5_3_z_9s r 1 h6)
    (cut5_4_z_us r 1 3 h17)
    (cut9_1_z_up r 5 4 h21)
    (cut9_5_z_up r 5 1 h24)
    (cut9_3_z_up r 5 9 h22)
    (cut9_4_z_up r 5 3 h23)
    (cut3_1_9_us r 4 h11)
    (cut3_5_9_us r 1 h7)
    (cut3_9_z_5s r 9 h10)
    (cut3_4_9_us r 3 h9)
    (cut4_1_z_us r 3 4 h20)
    (cut4_5_z_us r 3 1 h15)
    (cut4_9_z_5s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed25883 (r : Model) : Yes (asgn r) (seeds 25883) :=
  moveClause r 25883 (sparseMask 0x1fd041904ea06d008fd0957099109bf0a1d0b15320b320f3239328732893295354138a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7116 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_9_10_5s r h7)
    (cut1_3_10_9s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut5_1_z_10s r 1 h12)
    (cut5_9_z_us r 1 5 h16)
    (cut5_3_z_9s r 1 h9)
    (cut5_10_z_us r 1 3 h14)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h18)
    (cut9_3_z_up r 5 9 h17)
    (cut9_10_z_up r 5 3)
    (cut3_1_9_10s r h5)
    (cut3_5_9_us r 1 h10)
    (cut3_9_z_5s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_1_z_up r 3 10)
    (cut10_5_z_up r 3 1)
    (cut10_9_z_up r 3 5)
    (cut10_3_z_up r 3 9)

theorem seed25884 (r : Model) : Yes (asgn r) (seeds 25884) :=
  moveClause r 25884 (sparseMask 0x223028102d40331038f03e2052105ec063d065506d008fd09570a1d0a5f0b333101310331cf31d131d331d532b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h16)
    (cut1_9_z_5s r 2 h13)
    (cut1_4_z_9s r 2 h11)
    (cut1_2_z_us r 2 4 h18)
    (cut5_1_z_us r 1 2 h19)
    (cut5_9_z_us r 1 5 h14)
    (cut5_4_z_9s r 1 h5)
    (cut5_2_z_us r 1 4 h17)
    (cut9_1_z_up r 5 2 h21)
    (cut9_5_z_up r 5 1 h24)
    (cut9_4_z_up r 5 9 h23)
    (cut9_2_z_up r 5 4 h22)
    (cut4_1_9_us r 2 h9)
    (cut4_5_9_us r 1 h6)
    (cut4_9_z_5s r 9 h7)
    (cut4_2_9_us r 4 h8)
    (cut2_1_z_us r 4 2 h20)
    (cut2_5_z_us r 4 1 h15)
    (cut2_9_z_5s r 4 h12)
    (cut2_4_z_9s r 4 h10)

theorem seed25885 (r : Model) : Yes (asgn r) (seeds 25885) :=
  moveClause r 25885 (sparseMask 0x1e5029902d4052105ec069b06d00719076f079e08fd095709610a1d0b593121312532b532e332e532e732e934ef362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq7075 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h14)
    (cut1_9_6_5s r h7)
    (cut1_4_6_9s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut5_1_z_6s r 1 h13)
    (cut5_9_z_us r 1 5 h16)
    (cut5_4_z_9s r 1 h10)
    (cut5_6_z_us r 1 4 h17)
    (cut9_1_z_up r 5 6 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut9_6_z_up r 5 4 h24)
    (cut4_1_9_6s r h5)
    (cut4_5_9_us r 1 h11)
    (cut4_9_z_5s r 9 h12)
    (cut4_6_9_us r 4 h9)
    (cut6_1_z_us r 4 6 h20)
    (cut6_5_z_us r 4 1 h19)
    (cut6_9_z_us r 4 5 h15)
    (cut6_4_z_9s r 4 h8)

theorem seed25886 (r : Model) : Yes (asgn r) (seeds 25886) :=
  moveClause r 25886 (sparseMask 0x1eb02af02d4052105ec06af06d007df082d085608fd095709690a1d0b633161316532b532e332e532eb32ed3503372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq7085 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 5 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h14)
    (cut1_9_7_5s r h7)
    (cut1_4_7_9s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut5_1_z_7s r 1 h13)
    (cut5_9_z_us r 1 5 h16)
    (cut5_4_z_9s r 1 h10)
    (cut5_7_z_us r 1 4 h17)
    (cut9_1_z_up r 5 7 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut4_1_9_7s r h5)
    (cut4_5_9_us r 1 h11)
    (cut4_9_z_5s r 9 h12)
    (cut4_7_9_us r 4 h9)
    (cut7_1_z_us r 4 7 h20)
    (cut7_5_z_us r 4 1 h19)
    (cut7_9_z_us r 4 5 h15)
    (cut7_4_z_9s r 4 h8)

theorem seed25887 (r : Model) : Yes (asgn r) (seeds 25887) :=
  moveClause r 25887 (sparseMask 0x1f102c302d4052105da05ec06c106d0088f08d508f608fd0957096e0a1d0b6b319f31a332b532e332e532ef351738073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq7095 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 5 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_9_8_5s r h7)
    (cut1_4_8_9s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut5_1_z_8s r 1 h12)
    (cut5_9_z_us r 1 5 h14)
    (cut5_4_z_9s r 1 h9)
    (cut5_8_z_us r 1 4 h15)
    (cut9_1_z_up r 5 8 h19)
    (cut9_5_z_up r 5 1 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut4_1_9_8s r h5)
    (cut4_5_9_us r 1 h10)
    (cut4_9_z_5s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_1_z_us r 4 8 h18)
    (cut8_5_z_us r 4 1 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed25888 (r : Model) : Yes (asgn r) (seeds 25888) :=
  moveClause r 25888 (sparseMask 0x1fd052105ec06d008fd0957099109bf0a1d0b75320b320f32b532e332e532f1354138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7116 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_9_10_5s r h7)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h15)
    (cut5_1_z_10s r 1 h12)
    (cut5_9_z_us r 1 5 h16)
    (cut5_4_z_9s r 1 h9)
    (cut5_10_z_us r 1 4 h14)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h18)
    (cut9_4_z_up r 5 9 h17)
    (cut9_10_z_up r 5 4)
    (cut4_1_9_10s r h5)
    (cut4_5_9_us r 1 h10)
    (cut4_9_z_5s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_1_z_up r 4 10)
    (cut10_5_z_up r 4 1)
    (cut10_9_z_up r 4 5)
    (cut10_4_z_up r 4 9)

theorem seed25889 (r : Model) : Yes (asgn r) (seeds 25889) :=
  moveClause r 25889 (sparseMask 0x28102d402f903e2063d06d006f9079e08fd095709610a1d0a5f31013123312731df31e131e331e5323d323f33773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h19)
    (cut1_9_z_5s r 2 h16)
    (cut1_6_z_9s r 2 h13)
    (cut1_2_z_6s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_6_z_9s r 1 h7)
    (cut5_2_z_6s r 1 h14)
    (cut9_1_z_up r 5 2 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut9_2_z_up r 5 6 h22)
    (cut6_1_9_us r 2 h11)
    (cut6_5_9_us r 1 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut6_2_9_us r 6 h10)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h15)
    (cut2_9_6_5s r h5)
    (cut2_6_z_9s r 6 h12)

theorem seed25890 (r : Model) : Yes (asgn r) (seeds 25890) :=
  moveClause r 25890 (sparseMask 0x28102d4040704ea063d06d006f9079e08fd095709610a1d0ac331013111311531df31e332453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 9 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h19)
    (cut1_9_z_5s r 3 h16)
    (cut1_6_z_9s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut5_1_z_us r 1 3 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_6_z_9s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut9_1_z_up r 5 3 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut6_1_9_us r 3 h12)
    (cut6_5_9_us r 1 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut6_3_9_us r 6 h8)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_9_6_5s r h5)
    (cut3_6_z_9s r 6 h9)

theorem seed25891 (r : Model) : Yes (asgn r) (seeds 25891) :=
  moveClause r 25891 (sparseMask 0x1eb02af02d406af06d006f9079e07b5085608fd0957096109690a1d312d3161316533413377337933f933fb350337373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7085 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 5 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h14)
    (cut1_9_7_5s r h7)
    (cut1_6_7_9s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut5_1_z_7s r 1 h13)
    (cut5_9_z_us r 1 5 h18)
    (cut5_6_z_9s r 1 h11)
    (cut5_7_z_6s r 1 h12)
    (cut9_1_z_up r 5 7 h21)
    (cut9_5_z_up r 5 1 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut6_1_9_7s r h5)
    (cut6_5_9_us r 1 h10)
    (cut6_9_z_us r 9 5 h17)
    (cut6_7_9_us r 6 h9)
    (cut7_1_z_us r 6 7 h20)
    (cut7_5_z_us r 6 1 h19)
    (cut7_9_z_us r 6 5 h16)
    (cut7_6_z_9s r 6 h8)

theorem seed25892 (r : Model) : Yes (asgn r) (seeds 25892) :=
  moveClause r 25892 (sparseMask 0x1fd06d006f9079e08fd0957096109750a1d314b320b320f334d337733793403354138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7116 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 5 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h13)
    (cut1_9_10_5s r h7)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut5_1_z_10s r 1 h12)
    (cut5_9_z_us r 1 5 h16)
    (cut5_6_z_9s r 1 h10)
    (cut5_10_z_6s r 1 h11)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h17)
    (cut9_6_z_up r 5 9 h18)
    (cut9_10_z_up r 5 6)
    (cut6_1_9_10s r h5)
    (cut6_5_9_us r 1 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_10_9_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)

theorem seed25893 (r : Model) : Yes (asgn r) (seeds 25893) :=
  moveClause r 25893 (sparseMask 0x28102d402ff03e2063d06d007c1085608fd095709690a1d0a5f31013163316731e731e931eb31ed32513253337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7131 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 5 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h19)
    (cut1_9_z_5s r 2 h16)
    (cut1_7_z_9s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_7_z_9s r 1 h7)
    (cut5_2_z_7s r 1 h14)
    (cut9_1_z_up r 5 2 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut9_2_z_up r 5 7 h22)
    (cut7_1_9_us r 2 h11)
    (cut7_5_9_us r 1 h6)
    (cut7_9_z_us r 9 5 h17)
    (cut7_2_9_us r 7 h10)
    (cut2_1_7_us r 2 h8)
    (cut2_5_7_us r 1 h15)
    (cut2_9_7_5s r h5)
    (cut2_7_z_9s r 7 h12)

theorem seed25894 (r : Model) : Yes (asgn r) (seeds 25894) :=
  moveClause r 25894 (sparseMask 0x28102d4040d04ea063d06d007c1085608fd095709690a1d0ac331013151315531e731eb3259325b328f3291337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 5 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h19)
    (cut1_9_z_5s r 3 h16)
    (cut1_7_z_9s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut5_1_z_us r 1 3 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut5_7_z_9s r 1 h7)
    (cut5_3_z_7s r 1 h10)
    (cut9_1_z_up r 5 3 h21)
    (cut9_5_z_up r 5 1 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut9_3_z_up r 5 7 h22)
    (cut7_1_9_us r 3 h12)
    (cut7_5_9_us r 1 h6)
    (cut7_9_z_us r 9 5 h17)
    (cut7_3_9_us r 7 h8)
    (cut3_1_7_us r 3 h14)
    (cut3_5_7_us r 1 h11)
    (cut3_9_7_5s r h5)
    (cut3_7_z_9s r 7 h9)

theorem seed25895 (r : Model) : Yes (asgn r) (seeds 25895) :=
  moveClause r 25895 (sparseMask 0x1e502d406d006ed079e07c1085608fd095709690a1d312131253169316d31eb33513353337d337f33e333f933fb34ef3633) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7237 r) rfl
  let h6 := neg h (eq7075 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6590 r) rfl
  let h18 := neg h (eq6588 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 5 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h18)
    (cut1_9_6_5s r h6)
    (cut1_7_6_9s r h5)
    (cut1_6_z_7s r 6 h16)
    (cut5_1_z_6s r 1 h17)
    (cut5_9_z_us r 1 5 h20)
    (cut5_7_z_9s r 1 h11)
    (cut5_6_z_7s r 1 h13)
    (cut9_1_z_up r 5 6 h21)
    (cut9_5_z_up r 5 1 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut7_1_9_us r 6 h14)
    (cut7_5_9_us r 1 h10)
    (cut7_9_z_us r 9 5 h19)
    (cut7_6_9_us r 7 h7)
    (cut6_1_7_us r 6 h15)
    (cut6_5_7_us r 1 h12)
    (cut6_9_7_us r 5 h9)
    (cut6_7_z_9s r 7 h8)

theorem seed25896 (r : Model) : Yes (asgn r) (seeds 25896) :=
  moveClause r 25896 (sparseMask 0x28102c202d4041304d804ea063d06c006d0087308f608fd0957096e0a1d0ac33101318f319331ef326f32713293338335b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 5 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h15)
    (cut1_9_z_5s r 3 h13)
    (cut1_8_z_9s r 3 h10)
    (cut1_3_z_8s r 3 h12)
    (cut5_1_z_us r 1 3 h16)
    (cut5_9_z_us r 1 5 h14)
    (cut5_8_z_9s r 1 h6)
    (cut5_3_z_8s r 1 h8)
    (cut9_1_z_up r 5 3 h18)
    (cut9_5_z_up r 5 1 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut9_3_z_up r 5 8 h20)
    (cut8_1_9_up r 3 h17)
    (cut8_5_9_up r 1 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_1_8_us r 3 h11)
    (cut3_5_8_us r 1 h9)
    (cut3_9_8_5s r h5)
    (cut3_8_z_9s r 8 h7)

theorem seed25897 (r : Model) : Yes (asgn r) (seeds 25897) :=
  moveClause r 25897 (sparseMask 0x1fd06c006d0087308f608fd0957096e097d0a1d31c3320b320f33733383354138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7116 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 5 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_10_us r 1 h10)
    (cut1_9_10_5s r h6)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut5_1_z_10s r 1 h9)
    (cut5_9_z_us r 1 5 h12)
    (cut5_8_z_9s r 1 h7)
    (cut5_10_z_8s r 1 h8)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h14)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut8_1_9_10p r )
    (cut8_5_9_up r 1 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)

theorem seed25898 (r : Model) : Yes (asgn r) (seeds 25898) :=
  moveClause r 25898 (sparseMask 0x28102d40311063d06d008fd095709810a1d0a5f310131f731f9320d32113297329933873591) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h15)
    (cut1_9_z_5s r 2 h13)
    (cut1_10_z_9s r 2 h12)
    (cut1_2_z_10s r 2 h8)
    (cut5_1_z_us r 1 2 h16)
    (cut5_9_z_us r 1 5 h14)
    (cut5_10_z_9s r 1 h6)
    (cut5_2_z_10s r 1 h9)
    (cut9_1_z_up r 5 2 h17)
    (cut9_5_z_up r 5 1 h18)
    (cut9_10_z_up r 5 9)
    (cut9_2_z_10p r 5)
    (cut10_1_z_up r 9 2)
    (cut10_5_z_up r 9 1)
    (cut10_9_z_up r 9 5)
    (cut10_2_z_up r 9 10)
    (cut2_1_10_us r 2 h7)
    (cut2_5_10_us r 1 h10)
    (cut2_9_10_5s r h5)
    (cut2_10_z_9s r 10 h11)

theorem seed25899 (r : Model) : Yes (asgn r) (seeds 25899) :=
  moveClause r 25899 (sparseMask 0x28102d4041f063d06d008fd095709810a1d0ac3310131f731fb31ff3295329f32a1338735cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h15)
    (cut1_9_z_5s r 3 h13)
    (cut1_10_z_9s r 3 h12)
    (cut1_3_z_10s r 3 h11)
    (cut5_1_z_us r 1 3 h16)
    (cut5_9_z_us r 1 5 h14)
    (cut5_10_z_9s r 1 h6)
    (cut5_3_z_10s r 1 h7)
    (cut9_1_z_up r 5 3 h17)
    (cut9_5_z_up r 5 1 h18)
    (cut9_10_z_up r 5 9)
    (cut9_3_z_10p r 5)
    (cut10_1_z_up r 9 3)
    (cut10_5_z_up r 9 1)
    (cut10_9_z_up r 9 5)
    (cut10_3_z_up r 9 10)
    (cut3_1_10_us r 3 h10)
    (cut3_5_10_us r 1 h8)
    (cut3_9_10_5s r h5)
    (cut3_10_z_9s r 10 h9)

theorem seed25900 (r : Model) : Yes (asgn r) (seeds 25900) :=
  moveClause r 25900 (sparseMask 0x2670281031105470599063d0685097109bf0a1d0a7d0b25310b310d32053209320d32113297329932b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 5 10 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 4 1 h16)
    (cut1_10_z_5s r 4 h13)
    (cut1_2_z_10s r 4 h7)
    (cut1_4_z_us r 4 2 h18)
    (cut5_1_z_us r 1 4 h19)
    (cut5_10_z_us r 1 5 h14)
    (cut5_2_z_10s r 1 h8)
    (cut5_4_z_us r 1 2 h17)
    (cut10_1_z_up r 5 4)
    (cut10_5_z_up r 5 1)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut2_1_10_us r 4 h6)
    (cut2_5_10_us r 1 h9)
    (cut2_10_z_5s r 10 h12)
    (cut2_4_10_us r 2 h11)
    (cut4_1_z_us r 2 4 h20)
    (cut4_5_z_us r 2 1 h15)
    (cut4_10_z_5s r 2 h5)
    (cut4_2_z_10s r 2 h10)

theorem seed25901 (r : Model) : Yes (asgn r) (seeds 25901) :=
  moveClause r 25901 (sparseMask 0x1e502990311069b0719076f097109bf09c70a1d0a97310d31213125320d32113215321934f13639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq7076 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 5 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h13)
    (cut1_10_6_5s r h7)
    (cut1_2_6_10s r h6)
    (cut1_6_z_us r 6 2 h18)
    (cut5_1_z_6s r 1 h12)
    (cut5_10_z_us r 1 5 h16)
    (cut5_2_z_10s r 1 h10)
    (cut5_6_z_us r 1 2 h17)
    (cut10_1_z_up r 5 6)
    (cut10_5_z_up r 5 1)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut2_1_10_6s r h5)
    (cut2_5_10_us r 1 h11)
    (cut2_10_z_5s r 10 h14)
    (cut2_6_10_us r 2 h9)
    (cut6_1_z_us r 2 6 h20)
    (cut6_5_z_us r 2 1 h19)
    (cut6_10_z_us r 2 5 h15)
    (cut6_2_z_10s r 2 h8)

theorem seed25902 (r : Model) : Yes (asgn r) (seeds 25902) :=
  moveClause r 25902 (sparseMask 0x2670281041f05470599063d0685097109bf0a1d0adf0b25310b31fb31ff323b329b329d329f32a132b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6780 r) rfl
  let h7 := neg h (eq6779 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 5 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_z_us r 4 1 h16)
    (cut1_10_z_5s r 4 h13)
    (cut1_3_z_10s r 4 h12)
    (cut1_4_z_us r 4 3 h18)
    (cut5_1_z_us r 1 4 h19)
    (cut5_10_z_us r 1 5 h14)
    (cut5_3_z_10s r 1 h6)
    (cut5_4_z_us r 1 3 h17)
    (cut10_1_z_up r 5 4)
    (cut10_5_z_up r 5 1)
    (cut10_3_z_up r 5 10)
    (cut10_4_z_up r 5 3)
    (cut3_1_10_us r 4 h11)
    (cut3_5_10_us r 1 h7)
    (cut3_10_z_5s r 10 h10)
    (cut3_4_10_us r 3 h9)
    (cut4_1_z_us r 3 4 h20)
    (cut4_5_z_us r 3 1 h15)
    (cut4_10_z_5s r 3 h5)
    (cut4_3_z_10s r 3 h8)

theorem seed25903 (r : Model) : Yes (asgn r) (seeds 25903) :=
  moveClause r 25903 (sparseMask 0x1f702d4041f06d009210957097109bf0a1d0b1131d731db323b329f32a132ad352d38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7106 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_10_9_5s r h7)
    (cut1_3_9_10s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut5_1_z_9s r 1 h12)
    (cut5_10_z_us r 1 5 h14)
    (cut5_3_z_10s r 1 h9)
    (cut5_9_z_us r 1 3 h15)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut3_1_10_9s r h5)
    (cut3_5_10_us r 1 h10)
    (cut3_10_z_5s r 10 h11)
    (cut3_9_10_us r 3 h8)
    (cut9_1_z_up r 3 9 h17)
    (cut9_5_z_up r 3 1 h18)
    (cut9_10_z_up r 3 5)
    (cut9_3_z_10p r 3)

theorem seed25904 (r : Model) : Yes (asgn r) (seeds 25904) :=
  moveClause r 25904 (sparseMask 0x22302810331038f0527063d0655097109bf0a1d0a5f0b33310b310d320332053207320932b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 5 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h16)
    (cut1_10_z_5s r 2 h13)
    (cut1_4_z_10s r 2 h11)
    (cut1_2_z_us r 2 4 h18)
    (cut5_1_z_us r 1 2 h19)
    (cut5_10_z_us r 1 5 h14)
    (cut5_4_z_10s r 1 h5)
    (cut5_2_z_us r 1 4 h17)
    (cut10_1_z_up r 5 2)
    (cut10_5_z_up r 5 1)
    (cut10_4_z_up r 5 10)
    (cut10_2_z_up r 5 4)
    (cut4_1_10_us r 2 h9)
    (cut4_5_10_us r 1 h6)
    (cut4_10_z_5s r 10 h7)
    (cut4_2_10_us r 4 h8)
    (cut2_1_z_us r 4 2 h20)
    (cut2_5_z_us r 4 1 h15)
    (cut2_10_z_5s r 4 h12)
    (cut2_4_z_10s r 4 h10)

theorem seed25905 (r : Model) : Yes (asgn r) (seeds 25905) :=
  moveClause r 25905 (sparseMask 0x1e502990527069b0719076f097109bf09c70a1d0b593121312532b732f332f532f732f934f136413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq7076 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 5 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_6_us r 1 h14)
    (cut1_10_6_5s r h7)
    (cut1_4_6_10s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut5_1_z_6s r 1 h13)
    (cut5_10_z_us r 1 5 h16)
    (cut5_4_z_10s r 1 h10)
    (cut5_6_z_us r 1 4 h17)
    (cut10_1_z_up r 5 6)
    (cut10_5_z_up r 5 1)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut4_1_10_6s r h5)
    (cut4_5_10_us r 1 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_6_10_us r 4 h9)
    (cut6_1_z_us r 4 6 h20)
    (cut6_5_z_us r 4 1 h19)
    (cut6_10_z_us r 4 5 h15)
    (cut6_4_z_10s r 4 h8)

theorem seed25906 (r : Model) : Yes (asgn r) (seeds 25906) :=
  moveClause r 25906 (sparseMask 0x1eb02af052706af07df082d097109bf09cd0a1d0b633161316532b732f332f532fb32fd350537473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h14)
    (cut1_10_7_5s r h7)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut5_1_z_7s r 1 h13)
    (cut5_10_z_us r 1 5 h16)
    (cut5_4_z_10s r 1 h10)
    (cut5_7_z_us r 1 4 h17)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut4_1_10_7s r h5)
    (cut4_5_10_us r 1 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_1_z_us r 4 7 h20)
    (cut7_5_z_us r 4 1 h19)
    (cut7_10_z_us r 4 5 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed25907 (r : Model) : Yes (asgn r) (seeds 25907) :=
  moveClause r 25907 (sparseMask 0x1f102c3052705d806c1088f08d5097109bf09d00a1d0b6b319f31a332b732f332f532ff3519381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTest r.q 1 5 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_10_8_5s r h7)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut5_1_z_8s r 1 h12)
    (cut5_10_z_us r 1 5 h14)
    (cut5_4_z_10s r 1 h9)
    (cut5_8_z_us r 1 4 h15)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut4_1_10_8s r h5)
    (cut4_5_10_us r 1 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_1_z_us r 4 8 h18)
    (cut8_5_z_us r 4 1 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed25908 (r : Model) : Yes (asgn r) (seeds 25908) :=
  moveClause r 25908 (sparseMask 0x1f702d4052706d009210957097109bf0a1d0b7131d731db32b732f332f53301352d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7106 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_10_9_5s r h7)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut5_1_z_9s r 1 h12)
    (cut5_10_z_us r 1 5 h14)
    (cut5_4_z_10s r 1 h9)
    (cut5_9_z_us r 1 4 h15)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut4_1_10_9s r h5)
    (cut4_5_10_us r 1 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_1_z_up r 4 9 h17)
    (cut9_5_z_up r 4 1 h18)
    (cut9_10_z_up r 4 5)
    (cut9_4_z_10p r 4)

theorem seed25909 (r : Model) : Yes (asgn r) (seeds 25909) :=
  moveClause r 25909 (sparseMask 0x28102f9063d06ff097109bf09c70a1d0a5f310b312331273213321532173219323d323f338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h19)
    (cut1_10_z_5s r 2 h16)
    (cut1_6_z_10s r 2 h13)
    (cut1_2_z_6s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_6_z_10s r 1 h7)
    (cut5_2_z_6s r 1 h14)
    (cut10_1_z_up r 5 2)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_2_z_up r 5 6)
    (cut6_1_10_us r 2 h11)
    (cut6_5_10_us r 1 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_2_10_us r 6 h10)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h15)
    (cut2_10_6_5s r h5)
    (cut2_6_z_10s r 6 h12)

theorem seed25910 (r : Model) : Yes (asgn r) (seeds 25910) :=
  moveClause r 25910 (sparseMask 0x2810407063d06ff097109bf09c70a1d0ac3310b31113115321332173245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h19)
    (cut1_10_z_5s r 3 h16)
    (cut1_6_z_10s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut5_1_z_us r 1 3 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_6_z_10s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut6_1_10_us r 3 h12)
    (cut6_5_10_us r 1 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_3_10_us r 6 h8)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_10_6_5s r h5)
    (cut3_6_z_10s r 6 h9)

theorem seed25911 (r : Model) : Yes (asgn r) (seeds 25911) :=
  moveClause r 25911 (sparseMask 0x281050f063d06ff097109bf09c70a1d0b25310b3119311d3213321732b932bb32f732f9338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 4 1 h19)
    (cut1_10_z_5s r 4 h16)
    (cut1_6_z_10s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut5_1_z_us r 1 4 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_6_z_10s r 1 h7)
    (cut5_4_z_6s r 1 h10)
    (cut10_1_z_up r 5 4)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_4_z_up r 5 6)
    (cut6_1_10_us r 4 h12)
    (cut6_5_10_us r 1 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_4_10_us r 6 h8)
    (cut4_1_6_us r 4 h14)
    (cut4_5_6_us r 1 h11)
    (cut4_10_6_5s r h5)
    (cut4_6_z_10s r 6 h9)

theorem seed25912 (r : Model) : Yes (asgn r) (seeds 25912) :=
  moveClause r 25912 (sparseMask 0x1eb02af06af06ff07b5097109bf09c709cd0a1d312d316131653341338b338d340734093505374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 5 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_7_us r 1 h14)
    (cut1_10_7_5s r h7)
    (cut1_6_7_10s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut5_1_z_7s r 1 h13)
    (cut5_10_z_us r 1 5 h18)
    (cut5_6_z_10s r 1 h11)
    (cut5_7_z_6s r 1 h12)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut6_1_10_7s r h5)
    (cut6_5_10_us r 1 h10)
    (cut6_10_z_us r 10 5 h17)
    (cut6_7_10_us r 6 h9)
    (cut7_1_z_us r 6 7 h20)
    (cut7_5_z_us r 6 1 h19)
    (cut7_10_z_us r 6 5 h16)
    (cut7_6_z_10s r 6 h8)

theorem seed25913 (r : Model) : Yes (asgn r) (seeds 25913) :=
  moveClause r 25913 (sparseMask 0x1f102c306c106ff078e0869097109bf09c709d00a1d3137319f31a33345338b338d340d351938273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7096 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h13)
    (cut1_10_8_5s r h7)
    (cut1_6_8_10s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut5_1_z_8s r 1 h12)
    (cut5_10_z_us r 1 5 h16)
    (cut5_6_z_10s r 1 h10)
    (cut5_8_z_6s r 1 h11)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut6_1_10_8s r h5)
    (cut6_5_10_us r 1 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_8_10_us r 6 h8)
    (cut8_1_z_us r 6 8 h18)
    (cut8_5_z_us r 6 1 h17)
    (cut8_10_z_up r 6 5 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed25914 (r : Model) : Yes (asgn r) (seeds 25914) :=
  moveClause r 25914 (sparseMask 0x1f702d406d006ff0901097109bf09c70a1d314131d731db3349338b338d3411352d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7106 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 5 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_9_us r 1 h13)
    (cut1_10_9_5s r h7)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut5_1_z_9s r 1 h12)
    (cut5_10_z_us r 1 5 h16)
    (cut5_6_z_10s r 1 h10)
    (cut5_9_z_6s r 1 h11)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut6_1_10_9s r h5)
    (cut6_5_10_us r 1 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_9_10_us r 6 h8)
    (cut9_1_z_up r 6 9 h17)
    (cut9_5_z_up r 6 1 h18)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)

theorem seed25915 (r : Model) : Yes (asgn r) (seeds 25915) :=
  moveClause r 25915 (sparseMask 0x28102ff063d07c7097109bf09cd0a1d0a5f310b31633167321b321d321f322132513253339133933561) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 2 1 h19)
    (cut1_10_z_5s r 2 h16)
    (cut1_7_z_10s r 2 h13)
    (cut1_2_z_7s r 2 h9)
    (cut5_1_z_us r 1 2 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_7_z_10s r 1 h7)
    (cut5_2_z_7s r 1 h14)
    (cut10_1_z_up r 5 2)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut7_1_10_us r 2 h11)
    (cut7_5_10_us r 1 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_2_10_us r 7 h10)
    (cut2_1_7_us r 2 h8)
    (cut2_5_7_us r 1 h15)
    (cut2_10_7_5s r h5)
    (cut2_7_z_10s r 7 h12)

theorem seed25916 (r : Model) : Yes (asgn r) (seeds 25916) :=
  moveClause r 25916 (sparseMask 0x281040d063d07c7097109bf09cd0a1d0ac3310b31513155321b321f3259325b32a732a93391339335a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 5 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h19)
    (cut1_10_z_5s r 3 h16)
    (cut1_7_z_10s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut5_1_z_us r 1 3 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut5_7_z_10s r 1 h7)
    (cut5_3_z_7s r 1 h10)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut7_1_10_us r 3 h12)
    (cut7_5_10_us r 1 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_3_10_us r 7 h8)
    (cut3_1_7_us r 3 h14)
    (cut3_5_7_us r 1 h11)
    (cut3_10_7_5s r h5)
    (cut3_7_z_10s r 7 h9)

theorem seed25917 (r : Model) : Yes (asgn r) (seeds 25917) :=
  moveClause r 25917 (sparseMask 0x1e506ed07c7097109bf09cd0a1d312131253169316d321f335133533391339333e73407340934f13649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7076 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6590 r) rfl
  let h18 := neg h (eq6588 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1249 r) rfl
  fiveTest r.q 1 5 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_6_us r 1 h18)
    (cut1_10_6_5s r h6)
    (cut1_7_6_10s r h5)
    (cut1_6_z_7s r 6 h16)
    (cut5_1_z_6s r 1 h17)
    (cut5_10_z_us r 1 5 h20)
    (cut5_7_z_10s r 1 h11)
    (cut5_6_z_7s r 1 h13)
    (cut10_1_z_up r 5 6)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut7_1_10_us r 6 h14)
    (cut7_5_10_us r 1 h10)
    (cut7_10_z_us r 10 5 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_1_7_us r 6 h15)
    (cut6_5_7_us r 1 h12)
    (cut6_10_7_us r 5 h9)
    (cut6_7_z_10s r 7 h8)

theorem seed25918 (r : Model) : Yes (asgn r) (seeds 25918) :=
  moveClause r 25918 (sparseMask 0x1f102ac02c306c107c70848086d08ec097109bf09cd09d00a1d3175319f31a33357339133933519382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7096 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_5_8_us r 1 h11)
    (cut1_10_8_5s r h6)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut5_1_z_8s r 1 h10)
    (cut5_10_z_us r 1 5 h14)
    (cut5_7_z_10s r 1 h8)
    (cut5_8_z_7s r 1 h9)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut7_1_10_8p r h17)
    (cut7_5_10_us r 1 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_1_z_us r 7 8 h16)
    (cut8_5_z_us r 7 1 h15)
    (cut8_10_z_up r 7 5 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed25919 (r : Model) : Yes (asgn r) (seeds 25919) :=
  moveClause r 25919 (sparseMask 0x28102c0041304d6063d06be0879097109bf09d00a1d0ac3310b318f31933223326f327132ab339735b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 5 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_5_z_us r 3 1 h15)
    (cut1_10_z_5s r 3 h13)
    (cut1_8_z_10s r 3 h10)
    (cut1_3_z_8s r 3 h12)
    (cut5_1_z_us r 1 3 h16)
    (cut5_10_z_us r 1 5 h14)
    (cut5_8_z_10s r 1 h6)
    (cut5_3_z_8s r 1 h8)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)
    (cut10_8_z_up r 5 10)
    (cut10_3_z_up r 5 8)
    (cut8_1_10_up r 3 h17)
    (cut8_5_10_up r 1 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_1_8_us r 3 h11)
    (cut3_5_8_us r 1 h9)
    (cut3_10_8_5s r h5)
    (cut3_8_z_10s r 8 h7)

end ElevenFiveSAT
