import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26400 (r : Model) : Yes (asgn r) (seeds 26400) :=
  moveClause r 26400 (sparseMask 0x1eb02d4061b06aa06d007c709570966097109cd0a49317f321b321f338735053733373538eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7366 r) rfl
  let h7 := neg h (eq7365 r) rfl
  let h8 := neg h (eq7086 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 9 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_5_7_9s r h7)
    (cut1_10_7_5s r h8)
    (cut1_7_z_10s r 7 h11)
    (cut9_1_z_up r 1 7 h15)
    (cut9_5_z_up r 1 9 h17)
    (cut9_10_z_up r 1 5)
    (cut9_7_z_10p r 1)
    (cut5_1_9_7s r h6)
    (cut5_9_z_us r 9 1 h14)
    (cut5_10_9_us r 5 h9)
    (cut5_7_9_10s r h5)
    (cut10_1_z_up r 5 7)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut7_1_10_us r 7 h10)
    (cut7_9_10_up r 1 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)

theorem seed26401 (r : Model) : Yes (asgn r) (seeds 26401) :=
  moveClause r 26401 (sparseMask 0x22302d4033103e2050f05ec06f9079e0921092f09610a490a5f0b333119311b311d311f31df31e131e331e532c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h18)
    (cut1_6_z_9s r 2 h11)
    (cut1_4_z_6s r 2 h15)
    (cut1_2_z_us r 2 4 h19)
    (cut9_1_z_up r 1 2 h21)
    (cut9_6_z_up r 1 9 h24)
    (cut9_4_z_up r 1 6 h23)
    (cut9_2_z_up r 1 4 h22)
    (cut6_1_9_us r 2 h9)
    (cut6_9_z_us r 9 1 h16)
    (cut6_4_9_us r 6 h5)
    (cut6_2_9_us r 4 h8)
    (cut4_1_6_us r 2 h13)
    (cut4_9_6_us r 1 h7)
    (cut4_6_z_9s r 6 h6)
    (cut4_2_6_us r 4 h12)
    (cut2_1_z_us r 4 2 h20)
    (cut2_9_z_us r 4 1 h17)
    (cut2_6_z_9s r 4 h10)
    (cut2_4_z_6s r 4 h14)

theorem seed26402 (r : Model) : Yes (asgn r) (seeds 26402) :=
  moveClause r 26402 (sparseMask 0x41016502af02d4050f05c705ec079e07df0856096109690a490b63317f32bd32c132e732e933f933fb35ff360137373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7212 r) rfl
  let h8 := neg h (eq7211 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 6 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h15)
    (cut1_6_7_9s r h6)
    (cut1_4_7_6s r h8)
    (cut1_7_z_us r 7 4 h18)
    (cut9_1_z_up r 1 7 h21)
    (cut9_6_z_up r 1 9 h23)
    (cut9_4_z_up r 1 6 h22)
    (cut9_7_z_up r 1 4 h24)
    (cut6_1_9_7s r h5)
    (cut6_9_z_us r 9 1 h17)
    (cut6_4_9_us r 6 h11)
    (cut6_7_9_us r 4 h10)
    (cut4_1_6_7s r h7)
    (cut4_9_6_us r 1 h13)
    (cut4_6_z_9s r 6 h12)
    (cut4_7_6_us r 4 h14)
    (cut7_1_z_us r 4 7 h20)
    (cut7_9_z_us r 4 1 h16)
    (cut7_6_z_9s r 4 h9)
    (cut7_4_z_us r 4 6 h19)

theorem seed26403 (r : Model) : Yes (asgn r) (seeds 26403) :=
  moveClause r 26403 (sparseMask 0x4b016502c302d4050f05db05ec0790079e088f08f60961096e0a490b6b31bb32bf32c132e732e933ff36153617380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAlt r.q 1 9 6 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h14)
    (cut1_6_8_9s r h6)
    (cut1_4_8_6s r h8)
    (cut1_8_z_us r 8 4 h16)
    (cut9_1_z_up r 1 8 h19)
    (cut9_6_z_up r 1 9 h22)
    (cut9_4_z_up r 1 6 h20)
    (cut9_8_z_up r 1 4 h23)
    (cut6_1_9_8s r h5)
    (cut6_9_z_us r 9 1 h15)
    (cut6_4_9_us r 6 h10)
    (cut6_8_9_us r 4 h9)
    (cut4_1_6_8s r h7)
    (cut4_9_6_us r 1 h12)
    (cut4_6_z_9s r 6 h11)
    (cut4_8_6_us r 4 h13)
    (cut8_1_z_us r 4 8 h18)
    (cut8_9_z_up r 4 1 h24)
    (cut8_6_z_9p r 4 h21)
    (cut8_4_z_us r 4 6 h17)

theorem seed26404 (r : Model) : Yes (asgn r) (seeds 26404) :=
  moveClause r 26404 (sparseMask 0x1fd050f05ec06f9079e096109910a490b75322732c132c332e732e934033641364338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7245 r) rfl
  let h8 := neg h (eq7244 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h14)
    (cut1_6_10_9s r h6)
    (cut1_4_10_6s r h8)
    (cut1_10_z_us r 10 4 h15)
    (cut9_1_z_10p r 1)
    (cut9_6_z_up r 1 9 h18)
    (cut9_4_z_up r 1 6 h17)
    (cut9_10_z_up r 1 4)
    (cut6_1_9_10s r h5)
    (cut6_9_z_us r 9 1 h16)
    (cut6_4_9_us r 6 h10)
    (cut6_10_9_us r 4 h9)
    (cut4_1_6_10s r h7)
    (cut4_9_6_us r 1 h13)
    (cut4_6_z_9s r 6 h11)
    (cut4_10_6_us r 4 h12)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_6_z_up r 4 9)
    (cut10_4_z_up r 4 6)

theorem seed26405 (r : Model) : Yes (asgn r) (seeds 26405) :=
  moveClause r 26405 (sparseMask 0x1eb02af02d4060906af06d006f9079e07b10856096109690a4930ed317f334133493377337933f933fb3603360537373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7214 r) rfl
  let h8 := neg h (eq7213 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h15)
    (cut1_6_7_9s r h6)
    (cut1_5_7_6s r h8)
    (cut1_7_z_5s r 7 h16)
    (cut9_1_z_up r 1 7 h21)
    (cut9_6_z_up r 1 9 h23)
    (cut9_5_z_up r 1 6 h22)
    (cut9_7_z_up r 1 5 h24)
    (cut6_1_9_7s r h5)
    (cut6_9_z_us r 9 1 h18)
    (cut6_5_9_us r 6 h11)
    (cut6_7_9_us r 5 h10)
    (cut5_1_6_7s r h7)
    (cut5_9_6_us r 1 h13)
    (cut5_6_z_9s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_1_z_us r 5 7 h20)
    (cut7_9_z_us r 5 1 h17)
    (cut7_6_z_9s r 5 h9)
    (cut7_5_z_us r 5 6 h19)

theorem seed26406 (r : Model) : Yes (asgn r) (seeds 26406) :=
  moveClause r 26406 (sparseMask 0x2af02d4051505c705ec06f9079e07b508560921096109690a490b25312d3159315d31df31e332bd32cf33f933fb37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h18)
    (cut1_6_z_9s r 4 h12)
    (cut1_7_z_6s r 4 h15)
    (cut1_4_z_7s r 4 h14)
    (cut9_1_z_up r 1 4 h21)
    (cut9_6_z_up r 1 9 h23)
    (cut9_7_z_up r 1 6 h24)
    (cut9_4_z_up r 1 7 h22)
    (cut6_1_9_us r 4 h11)
    (cut6_9_z_us r 9 1 h17)
    (cut6_7_9_us r 6 h8)
    (cut6_4_9_7s r h5)
    (cut7_1_z_us r 6 4 h20)
    (cut7_9_z_us r 6 1 h16)
    (cut7_6_z_9s r 6 h7)
    (cut7_4_z_us r 6 7 h19)
    (cut4_1_7_us r 4 h13)
    (cut4_9_7_us r 1 h9)
    (cut4_6_7_9s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed26407 (r : Model) : Yes (asgn r) (seeds 26407) :=
  moveClause r 26407 (sparseMask 0x1df02af02d4060f06af06d006f9079e07b50856096109690a4931013161316531e33341335b33f933fb34eb352737ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7103 r) rfl
  let h8 := neg h (eq7073 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h16)
    (cut1_6_5_9s r h7)
    (cut1_7_5_6s r h8)
    (cut1_5_z_7s r 5 h15)
    (cut9_1_z_up r 1 5 h21)
    (cut9_6_z_up r 1 9 h23)
    (cut9_7_z_up r 1 6 h24)
    (cut9_5_z_up r 1 7 h22)
    (cut6_1_9_us r 5 h13)
    (cut6_9_z_us r 9 1 h18)
    (cut6_7_9_us r 6 h10)
    (cut6_5_9_7s r h5)
    (cut7_1_z_us r 6 5 h20)
    (cut7_9_z_us r 6 1 h17)
    (cut7_6_z_9s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_1_7_us r 5 h14)
    (cut5_9_7_us r 1 h11)
    (cut5_6_7_9s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed26408 (r : Model) : Yes (asgn r) (seeds 26408) :=
  moveClause r 26408 (sparseMask 0x4b016502c302d40790079e07b5084b0856086d08e208ef08f609610969096e0a49317531b331bb33f933fb361d380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7226 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 6 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h10)
    (cut1_6_8_9s r h6)
    (cut1_7_8_6s r h7)
    (cut1_8_z_7s r 8 h12)
    (cut9_1_z_up r 1 8 h18)
    (cut9_6_z_up r 1 9 h20)
    (cut9_7_z_up r 1 6 h21)
    (cut9_8_z_up r 1 7 h23)
    (cut6_1_9_8s r h5)
    (cut6_9_z_us r 9 1 h14)
    (cut6_7_9_us r 6 h9)
    (cut6_8_9_7p r h22)
    (cut7_1_z_8s r 6 h11)
    (cut7_9_z_us r 6 1 h13)
    (cut7_6_z_9s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_1_z_us r 7 8 h17)
    (cut8_9_z_up r 7 1 h24)
    (cut8_6_z_9p r 7 h19)
    (cut8_7_z_us r 7 6 h16)

theorem seed26409 (r : Model) : Yes (asgn r) (seeds 26409) :=
  moveClause r 26409 (sparseMask 0x2c302d4041304d904ea06f90790079e086908f609210961096e0a490ac33137318f319331df31e3324b327b33ff385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_6_z_9s r 3 h11)
    (cut1_8_z_6s r 3 h14)
    (cut1_3_z_8s r 3 h13)
    (cut9_1_z_up r 1 3 h19)
    (cut9_6_z_up r 1 9 h22)
    (cut9_8_z_up r 1 6 h23)
    (cut9_3_z_up r 1 8 h20)
    (cut6_1_9_us r 3 h10)
    (cut6_9_z_us r 9 1 h15)
    (cut6_8_9_us r 6 h7)
    (cut6_3_9_8s r h5)
    (cut8_1_z_us r 6 3 h18)
    (cut8_9_z_up r 6 1 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_3_z_us r 6 8 h17)
    (cut3_1_8_us r 3 h12)
    (cut3_9_8_us r 1 h8)
    (cut3_6_8_9s r h6)
    (cut3_8_z_6s r 8 h9)

theorem seed26410 (r : Model) : Yes (asgn r) (seeds 26410) :=
  moveClause r 26410 (sparseMask 0x1eb02c302d406f907800790079e07bb083c084b0856086908ef08f609610968096e0a49317f31af31b333ff360737373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7215 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_6_7_9s r h6)
    (cut1_8_7_6s r h7)
    (cut1_7_z_8s r 7 h10)
    (cut9_1_z_up r 1 7 h16)
    (cut9_6_z_up r 1 9 h19)
    (cut9_8_z_up r 1 6 h22)
    (cut9_7_z_up r 1 8 h21)
    (cut6_1_9_7s r h5)
    (cut6_9_z_us r 9 1 h12)
    (cut6_8_9_us r 6 h8)
    (cut6_7_9_8p r h20)
    (cut8_1_z_us r 6 7 h15)
    (cut8_9_z_up r 6 1 h24)
    (cut8_6_z_9p r 6 h18)
    (cut8_7_z_us r 6 8 h14)
    (cut7_1_8_us r 7 h9)
    (cut7_9_8_up r 1 h23)
    (cut7_6_8_9p r h17)
    (cut7_8_z_us r 8 6 h13)

theorem seed26411 (r : Model) : Yes (asgn r) (seeds 26411) :=
  moveClause r 26411 (sparseMask 0x2d4031106f9079e0921096109750a490a5f314b314d31df31e3322932973299340338c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_6_z_9s r 2 h12)
    (cut1_10_z_6s r 2 h14)
    (cut1_2_z_10s r 2 h9)
    (cut9_1_z_up r 1 2 h17)
    (cut9_6_z_up r 1 9 h18)
    (cut9_10_z_up r 1 6)
    (cut9_2_z_10p r 1)
    (cut6_1_9_us r 2 h11)
    (cut6_9_z_us r 9 1 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_2_9_10s r h5)
    (cut10_1_z_up r 6 2)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)
    (cut10_2_z_up r 6 10)
    (cut2_1_10_us r 2 h8)
    (cut2_9_10_us r 1 h10)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h13)

theorem seed26412 (r : Model) : Yes (asgn r) (seeds 26412) :=
  moveClause r 26412 (sparseMask 0x2d4041f06f9079e0921096109750a490ac3314b31df31e331fb31ff324f32ad340338d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_6_z_9s r 3 h13)
    (cut1_10_z_6s r 3 h14)
    (cut1_3_z_10s r 3 h11)
    (cut9_1_z_up r 1 3 h17)
    (cut9_6_z_up r 1 9 h18)
    (cut9_10_z_up r 1 6)
    (cut9_3_z_10p r 1)
    (cut6_1_9_us r 3 h12)
    (cut6_9_z_us r 9 1 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_3_9_10s r h5)
    (cut10_1_z_up r 6 3)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)
    (cut10_3_z_up r 6 10)
    (cut3_1_10_us r 3 h10)
    (cut3_9_10_us r 1 h8)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h9)

theorem seed26413 (r : Model) : Yes (asgn r) (seeds 26413) :=
  moveClause r 26413 (sparseMask 0x2d4052706f9079e0921096109750a490b25314b31df31e33203320732c33301340338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_6_z_9s r 4 h13)
    (cut1_10_z_6s r 4 h14)
    (cut1_4_z_10s r 4 h11)
    (cut9_1_z_up r 1 4 h17)
    (cut9_6_z_up r 1 9 h18)
    (cut9_10_z_up r 1 6)
    (cut9_4_z_10p r 1)
    (cut6_1_9_us r 4 h12)
    (cut6_9_z_us r 9 1 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_4_9_10s r h5)
    (cut10_1_z_up r 6 4)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)
    (cut10_4_z_up r 6 10)
    (cut4_1_10_us r 4 h10)
    (cut4_9_10_us r 1 h8)
    (cut4_6_10_9s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed26414 (r : Model) : Yes (asgn r) (seeds 26414) :=
  moveClause r 26414 (sparseMask 0x1df02d4062106f9079e096109750a49310131e3320b320f334d339b340334f1352738e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7103 r) rfl
  let h8 := neg h (eq7076 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6685 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 9 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h15)
    (cut1_6_5_9s r h7)
    (cut1_10_5_6s r h8)
    (cut1_5_z_10s r 5 h13)
    (cut9_1_z_up r 1 5 h17)
    (cut9_6_z_up r 1 9 h18)
    (cut9_10_z_up r 1 6)
    (cut9_5_z_10p r 1)
    (cut6_1_9_us r 5 h14)
    (cut6_9_z_us r 9 1 h16)
    (cut6_10_9_us r 6 h9)
    (cut6_5_9_10s r h5)
    (cut10_1_z_up r 6 5)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)
    (cut10_5_z_up r 6 10)
    (cut5_1_10_us r 5 h12)
    (cut5_9_10_us r 1 h10)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h11)

theorem seed26415 (r : Model) : Yes (asgn r) (seeds 26415) :=
  moveClause r 26415 (sparseMask 0x1eb02d406f9077c079e07c7083809610966097509cd0a49317f321b321f3403360b37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 9 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h11)
    (cut1_6_7_9s r h6)
    (cut1_10_7_6s r h7)
    (cut1_7_z_10s r 7 h10)
    (cut9_1_z_up r 1 7 h14)
    (cut9_6_z_up r 1 9 h16)
    (cut9_10_z_up r 1 6)
    (cut9_7_z_10p r 1)
    (cut6_1_9_7s r h5)
    (cut6_9_z_us r 9 1 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_1_z_up r 6 7)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h9)
    (cut7_9_10_up r 1 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed26416 (r : Model) : Yes (asgn r) (seeds 26416) :=
  moveClause r 26416 (sparseMask 0x47005f018701c002aa08560969099109ca0a490ccb317b317d31833187322734cf34d138b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7060 r) rfl
  let h7 := neg h (eq7059 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 1 9 7 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_7_10_9s r h5)
    (cut1_0_10_7s r h6)
    (cut1_10_z_us r 10 0 h13)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut9_0_z_up r 1 7 h15)
    (cut9_10_z_up r 1 0)
    (cut7_1_9_10p r h16)
    (cut7_9_z_us r 9 1 h14)
    (cut7_0_9_us r 7 h10)
    (cut7_10_9_up r 0 h18)
    (cut0_1_7_10s r h7)
    (cut0_9_7_us r 1 h11)
    (cut0_7_z_9s r 7 h12)
    (cut0_10_7_us r 0 h9)
    (cut10_1_z_up r 0 10)
    (cut10_9_z_up r 0 1)
    (cut10_7_z_up r 0 9)
    (cut10_0_z_up r 0 7)

theorem seed26417 (r : Model) : Yes (asgn r) (seeds 26417) :=
  moveClause r 26417 (sparseMask 0x26702d4040d04ea054705ec07c108560921094b09690a490adf0b253151315531e731eb325532573263328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 7 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_z_us r 4 1 h18)
    (cut1_7_z_9s r 4 h13)
    (cut1_3_z_7s r 4 h15)
    (cut1_4_z_us r 4 3 h19)
    (cut9_1_z_up r 1 4 h21)
    (cut9_7_z_up r 1 9 h24)
    (cut9_3_z_up r 1 7 h22)
    (cut9_4_z_up r 1 3 h23)
    (cut7_1_9_us r 4 h12)
    (cut7_9_z_us r 9 1 h16)
    (cut7_3_9_us r 7 h7)
    (cut7_4_9_us r 3 h5)
    (cut3_1_7_us r 4 h14)
    (cut3_9_7_us r 1 h9)
    (cut3_7_z_9s r 7 h8)
    (cut3_4_7_us r 3 h11)
    (cut4_1_z_us r 3 4 h20)
    (cut4_9_z_us r 3 1 h17)
    (cut4_7_z_9s r 3 h6)
    (cut4_3_z_7s r 3 h10)

theorem seed26418 (r : Model) : Yes (asgn r) (seeds 26418) :=
  moveClause r 26418 (sparseMask 0x24502d4043f04ea051505ec07c108560921093d09690a490ac30b413159315d31e731eb32553257328f329132cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h18)
    (cut1_7_z_9s r 3 h13)
    (cut1_4_z_7s r 3 h15)
    (cut1_3_z_us r 3 4 h19)
    (cut9_1_z_up r 1 3 h21)
    (cut9_7_z_up r 1 9 h24)
    (cut9_4_z_up r 1 7 h23)
    (cut9_3_z_up r 1 4 h22)
    (cut7_1_9_us r 3 h12)
    (cut7_9_z_us r 9 1 h16)
    (cut7_4_9_us r 7 h5)
    (cut7_3_9_us r 4 h8)
    (cut4_1_7_us r 3 h14)
    (cut4_9_7_us r 1 h7)
    (cut4_7_z_9s r 7 h6)
    (cut4_3_7_us r 4 h10)
    (cut3_1_z_us r 4 3 h20)
    (cut3_9_z_us r 4 1 h17)
    (cut3_7_z_9s r 4 h9)
    (cut3_4_z_7s r 4 h11)

theorem seed26419 (r : Model) : Yes (asgn r) (seeds 26419) :=
  moveClause r 26419 (sparseMask 0x1f102ae02c302d4051505db05ec07c1084a0856088f08ee08f60969096e0a490b6b31bb32cd32cf32eb32ed371737193813) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1097 r) rfl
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
  fiveTest r.q 1 9 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h12)
    (cut1_7_8_9s r h5)
    (cut1_4_8_7s r h7)
    (cut1_8_z_us r 8 4 h14)
    (cut9_1_z_up r 1 8 h18)
    (cut9_7_z_up r 1 9 h21)
    (cut9_4_z_up r 1 7 h19)
    (cut9_8_z_up r 1 4 h23)
    (cut7_1_9_8p r h17)
    (cut7_9_z_us r 9 1 h13)
    (cut7_4_9_us r 7 h8)
    (cut7_8_9_up r 4 h22)
    (cut4_1_7_8s r h6)
    (cut4_9_7_us r 1 h10)
    (cut4_7_z_9s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_1_z_us r 4 8 h16)
    (cut8_9_z_up r 4 1 h24)
    (cut8_7_z_9p r 4 h20)
    (cut8_4_z_us r 4 7 h15)

theorem seed26420 (r : Model) : Yes (asgn r) (seeds 26420) :=
  moveClause r 26420 (sparseMask 0x1fd02aa051505ec07c108560969099109ca0a490b75322732cf32d132eb32ed3747374938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h12)
    (cut1_7_10_9s r h5)
    (cut1_4_10_7s r h7)
    (cut1_10_z_us r 10 4 h13)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut9_4_z_up r 1 7 h16)
    (cut9_10_z_up r 1 4)
    (cut7_1_9_10p r h15)
    (cut7_9_z_us r 9 1 h14)
    (cut7_4_9_us r 7 h8)
    (cut7_10_9_up r 4 h18)
    (cut4_1_7_10s r h6)
    (cut4_9_7_us r 1 h11)
    (cut4_7_z_9s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed26421 (r : Model) : Yes (asgn r) (seeds 26421) :=
  moveClause r 26421 (sparseMask 0x5f018702aa051505ec08560969099109ca0a490b75322732cf32d132eb32ed3747374938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 1 9 7 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h12)
    (cut1_7_10_9s r h5)
    (cut1_4_10_7s r h7)
    (cut1_10_z_us r 10 4 h13)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut9_4_z_up r 1 7 h16)
    (cut9_10_z_up r 1 4)
    (cut7_1_9_10p r h15)
    (cut7_9_z_us r 9 1 h14)
    (cut7_4_9_us r 7 h8)
    (cut7_10_9_up r 4 h18)
    (cut4_1_7_10s r h6)
    (cut4_9_7_us r 1 h11)
    (cut4_7_z_9s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed26422 (r : Model) : Yes (asgn r) (seeds 26422) :=
  moveClause r 26422 (sparseMask 0x370187029902d4060f06d006e7079e0856096109690a4930e3314131eb33513353335b337d337f33f933fb360336053633) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7237 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6689 r) rfl
  let h16 := neg h (eq6604 r) rfl
  let h17 := neg h (eq6557 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 9 7 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_6_us r 1 h16)
    (cut1_7_6_9s r h5)
    (cut1_5_6_7s r h7)
    (cut1_6_z_5s r 6 h17)
    (cut9_1_z_up r 1 6 h21)
    (cut9_7_z_up r 1 9 h24)
    (cut9_5_z_up r 1 7 h22)
    (cut9_6_z_up r 1 5 h23)
    (cut7_1_9_us r 6 h15)
    (cut7_9_z_us r 9 1 h18)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h8)
    (cut5_1_7_6s r h6)
    (cut5_9_7_us r 1 h12)
    (cut5_7_z_9s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_1_z_us r 5 6 h20)
    (cut6_9_z_us r 5 1 h19)
    (cut6_7_z_9s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed26423 (r : Model) : Yes (asgn r) (seeds 26423) :=
  moveClause r 26423 (sparseMask 0x2d402f903e206ed079e07c10856092109690a490a5f31433169316b316d316f31e731eb31ed323d323f33e333f933fb367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6605 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 9 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h20)
    (cut1_7_z_9s r 2 h13)
    (cut1_6_z_7s r 2 h17)
    (cut1_2_z_6s r 2 h10)
    (cut9_1_z_up r 1 2 h21)
    (cut9_7_z_up r 1 9 h24)
    (cut9_6_z_up r 1 7 h23)
    (cut9_2_z_up r 1 6 h22)
    (cut7_1_9_us r 2 h12)
    (cut7_9_z_us r 9 1 h19)
    (cut7_6_9_us r 7 h6)
    (cut7_2_9_us r 6 h11)
    (cut6_1_7_us r 2 h15)
    (cut6_9_7_us r 1 h8)
    (cut6_7_z_9s r 7 h7)
    (cut6_2_7_us r 6 h14)
    (cut2_1_6_us r 2 h9)
    (cut2_9_6_us r 1 h18)
    (cut2_7_6_9s r h5)
    (cut2_6_z_7s r 6 h16)

theorem seed26424 (r : Model) : Yes (asgn r) (seeds 26424) :=
  moveClause r 26424 (sparseMask 0x1df02c302d4061506ae06c106d007c1084a0856086d08ee08f60969096e0a493101319f31a331eb3357336f350135293893) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7104 r) rfl
  let h7 := neg h (eq7084 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h13)
    (cut1_7_5_9s r h6)
    (cut1_8_5_7s r h7)
    (cut1_5_z_8s r 5 h12)
    (cut9_1_z_up r 1 5 h17)
    (cut9_7_z_up r 1 9 h21)
    (cut9_8_z_up r 1 7 h23)
    (cut9_5_z_up r 1 8 h19)
    (cut7_1_9_us r 5 h10)
    (cut7_9_z_us r 9 1 h14)
    (cut7_8_9_up r 7 h22)
    (cut7_5_9_8p r h18)
    (cut8_1_z_us r 7 5 h16)
    (cut8_9_z_up r 7 1 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_5_z_us r 7 8 h15)
    (cut5_1_8_us r 5 h11)
    (cut5_9_8_us r 1 h8)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed26425 (r : Model) : Yes (asgn r) (seeds 26425) :=
  moveClause r 26425 (sparseMask 0x1fd02aa02c007c1084a0856086d08ee08f60969096e097d09d00a4931c33227375338b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7381 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq342 r) rfl
  let h11 := pos h (eq353 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 1 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h7)
    (cut1_7_10_9s r h5)
    (cut1_8_10_7s r h6)
    (cut1_10_z_8s r 10 h8)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h13)
    (cut9_8_z_up r 1 7 h15)
    (cut9_10_z_up r 1 8)
    (cut7_1_9_10p r h10)
    (cut7_9_z_us r 9 1 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_1_z_10p r 7 h11)
    (cut8_9_z_up r 7 1 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_1_z_up r 8 10)
    (cut10_9_z_up r 8 1)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed26426 (r : Model) : Yes (asgn r) (seeds 26426) :=
  moveClause r 26426 (sparseMask 0x2d4031103b807c1085609210969097909ca0a490a5f3189318b31e731eb32293297329938c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h14)
    (cut1_7_z_9s r 2 h10)
    (cut1_10_z_7s r 2 h12)
    (cut1_2_z_10s r 2 h7)
    (cut9_1_z_up r 1 2 h15)
    (cut9_7_z_up r 1 9 h17)
    (cut9_10_z_up r 1 7)
    (cut9_2_z_10p r 1)
    (cut7_1_9_us r 2 h9)
    (cut7_9_z_us r 9 1 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_2_9_10p r h16)
    (cut10_1_z_up r 7 2)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_2_z_up r 7 10)
    (cut2_1_10_us r 2 h6)
    (cut2_9_10_us r 1 h8)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h11)

theorem seed26427 (r : Model) : Yes (asgn r) (seeds 26427) :=
  moveClause r 26427 (sparseMask 0x2d4041f04c007c1085609210969097909ca0a490ac3318931e731eb31fb31ff326532ad38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h14)
    (cut1_7_z_9s r 3 h11)
    (cut1_10_z_7s r 3 h12)
    (cut1_3_z_10s r 3 h9)
    (cut9_1_z_up r 1 3 h15)
    (cut9_7_z_up r 1 9 h17)
    (cut9_10_z_up r 1 7)
    (cut9_3_z_10p r 1)
    (cut7_1_9_us r 3 h10)
    (cut7_9_z_us r 9 1 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_3_9_10p r h16)
    (cut10_1_z_up r 7 3)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_3_z_up r 7 10)
    (cut3_1_10_us r 3 h8)
    (cut3_9_10_us r 1 h6)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h7)

theorem seed26428 (r : Model) : Yes (asgn r) (seeds 26428) :=
  moveClause r 26428 (sparseMask 0x2d4052705c207c1085609210969097909ca0a490b25318931e731eb3203320732d1330138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h14)
    (cut1_7_z_9s r 4 h11)
    (cut1_10_z_7s r 4 h12)
    (cut1_4_z_10s r 4 h9)
    (cut9_1_z_up r 1 4 h15)
    (cut9_7_z_up r 1 9 h17)
    (cut9_10_z_up r 1 7)
    (cut9_4_z_10p r 1)
    (cut7_1_9_us r 4 h10)
    (cut7_9_z_us r 9 1 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_4_9_10p r h16)
    (cut10_1_z_up r 7 4)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_4_z_up r 7 10)
    (cut4_1_10_us r 4 h8)
    (cut4_9_10_us r 1 h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed26429 (r : Model) : Yes (asgn r) (seeds 26429) :=
  moveClause r 26429 (sparseMask 0x1df02d4062106aa07c108560969097909ca0a49310131eb320b320f335f339b3505352938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7104 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_5_us r 1 h13)
    (cut1_7_5_9s r h6)
    (cut1_10_5_7s r h7)
    (cut1_5_z_10s r 5 h11)
    (cut9_1_z_up r 1 5 h15)
    (cut9_7_z_up r 1 9 h17)
    (cut9_10_z_up r 1 7)
    (cut9_5_z_10p r 1)
    (cut7_1_9_us r 5 h12)
    (cut7_9_z_us r 9 1 h14)
    (cut7_10_9_up r 7 h18)
    (cut7_5_9_10p r h16)
    (cut10_1_z_up r 7 5)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_5_z_up r 7 10)
    (cut5_1_10_us r 5 h10)
    (cut5_9_10_us r 1 h8)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h9)

theorem seed26430 (r : Model) : Yes (asgn r) (seeds 26430) :=
  moveClause r 26430 (sparseMask 0x1e502d406ff077c07c1083808560969097909ca0a49314131eb3213321733e73411360b3633) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7237 r) rfl
  let h6 := neg h (eq7217 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6604 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_6_us r 1 h12)
    (cut1_7_6_9s r h5)
    (cut1_10_6_7s r h6)
    (cut1_6_z_10s r 6 h10)
    (cut9_1_z_up r 1 6 h14)
    (cut9_7_z_up r 1 9 h17)
    (cut9_10_z_up r 1 7)
    (cut9_6_z_10p r 1)
    (cut7_1_9_us r 6 h11)
    (cut7_9_z_us r 9 1 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_1_z_up r 7 6)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_1_10_us r 6 h9)
    (cut6_9_10_us r 1 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)

theorem seed26431 (r : Model) : Yes (asgn r) (seeds 26431) :=
  moveClause r 26431 (sparseMask 0x1f102ae02c002d407c1085608790969097909ca09d00a4931bb322337253813) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7358 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq344 r) rfl
  let h11 := pos h (eq353 r) rfl
  let h12 := pos h (eq363 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_8_us r 1 h8)
    (cut1_7_8_9s r h5)
    (cut1_10_8_7s r h6)
    (cut1_8_z_10s r 8 h7)
    (cut9_1_z_up r 1 8 h12)
    (cut9_7_z_up r 1 9 h13)
    (cut9_10_z_up r 1 7)
    (cut9_8_z_10p r 1)
    (cut7_1_9_8p r h10)
    (cut7_9_z_us r 9 1 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_1_z_up r 7 8)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h11)
    (cut8_9_10_up r 1)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed26432 (r : Model) : Yes (asgn r) (seeds 26432) :=
  moveClause r 26432 (sparseMask 0x51005f01a301aa01c008f6096e09910a490ccb31b731b931c1322734d734d938b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7064 r) rfl
  let h7 := neg h (eq7063 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h8)
    (cut1_8_10_9s r h5)
    (cut1_0_10_8s r h6)
    (cut1_10_z_us r 10 0 h12)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_0_z_up r 1 8 h14)
    (cut9_10_z_up r 1 0)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_0_9_up r 8 h13)
    (cut8_10_9_up r 0)
    (cut0_1_8_10s r h7)
    (cut0_9_8_us r 1 h10)
    (cut0_8_z_9s r 8 h11)
    (cut0_10_8_us r 0 h9)
    (cut10_1_z_up r 0 10)
    (cut10_9_z_up r 0 1)
    (cut10_8_z_up r 0 9)
    (cut10_0_z_up r 0 8)

theorem seed26433 (r : Model) : Yes (asgn r) (seeds 26433) :=
  moveClause r 26433 (sparseMask 0x22302c202d4033103d003e2041304d804ea087308f60921092f096e0a490a5f0ad1318f31913193319531ef31f1327b3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h14)
    (cut1_8_z_9s r 2 h8)
    (cut1_3_z_8s r 2 h12)
    (cut1_2_z_us r 2 3 h15)
    (cut9_1_z_up r 1 2 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_3_z_up r 1 8 h22)
    (cut9_2_z_up r 1 3 h20)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_3_9_up r 8 h21)
    (cut8_2_9_up r 3 h19)
    (cut3_1_8_us r 2 h10)
    (cut3_9_8_us r 1 h6)
    (cut3_8_z_9s r 8 h5)
    (cut3_2_8_us r 3 h9)
    (cut2_1_z_us r 3 2 h16)
    (cut2_9_z_us r 3 1 h13)
    (cut2_8_z_9s r 3 h7)
    (cut2_3_z_8s r 3 h11)

theorem seed26434 (r : Model) : Yes (asgn r) (seeds 26434) :=
  moveClause r 26434 (sparseMask 0x26702c202d4041304d804ea054705da05ec087308f60921094b096e0a490adf0b25318f319331ef326b326d327b329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_z_us r 4 1 h14)
    (cut1_8_z_9s r 4 h10)
    (cut1_3_z_8s r 4 h12)
    (cut1_4_z_us r 4 3 h15)
    (cut9_1_z_up r 1 4 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_3_z_up r 1 8 h20)
    (cut9_4_z_up r 1 3 h22)
    (cut8_1_9_up r 4 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_3_9_up r 8 h19)
    (cut8_4_9_up r 3 h21)
    (cut3_1_8_us r 4 h11)
    (cut3_9_8_us r 1 h7)
    (cut3_8_z_9s r 8 h6)
    (cut3_4_8_us r 3 h9)
    (cut4_1_z_us r 3 4 h16)
    (cut4_9_z_us r 3 1 h13)
    (cut4_8_z_9s r 3 h5)
    (cut4_3_z_8s r 3 h8)

theorem seed26435 (r : Model) : Yes (asgn r) (seeds 26435) :=
  moveClause r 26435 (sparseMask 0x3701a3029902c202d4041304d804ea07190790079e08f60961096e0a490af9314132733275327b329333ff361136133635) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7238 r) rfl
  let h6 := neg h (eq7221 r) rfl
  let h7 := neg h (eq7220 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_6_us r 1 h13)
    (cut1_8_6_9s r h5)
    (cut1_3_6_8s r h7)
    (cut1_6_z_us r 6 3 h15)
    (cut9_1_z_up r 1 6 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_3_z_up r 1 8 h20)
    (cut9_6_z_up r 1 3 h22)
    (cut8_1_9_up r 6 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_3_9_up r 8 h19)
    (cut8_6_9_up r 3 h21)
    (cut3_1_8_6s r h6)
    (cut3_9_8_us r 1 h10)
    (cut3_8_z_9s r 8 h9)
    (cut3_6_8_us r 3 h12)
    (cut6_1_z_us r 3 6 h16)
    (cut6_9_z_us r 3 1 h14)
    (cut6_8_z_9s r 3 h8)
    (cut6_3_z_8s r 3 h11)

theorem seed26436 (r : Model) : Yes (asgn r) (seeds 26436) :=
  moveClause r 26436 (sparseMask 0x4101a302af02c202d4041304d804ea07df084a085608ee08f60969096e0a490b03317f32773279327b329337133715373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_8_7_9s r h5)
    (cut1_3_7_8s r h7)
    (cut1_7_z_us r 7 3 h14)
    (cut9_1_z_up r 1 7 h17)
    (cut9_8_z_up r 1 9 h23)
    (cut9_3_z_up r 1 8 h19)
    (cut9_7_z_up r 1 3 h21)
    (cut8_1_9_up r 7 h16)
    (cut8_9_z_up r 9 1 h24)
    (cut8_3_9_up r 8 h18)
    (cut8_7_9_up r 3 h20)
    (cut3_1_8_7s r h6)
    (cut3_9_8_us r 1 h9)
    (cut3_8_z_9s r 8 h8)
    (cut3_7_8_us r 3 h11)
    (cut7_1_z_us r 3 7 h15)
    (cut7_9_z_us r 3 1 h13)
    (cut7_8_z_9p r 3 h22)
    (cut7_3_z_8s r 3 h10)

theorem seed26437 (r : Model) : Yes (asgn r) (seeds 26437) :=
  moveClause r 26437 (sparseMask 0x5f01a3041304d804ea08f6096e09910a490b153227327b327d3293381b381d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7482 r) rfl
  let h7 := neg h (eq7481 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h11)
    (cut1_8_10_9s r h5)
    (cut1_3_10_8s r h7)
    (cut1_10_z_us r 10 3 h12)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_3_z_up r 1 8 h14)
    (cut9_10_z_up r 1 3)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut3_1_8_10s r h6)
    (cut3_9_8_us r 1 h10)
    (cut3_8_z_9s r 8 h8)
    (cut3_10_8_us r 3 h9)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_8_z_up r 3 9)
    (cut10_3_z_up r 3 8)

theorem seed26438 (r : Model) : Yes (asgn r) (seeds 26438) :=
  moveClause r 26438 (sparseMask 0x22302c202d4033103d003e2051b05da05ec087308f60921092f096e0a490a5f0b3331973199319b319d31ef31f132df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h14)
    (cut1_8_z_9s r 2 h8)
    (cut1_4_z_8s r 2 h12)
    (cut1_2_z_us r 2 4 h15)
    (cut9_1_z_up r 1 2 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_4_z_up r 1 8 h22)
    (cut9_2_z_up r 1 4 h20)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_4_9_up r 8 h21)
    (cut8_2_9_up r 4 h19)
    (cut4_1_8_us r 2 h10)
    (cut4_9_8_us r 1 h6)
    (cut4_8_z_9s r 8 h5)
    (cut4_2_8_us r 4 h9)
    (cut2_1_z_us r 4 2 h16)
    (cut2_9_z_us r 4 1 h13)
    (cut2_8_z_9s r 4 h7)
    (cut2_4_z_8s r 4 h11)

theorem seed26439 (r : Model) : Yes (asgn r) (seeds 26439) :=
  moveClause r 26439 (sparseMask 0x24502c202d4043f04d804ea051b05da05ec087308f60921093d096e0a490ac30b413197319b31ef326b326d329332df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h14)
    (cut1_8_z_9s r 3 h10)
    (cut1_4_z_8s r 3 h12)
    (cut1_3_z_us r 3 4 h15)
    (cut9_1_z_up r 1 3 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_4_z_up r 1 8 h22)
    (cut9_3_z_up r 1 4 h20)
    (cut8_1_9_up r 3 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_4_9_up r 8 h21)
    (cut8_3_9_up r 4 h19)
    (cut4_1_8_us r 3 h11)
    (cut4_9_8_us r 1 h6)
    (cut4_8_z_9s r 8 h5)
    (cut4_3_8_us r 4 h8)
    (cut3_1_z_us r 4 3 h16)
    (cut3_9_z_us r 4 1 h13)
    (cut3_8_z_9s r 4 h7)
    (cut3_4_z_8s r 4 h9)

theorem seed26440 (r : Model) : Yes (asgn r) (seeds 26440) :=
  moveClause r 26440 (sparseMask 0x1eb02af02c202d4051b05da05ec07df084a0856087308ee08f60969096e0a490b63317f32db32dd32df32ef37173719373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_8_7_9s r h5)
    (cut1_4_7_8s r h7)
    (cut1_7_z_us r 7 4 h14)
    (cut9_1_z_up r 1 7 h17)
    (cut9_8_z_up r 1 9 h23)
    (cut9_4_z_up r 1 8 h19)
    (cut9_7_z_up r 1 4 h21)
    (cut8_1_9_up r 7 h16)
    (cut8_9_z_up r 9 1 h24)
    (cut8_4_9_up r 8 h18)
    (cut8_7_9_up r 4 h20)
    (cut4_1_8_7s r h6)
    (cut4_9_8_us r 1 h9)
    (cut4_8_z_9s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_1_z_us r 4 7 h15)
    (cut7_9_z_us r 4 1 h13)
    (cut7_8_z_9p r 4 h22)
    (cut7_4_z_8s r 4 h10)

theorem seed26441 (r : Model) : Yes (asgn r) (seeds 26441) :=
  moveClause r 26441 (sparseMask 0x1fd051b05da05ec087308f6096e09910a490b75322732df32e132ef381f382138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h11)
    (cut1_8_10_9s r h5)
    (cut1_4_10_8s r h7)
    (cut1_10_z_us r 10 4 h12)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_4_z_up r 1 8 h14)
    (cut9_10_z_up r 1 4)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_1_8_10s r h6)
    (cut4_9_8_us r 1 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed26442 (r : Model) : Yes (asgn r) (seeds 26442) :=
  moveClause r 26442 (sparseMask 0x5f01a3051b05da05ec08f6096e09910a490b75322732df32e132ef381f382138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h11)
    (cut1_8_10_9s r h5)
    (cut1_4_10_8s r h7)
    (cut1_10_z_us r 10 4 h12)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_4_z_up r 1 8 h14)
    (cut9_10_z_up r 1 4)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_1_8_10s r h6)
    (cut4_9_8_us r 1 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed26443 (r : Model) : Yes (asgn r) (seeds 26443) :=
  moveClause r 26443 (sparseMask 0x2c202d402f303d003e2061506c006d0087308f60921096e0a490a5f3103319f31a131a331a531ef322b322d336f3383357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6722 r) rfl
  let h9 := neg h (eq6721 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_8_z_9s r 2 h10)
    (cut1_5_z_8s r 2 h14)
    (cut1_2_z_5s r 2 h9)
    (cut9_1_z_up r 1 2 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut9_2_z_up r 1 5 h20)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_5_9_up r 8 h21)
    (cut8_2_9_up r 5 h19)
    (cut5_1_8_us r 2 h12)
    (cut5_9_8_us r 1 h7)
    (cut5_8_z_9s r 8 h6)
    (cut5_2_8_us r 5 h11)
    (cut2_1_5_us r 2 h8)
    (cut2_9_5_us r 1 h15)
    (cut2_8_5_9s r h5)
    (cut2_5_z_8s r 5 h13)

theorem seed26444 (r : Model) : Yes (asgn r) (seeds 26444) :=
  moveClause r 26444 (sparseMask 0x2c202d4040104d804ea061506c006d0087308f60921096e0a490ac330cf30d3319f31a331ef3239326f3271336f338335bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_8_z_9s r 3 h11)
    (cut1_5_z_8s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut9_1_z_up r 1 3 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_5_z_up r 1 8 h22)
    (cut9_3_z_up r 1 5 h20)
    (cut8_1_9_up r 3 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_5_9_up r 8 h21)
    (cut8_3_9_up r 5 h19)
    (cut5_1_8_us r 3 h12)
    (cut5_9_8_us r 1 h7)
    (cut5_8_z_9s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_9_5_us r 1 h10)
    (cut3_8_5_9s r h5)
    (cut3_5_z_8s r 5 h9)

theorem seed26445 (r : Model) : Yes (asgn r) (seeds 26445) :=
  moveClause r 26445 (sparseMask 0x5f01a3061506c006d008f6096e09710a49310b3227336f337333833823382538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 9 8 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_10_us r 1 h11)
    (cut1_8_10_9s r h5)
    (cut1_5_10_8s r h7)
    (cut1_10_z_5s r 10 h12)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_5_z_up r 1 8 h14)
    (cut9_10_z_up r 1 5)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_5_9_up r 8 h13)
    (cut8_10_9_up r 5)
    (cut5_1_8_10s r h6)
    (cut5_9_8_us r 1 h10)
    (cut5_8_z_9s r 8 h8)
    (cut5_10_8_us r 5 h9)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed26446 (r : Model) : Yes (asgn r) (seeds 26446) :=
  moveClause r 26446 (sparseMask 0x2c202d402f903d003e206f30790079e087308f60921096e0a490a5f314331a731a931ab31ad31ef323d323f33f133ff3681) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_8_z_9s r 2 h10)
    (cut1_6_z_8s r 2 h14)
    (cut1_2_z_6s r 2 h9)
    (cut9_1_z_up r 1 2 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut9_2_z_up r 1 6 h20)
    (cut8_1_9_up r 2 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_6_9_up r 8 h21)
    (cut8_2_9_up r 6 h19)
    (cut6_1_8_us r 2 h12)
    (cut6_9_8_us r 1 h7)
    (cut6_8_z_9s r 8 h6)
    (cut6_2_8_us r 6 h11)
    (cut2_1_6_us r 2 h8)
    (cut2_9_6_us r 1 h15)
    (cut2_8_6_9s r h5)
    (cut2_6_z_8s r 6 h13)

theorem seed26447 (r : Model) : Yes (asgn r) (seeds 26447) :=
  moveClause r 26447 (sparseMask 0x2c202d4050f05da05ec06f30790079e087308f60921096e0a490b253119311d31a731ab31ef32c132d732d933f133ff36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h16)
    (cut1_8_z_9s r 4 h11)
    (cut1_6_z_8s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut9_1_z_up r 1 4 h18)
    (cut9_8_z_up r 1 9 h23)
    (cut9_6_z_up r 1 8 h22)
    (cut9_4_z_up r 1 6 h20)
    (cut8_1_9_up r 4 h17)
    (cut8_9_z_up r 9 1 h24)
    (cut8_6_9_up r 8 h21)
    (cut8_4_9_up r 6 h19)
    (cut6_1_8_us r 4 h12)
    (cut6_9_8_us r 1 h7)
    (cut6_8_z_9s r 8 h6)
    (cut6_4_8_us r 6 h8)
    (cut4_1_6_us r 4 h14)
    (cut4_9_6_us r 1 h10)
    (cut4_8_6_9s r h5)
    (cut4_6_z_8s r 6 h9)

theorem seed26448 (r : Model) : Yes (asgn r) (seeds 26448) :=
  moveClause r 26448 (sparseMask 0x2c202d4040d04d804ea07bb084a0856087308ee08f609210968096e0a490ac33151315531af31b331ef32633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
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
  fiveTest r.q 1 9 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h14)
    (cut1_8_z_9s r 3 h9)
    (cut1_7_z_8s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut9_1_z_up r 1 3 h16)
    (cut9_8_z_up r 1 9 h22)
    (cut9_7_z_up r 1 8 h20)
    (cut9_3_z_up r 1 7 h18)
    (cut8_1_9_up r 3 h15)
    (cut8_9_z_up r 9 1 h24)
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut7_1_8_us r 3 h10)
    (cut7_9_8_up r 1 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h6)
    (cut3_1_7_us r 3 h12)
    (cut3_9_7_us r 1 h8)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h7)

theorem seed26449 (r : Model) : Yes (asgn r) (seeds 26449) :=
  moveClause r 26449 (sparseMask 0x2c202d4051505da05ec07bb084a0856087308ee08f609210968096e0a490b253159315d31af31b331ef32cf32db32dd37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h14)
    (cut1_8_z_9s r 4 h9)
    (cut1_7_z_8s r 4 h11)
    (cut1_4_z_7s r 4 h13)
    (cut9_1_z_up r 1 4 h16)
    (cut9_8_z_up r 1 9 h22)
    (cut9_7_z_up r 1 8 h20)
    (cut9_4_z_up r 1 7 h18)
    (cut8_1_9_up r 4 h15)
    (cut8_9_z_up r 9 1 h24)
    (cut8_7_9_up r 8 h19)
    (cut8_4_9_up r 7 h17)
    (cut7_1_8_us r 4 h10)
    (cut7_9_8_up r 1 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_4_8_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_9_7_us r 1 h8)
    (cut4_8_7_9s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed26450 (r : Model) : Yes (asgn r) (seeds 26450) :=
  moveClause r 26450 (sparseMask 0x2c202d4041f087308f60921096e097d0a490ac331c331ef31fb31ff327d32ad38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h12)
    (cut1_8_z_9s r 3 h10)
    (cut1_10_z_8s r 3 h11)
    (cut1_3_z_10s r 3 h9)
    (cut9_1_z_up r 1 3 h14)
    (cut9_8_z_up r 1 9 h15)
    (cut9_10_z_up r 1 8)
    (cut9_3_z_10p r 1)
    (cut8_1_9_up r 3 h13)
    (cut8_9_z_up r 9 1 h16)
    (cut8_10_9_up r 8)
    (cut8_3_9_10p r )
    (cut10_1_z_up r 8 3)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)
    (cut10_3_z_up r 8 10)
    (cut3_1_10_us r 3 h8)
    (cut3_9_10_us r 1 h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h7)

theorem seed26451 (r : Model) : Yes (asgn r) (seeds 26451) :=
  moveClause r 26451 (sparseMask 0x2c202d40527087308f60921096e097d0a490b2531c331ef3203320732e1330138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h12)
    (cut1_8_z_9s r 4 h10)
    (cut1_10_z_8s r 4 h11)
    (cut1_4_z_10s r 4 h9)
    (cut9_1_z_up r 1 4 h14)
    (cut9_8_z_up r 1 9 h15)
    (cut9_10_z_up r 1 8)
    (cut9_4_z_10p r 1)
    (cut8_1_9_up r 4 h13)
    (cut8_9_z_up r 9 1 h16)
    (cut8_10_9_up r 8)
    (cut8_4_9_10p r )
    (cut10_1_z_up r 8 4)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)
    (cut10_4_z_up r 8 10)
    (cut4_1_10_us r 4 h8)
    (cut4_9_10_us r 1 h6)
    (cut4_8_10_9s r h5)
    (cut4_10_z_8s r 10 h7)

theorem seed26452 (r : Model) : Yes (asgn r) (seeds 26452) :=
  moveClause r 26452 (sparseMask 0x1eb02c202d407c7087308f60966096e097d09cc0a49317f321b321f3725373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq7358 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := pos h (eq354 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 1 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h9)
    (cut1_8_7_9s r h5)
    (cut1_10_7_8s r h6)
    (cut1_7_z_10s r 7 h8)
    (cut9_1_z_up r 1 7 h11)
    (cut9_8_z_up r 1 9 h12)
    (cut9_10_z_up r 1 8)
    (cut9_7_z_10p r 1)
    (cut8_1_9_up r 7 h10)
    (cut8_9_z_up r 9 1 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_1_z_up r 8 7)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_1_10_us r 7 h7)
    (cut7_9_10_up r 1 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed26453 (r : Model) : Yes (asgn r) (seeds 26453) :=
  moveClause r 26453 (sparseMask 0x22302d4033103e205270921092f09810a490a5f0b3331f731f9320332053207320932f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 9 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h14)
    (cut1_10_z_9s r 2 h12)
    (cut1_4_z_10s r 2 h10)
    (cut1_2_z_us r 2 4 h15)
    (cut9_1_z_up r 1 2 h17)
    (cut9_10_z_up r 1 9)
    (cut9_4_z_10p r 1)
    (cut9_2_z_up r 1 4 h18)
    (cut10_1_z_up r 9 2)
    (cut10_9_z_up r 9 1)
    (cut10_4_z_up r 9 10)
    (cut10_2_z_up r 9 4)
    (cut4_1_10_us r 2 h8)
    (cut4_9_10_us r 1 h5)
    (cut4_10_z_9s r 10 h6)
    (cut4_2_10_us r 4 h7)
    (cut2_1_z_us r 4 2 h16)
    (cut2_9_z_us r 4 1 h13)
    (cut2_10_z_9s r 4 h11)
    (cut2_4_z_10s r 4 h9)

theorem seed26454 (r : Model) : Yes (asgn r) (seeds 26454) :=
  moveClause r 26454 (sparseMask 0x1eb02af02d4052707df08560969098109ca0a490b63317f32f132fb32fd3301373d37473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7370 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_7_us r 1 h12)
    (cut1_10_7_9s r h7)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h14)
    (cut9_1_z_up r 1 7 h16)
    (cut9_10_z_up r 1 9)
    (cut9_4_z_10p r 1)
    (cut9_7_z_up r 1 4 h17)
    (cut10_1_z_up r 9 7)
    (cut10_9_z_up r 9 1)
    (cut10_4_z_up r 9 10)
    (cut10_7_z_up r 9 4)
    (cut4_1_10_7s r h5)
    (cut4_9_10_us r 1 h8)
    (cut4_10_z_9s r 10 h11)
    (cut4_7_10_us r 4 h10)
    (cut7_1_z_us r 4 7 h15)
    (cut7_9_z_us r 4 1 h13)
    (cut7_10_z_9p r 4 h18)
    (cut7_4_z_10s r 4 h9)

theorem seed26455 (r : Model) : Yes (asgn r) (seeds 26455) :=
  moveClause r 26455 (sparseMask 0x1f102c302d4052705d8088f08f6096e09810a490b6b31bb32f132ff33013815381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq7478 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 9 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_9_8_us r 1 h11)
    (cut1_10_8_9s r h7)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h12)
    (cut9_1_z_up r 1 8 h14)
    (cut9_10_z_up r 1 9)
    (cut9_4_z_10p r 1)
    (cut9_8_z_up r 1 4 h16)
    (cut10_1_z_up r 9 8)
    (cut10_9_z_up r 9 1)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut4_1_10_8s r h5)
    (cut4_9_10_us r 1 h8)
    (cut4_10_z_9s r 10 h10)
    (cut4_8_10_us r 4 h9)
    (cut8_1_z_us r 4 8 h13)
    (cut8_9_z_up r 4 1 h17)
    (cut8_10_z_9p r 4)
    (cut8_4_z_10p r 4 h15)

theorem seed26456 (r : Model) : Yes (asgn r) (seeds 26456) :=
  moveClause r 26456 (sparseMask 0x2d402f303e20621092109810a490a5f310331f7320b320d320f3211322b322d3387339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6722 r) rfl
  let h9 := neg h (eq6721 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 9 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 2 1 h16)
    (cut1_10_z_9s r 2 h14)
    (cut1_5_z_10s r 2 h13)
    (cut1_2_z_5s r 2 h9)
    (cut9_1_z_up r 1 2 h17)
    (cut9_10_z_up r 1 9)
    (cut9_5_z_10p r 1)
    (cut9_2_z_up r 1 5 h18)
    (cut10_1_z_up r 9 2)
    (cut10_9_z_up r 9 1)
    (cut10_5_z_up r 9 10)
    (cut10_2_z_up r 9 5)
    (cut5_1_10_us r 2 h11)
    (cut5_9_10_us r 1 h6)
    (cut5_10_z_9s r 10 h7)
    (cut5_2_10_us r 5 h10)
    (cut2_1_5_us r 2 h8)
    (cut2_9_5_us r 1 h15)
    (cut2_10_5_9s r h5)
    (cut2_5_z_10s r 5 h12)

theorem seed26457 (r : Model) : Yes (asgn r) (seeds 26457) :=
  moveClause r 26457 (sparseMask 0x2d4040104ea0621092109810a490ac330cf30d331f7320b320f3239329f32a13387339b35c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h16)
    (cut1_10_z_9s r 3 h13)
    (cut1_5_z_10s r 3 h12)
    (cut1_3_z_5s r 3 h15)
    (cut9_1_z_up r 1 3 h17)
    (cut9_10_z_up r 1 9)
    (cut9_5_z_10p r 1)
    (cut9_3_z_up r 1 5 h18)
    (cut10_1_z_up r 9 3)
    (cut10_9_z_up r 9 1)
    (cut10_5_z_up r 9 10)
    (cut10_3_z_up r 9 5)
    (cut5_1_10_us r 3 h11)
    (cut5_9_10_us r 1 h6)
    (cut5_10_z_9s r 10 h7)
    (cut5_3_10_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_9_5_us r 1 h10)
    (cut3_10_5_9s r h5)
    (cut3_5_z_10s r 5 h9)

theorem seed26458 (r : Model) : Yes (asgn r) (seeds 26458) :=
  moveClause r 26458 (sparseMask 0x2d4051505ec07c709210966098109ca0a490b253159315d31f7321b321f32cf32fb32fd37d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 9 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 4 1 h14)
    (cut1_10_z_9s r 4 h11)
    (cut1_7_z_10s r 4 h10)
    (cut1_4_z_7s r 4 h13)
    (cut9_1_z_up r 1 4 h15)
    (cut9_10_z_up r 1 9)
    (cut9_7_z_10p r 1)
    (cut9_4_z_up r 1 7 h16)
    (cut10_1_z_up r 9 4)
    (cut10_9_z_up r 9 1)
    (cut10_7_z_up r 9 10)
    (cut10_4_z_up r 9 7)
    (cut7_1_10_us r 4 h9)
    (cut7_9_10_up r 1 h17)
    (cut7_10_z_9p r 10 h18)
    (cut7_4_10_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_9_7_us r 1 h8)
    (cut4_10_7_9s r h5)
    (cut4_7_z_10s r 7 h7)

theorem seed26459 (r : Model) : Yes (asgn r) (seeds 26459) :=
  moveClause r 26459 (sparseMask 0x2c002d4041304d604ea0879092109810a490ac3318f319331f73223327b32ab3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq630 r) rfl
  fiveTest r.q 1 9 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_z_us r 3 1 h12)
    (cut1_10_z_9s r 3 h9)
    (cut1_8_z_10s r 3 h8)
    (cut1_3_z_8s r 3 h11)
    (cut9_1_z_up r 1 3 h14)
    (cut9_10_z_up r 1 9)
    (cut9_8_z_10p r 1)
    (cut9_3_z_up r 1 8 h16)
    (cut10_1_z_up r 9 3)
    (cut10_9_z_up r 9 1)
    (cut10_8_z_up r 9 10)
    (cut10_3_z_up r 9 8)
    (cut8_1_10_up r 3 h13)
    (cut8_9_10_up r 1)
    (cut8_10_z_9p r 10)
    (cut8_3_10_up r 8 h15)
    (cut3_1_8_us r 3 h10)
    (cut3_9_8_us r 1 h7)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed26460 (r : Model) : Yes (asgn r) (seeds 26460) :=
  moveClause r 26460 (sparseMask 0x1eb02c002d407bb08480856087908ec096809810a49317f31af31b3373d3753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := pos h (eq353 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTest r.q 1 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_9_7_us r 1 h9)
    (cut1_10_7_9s r h6)
    (cut1_8_7_10s r h5)
    (cut1_7_z_8s r 7 h8)
    (cut9_1_z_up r 1 7 h11)
    (cut9_10_z_up r 1 9)
    (cut9_8_z_10p r 1)
    (cut9_7_z_up r 1 8 h13)
    (cut10_1_z_up r 9 7)
    (cut10_9_z_up r 9 1)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_1_10_up r 7 h10)
    (cut8_9_10_up r 1)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h12)
    (cut7_1_8_us r 7 h7)
    (cut7_9_8_up r 1 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)

theorem seed26461 (r : Model) : Yes (asgn r) (seeds 26461) :=
  moveClause r 26461 (sparseMask 0x250037029903a70719072f0985099d09c70a4d0a5d0a9730ad30b33147314b314f323d323f34c334c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7054 r) rfl
  let h6 := neg h (eq7053 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 10 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h10)
    (cut1_0_6_10s r h5)
    (cut1_2_6_us r 0 h8)
    (cut1_6_z_us r 6 2 h18)
    (cut10_1_z_up r 1 6)
    (cut10_0_z_up r 1 10)
    (cut10_2_z_up r 1 0)
    (cut10_6_z_up r 1 2)
    (cut0_1_10_6s r h6)
    (cut0_10_z_us r 10 1 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_6_10_us r 2 h11)
    (cut2_1_z_6s r 0 h7)
    (cut2_10_z_us r 0 1 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_6_z_us r 0 2 h17)
    (cut6_1_z_us r 2 6 h20)
    (cut6_10_z_us r 2 1 h14)
    (cut6_0_z_10s r 2 h9)
    (cut6_2_z_us r 2 0 h19)

theorem seed26462 (r : Model) : Yes (asgn r) (seeds 26462) :=
  moveClause r 26462 (sparseMask 0x25004102af03bd07df07f30985099d09cd0a4d0a5d0aa130ad30b331853189318d3251325334cf34d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7060 r) rfl
  let h6 := neg h (eq7059 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 10 0 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h10)
    (cut1_0_7_10s r h5)
    (cut1_2_7_us r 0 h8)
    (cut1_7_z_us r 7 2 h18)
    (cut10_1_z_up r 1 7)
    (cut10_0_z_up r 1 10)
    (cut10_2_z_up r 1 0)
    (cut10_7_z_up r 1 2)
    (cut0_1_10_7s r h6)
    (cut0_10_z_us r 10 1 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_7_10_us r 2 h11)
    (cut2_1_z_7s r 0 h7)
    (cut2_10_z_us r 0 1 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_7_z_us r 0 2 h17)
    (cut7_1_z_us r 2 7 h20)
    (cut7_10_z_us r 2 1 h14)
    (cut7_0_z_10s r 2 h9)
    (cut7_2_z_us r 2 0 h19)

theorem seed26463 (r : Model) : Yes (asgn r) (seeds 26463) :=
  moveClause r 26463 (sparseMask 0x25004b01a602c303d1088f08a10985099d09d00a4d0a5d0aa930ad30b331bf31c33267326934d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h9)
    (cut1_0_8_10s r h5)
    (cut1_2_8_us r 0 h8)
    (cut1_8_z_us r 8 2 h16)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_2_z_up r 1 0)
    (cut10_8_z_up r 1 2)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_8_10_us r 2 h10)
    (cut2_1_z_8s r 0 h7)
    (cut2_10_z_us r 0 1 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_8_z_us r 0 2 h15)
    (cut8_1_z_us r 2 8 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h17)

theorem seed26464 (r : Model) : Yes (asgn r) (seeds 26464) :=
  moveClause r 26464 (sparseMask 0x25005502d403e20921092f0985099d0a4d0a5d0aaf30ad30b331f331f7327f328134db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 1 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h9)
    (cut1_0_9_10s r h5)
    (cut1_2_9_us r 0 h8)
    (cut1_9_z_us r 9 2 h16)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_2_z_up r 1 0)
    (cut10_9_z_up r 1 2)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h10)
    (cut2_1_z_9s r 0 h7)
    (cut2_10_z_us r 0 1 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h15)
    (cut9_1_z_up r 2 9 h17)
    (cut9_10_z_up r 2 1)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h18)

theorem seed26465 (r : Model) : Yes (asgn r) (seeds 26465) :=
  moveClause r 26465 (sparseMask 0x25004102af04c507df0807098509a909cd0a4d0ac10b0330af30b53151315531853189318d34cf34d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7060 r) rfl
  let h6 := neg h (eq7059 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6640 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 1 10 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h8)
    (cut1_0_7_10s r h5)
    (cut1_3_7_us r 0 h11)
    (cut1_7_z_us r 7 3 h18)
    (cut10_1_z_up r 1 7)
    (cut10_0_z_up r 1 10)
    (cut10_3_z_up r 1 0)
    (cut10_7_z_up r 1 3)
    (cut0_1_10_7s r h6)
    (cut0_10_z_us r 10 1 h16)
    (cut0_3_10_us r 0 h13)
    (cut0_7_10_us r 3 h9)
    (cut3_1_z_7s r 0 h10)
    (cut3_10_z_us r 0 1 h15)
    (cut3_0_z_10s r 0 h12)
    (cut3_7_z_us r 0 3 h17)
    (cut7_1_z_us r 3 7 h20)
    (cut7_10_z_us r 3 1 h14)
    (cut7_0_z_10s r 3 h7)
    (cut7_3_z_us r 3 0 h19)

theorem seed26466 (r : Model) : Yes (asgn r) (seeds 26466) :=
  moveClause r 26466 (sparseMask 0x25004b01a602c304d9088f08b3098509a909d00a4d0ac10b0b30af30b5318f319331bf31c334d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h7)
    (cut1_0_8_10s r h5)
    (cut1_3_8_us r 0 h10)
    (cut1_8_z_us r 8 3 h16)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_3_z_up r 1 0)
    (cut10_8_z_up r 1 3)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_3_10_us r 0 h12)
    (cut0_8_10_us r 3 h8)
    (cut3_1_z_8s r 0 h9)
    (cut3_10_z_us r 0 1 h13)
    (cut3_0_z_10s r 0 h11)
    (cut3_8_z_us r 0 3 h15)
    (cut8_1_z_us r 3 8 h18)
    (cut8_10_z_up r 3 1 h20)
    (cut8_0_z_10p r 3 h19)
    (cut8_3_z_us r 3 0 h17)

theorem seed26467 (r : Model) : Yes (asgn r) (seeds 26467) :=
  moveClause r 26467 (sparseMask 0x25005502d404ea0921093d098509a90a4d0ac10b1130af30b531c731cb31f331f734db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 1 10 0 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h7)
    (cut1_0_9_10s r h5)
    (cut1_3_9_us r 0 h10)
    (cut1_9_z_us r 9 3 h16)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_3_z_up r 1 0)
    (cut10_9_z_up r 1 3)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_3_10_us r 0 h12)
    (cut0_9_10_us r 3 h8)
    (cut3_1_z_9s r 0 h9)
    (cut3_10_z_us r 0 1 h13)
    (cut3_0_z_10s r 0 h11)
    (cut3_9_z_us r 0 3 h15)
    (cut9_1_z_up r 3 9 h17)
    (cut9_10_z_up r 3 1)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h18)

theorem seed26468 (r : Model) : Yes (asgn r) (seeds 26468) :=
  moveClause r 26468 (sparseMask 0x25004b01a602c305db088f08c5098509b509d00a4d0b230b6b30cb30cd3197319b31bf31c334d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h7)
    (cut1_0_8_10s r h5)
    (cut1_4_8_us r 0 h10)
    (cut1_8_z_us r 8 4 h16)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_4_z_up r 1 0)
    (cut10_8_z_up r 1 4)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_8_10_us r 4 h8)
    (cut4_1_z_8s r 0 h9)
    (cut4_10_z_us r 0 1 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_8_z_us r 0 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_0_z_10p r 4 h19)
    (cut8_4_z_us r 4 0 h17)

theorem seed26469 (r : Model) : Yes (asgn r) (seeds 26469) :=
  moveClause r 26469 (sparseMask 0x25005502d405ec0921094b098509b50a4d0b230b7130cb30cd31cf31d331f331f734db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 1 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h7)
    (cut1_0_9_10s r h5)
    (cut1_4_9_us r 0 h10)
    (cut1_9_z_us r 9 4 h16)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_4_z_up r 1 0)
    (cut10_9_z_up r 1 4)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_9_10_us r 4 h8)
    (cut4_1_z_9s r 0 h9)
    (cut4_10_z_us r 0 1 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_9_z_us r 0 4 h15)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h18)

theorem seed26470 (r : Model) : Yes (asgn r) (seeds 26470) :=
  moveClause r 26470 (sparseMask 0x25004b01a602c306c1086508d5098509bf09d00a4d0b8130f73107310f319f31a331c3337134d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h8)
    (cut1_0_8_10s r h5)
    (cut1_5_8_us r 0 h10)
    (cut1_8_z_5s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_8_z_up r 1 5)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_5_10_us r 0 h12)
    (cut0_8_10_5s r h7)
    (cut5_1_z_8s r 0 h9)
    (cut5_10_z_us r 0 1 h14)
    (cut5_0_z_10s r 0 h11)
    (cut5_8_z_us r 0 5 h16)
    (cut8_1_z_us r 5 8 h18)
    (cut8_10_z_up r 5 1 h20)
    (cut8_0_z_10p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed26471 (r : Model) : Yes (asgn r) (seeds 26471) :=
  moveClause r 26471 (sparseMask 0x25005502d406d008fd0957098509bf0a4d0b8131013107310f31d731db31f7338534db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6894 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 10 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h8)
    (cut1_0_9_10s r h5)
    (cut1_5_9_us r 0 h10)
    (cut1_9_z_5s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_9_z_up r 1 5)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_5_10_us r 0 h12)
    (cut0_9_10_5s r h7)
    (cut5_1_z_9s r 0 h9)
    (cut5_10_z_us r 0 1 h14)
    (cut5_0_z_10s r 0 h11)
    (cut5_9_z_us r 0 5 h16)
    (cut9_1_z_up r 5 9 h17)
    (cut9_10_z_up r 5 1)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h18)

theorem seed26472 (r : Model) : Yes (asgn r) (seeds 26472) :=
  moveClause r 26472 (sparseMask 0x25004b01a602c30791086908e3098509c709d00a4d0bc731373147314f31a731ab31c333f334d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h8)
    (cut1_0_8_10s r h5)
    (cut1_6_8_us r 0 h10)
    (cut1_8_z_6s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_8_z_up r 1 6)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_6_10_us r 0 h12)
    (cut0_8_10_6s r h7)
    (cut6_1_z_8s r 0 h9)
    (cut6_10_z_us r 0 1 h14)
    (cut6_0_z_10s r 0 h11)
    (cut6_8_z_us r 0 6 h16)
    (cut8_1_z_us r 6 8 h18)
    (cut8_10_z_up r 6 1 h20)
    (cut8_0_z_10p r 6 h19)
    (cut8_6_z_us r 6 0 h17)

theorem seed26473 (r : Model) : Yes (asgn r) (seeds 26473) :=
  moveClause r 26473 (sparseMask 0x25005502d4079e09010961098509c70a4d0bc731413147314f31df31e331f7340134db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6956 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 10 0 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h8)
    (cut1_0_9_10s r h5)
    (cut1_6_9_us r 0 h10)
    (cut1_9_z_6s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_9_z_up r 1 6)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_6_10_us r 0 h12)
    (cut0_9_10_6s r h7)
    (cut6_1_z_9s r 0 h9)
    (cut6_10_z_us r 0 1 h14)
    (cut6_0_z_10s r 0 h11)
    (cut6_9_z_us r 0 6 h16)
    (cut9_1_z_up r 6 9 h17)
    (cut9_10_z_up r 6 1)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h18)

theorem seed26474 (r : Model) : Yes (asgn r) (seeds 26474) :=
  moveClause r 26474 (sparseMask 0x25004b01a602c3084b086d08ef098509cd09d00a4d0c0b31753185318d31af31b331c3345134d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7064 r) rfl
  let h6 := neg h (eq7063 r) rfl
  let h7 := neg h (eq6996 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h8)
    (cut1_0_8_10s r h5)
    (cut1_7_8_us r 0 h10)
    (cut1_8_z_7s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_8_z_up r 1 7)
    (cut0_1_10_8s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_7_10_us r 0 h12)
    (cut0_8_10_7s r h7)
    (cut7_1_z_8s r 0 h9)
    (cut7_10_z_us r 0 1 h14)
    (cut7_0_z_10s r 0 h11)
    (cut7_8_z_us r 0 7 h16)
    (cut8_1_z_us r 7 8 h18)
    (cut8_10_z_up r 7 1 h20)
    (cut8_0_z_10p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed26475 (r : Model) : Yes (asgn r) (seeds 26475) :=
  moveClause r 26475 (sparseMask 0x25005502d4085609050969098509cd0a4d0c0b317f3185318d31e731eb31f7345534db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 10 0 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h8)
    (cut1_0_9_10s r h5)
    (cut1_7_9_us r 0 h10)
    (cut1_9_z_7s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_9_z_up r 1 7)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h15)
    (cut0_7_10_us r 0 h12)
    (cut0_9_10_7s r h7)
    (cut7_1_z_9s r 0 h9)
    (cut7_10_z_us r 0 1 h14)
    (cut7_0_z_10s r 0 h11)
    (cut7_9_z_us r 0 7 h16)
    (cut9_1_z_up r 7 9 h17)
    (cut9_10_z_up r 7 1)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)

theorem seed26476 (r : Model) : Yes (asgn r) (seeds 26476) :=
  moveClause r 26476 (sparseMask 0x25005501a602c202d408f60909096e098509d00a4d0c4d31bb31bf31ef31f7348734db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq7023 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 0 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h8)
    (cut1_0_9_10s r h5)
    (cut1_8_9_us r 0 h9)
    (cut1_9_z_8s r 9 h11)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_8_z_up r 1 0)
    (cut10_9_z_up r 1 8)
    (cut0_1_10_9s r h6)
    (cut0_10_z_us r 10 1 h12)
    (cut0_8_10_us r 0 h10)
    (cut0_9_10_8s r h7)
    (cut8_1_z_9p r 0 h14)
    (cut8_10_z_up r 0 1 h18)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut9_1_z_up r 8 9 h15)
    (cut9_10_z_up r 8 1)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)

theorem seed26477 (r : Model) : Yes (asgn r) (seeds 26477) :=
  moveClause r 26477 (sparseMask 0x55009f01c002d4091309210985099d09d10a4d0c8d309f30a530ad30b331f73229389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq363 r) rfl
  fiveTestAlt r.q 1 10 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h8)
    (cut1_2_9_10s r h6)
    (cut1_0_9_us r 2 h11)
    (cut1_9_z_us r 9 0 h15)
    (cut10_1_z_up r 1 9)
    (cut10_2_z_up r 1 10)
    (cut10_0_z_up r 1 2)
    (cut10_9_z_up r 1 0)
    (cut2_1_10_9s r h5)
    (cut2_10_z_us r 10 1 h13)
    (cut2_0_10_us r 2 h9)
    (cut2_9_10_us r 0 h7)
    (cut0_1_z_9s r 2 h12)
    (cut0_10_z_us r 2 1 h14)
    (cut0_2_z_10s r 2 h10)
    (cut0_9_z_us r 2 0 h16)
    (cut9_1_z_up r 0 9 h18)
    (cut9_10_z_up r 0 1)
    (cut9_2_z_10p r 0)
    (cut9_0_z_up r 0 2 h17)

theorem seed26478 (r : Model) : Yes (asgn r) (seeds 26478) :=
  moveClause r 26478 (sparseMask 0x24502670311043f047d0547057f0991099d09a909b50a4d0a7d0ac30b4131fd32013205320932973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 10 2 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_2_z_10s r 3 h6)
    (cut1_4_z_us r 3 2 h16)
    (cut1_3_z_us r 3 4 h18)
    (cut10_1_z_up r 1 3)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_3_z_up r 1 4)
    (cut2_1_10_us r 3 h5)
    (cut2_10_z_us r 10 1 h13)
    (cut2_4_10_us r 2 h8)
    (cut2_3_10_us r 4 h10)
    (cut4_1_z_us r 2 3 h19)
    (cut4_10_z_us r 2 1 h11)
    (cut4_2_z_10s r 2 h7)
    (cut4_3_z_us r 2 4 h17)
    (cut3_1_z_us r 4 3 h20)
    (cut3_10_z_us r 4 1 h12)
    (cut3_2_z_10s r 4 h9)
    (cut3_4_z_us r 4 2 h15)

theorem seed26479 (r : Model) : Yes (asgn r) (seeds 26479) :=
  moveClause r 26479 (sparseMask 0x1df028103110599063d0685099d09b509bf0a4d0a7d0b4d30d730db310b32053209320d3211352f3531) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7108 r) rfl
  let h6 := neg h (eq7107 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 10 2 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_5_us r 1 h11)
    (cut1_2_5_10s r h6)
    (cut1_4_5_us r 2 h13)
    (cut1_5_z_us r 5 4 h18)
    (cut10_1_z_up r 1 5)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_5_z_up r 1 4)
    (cut2_1_10_5s r h5)
    (cut2_10_z_us r 10 1 h16)
    (cut2_4_10_us r 2 h10)
    (cut2_5_10_us r 4 h8)
    (cut4_1_z_5s r 2 h12)
    (cut4_10_z_us r 2 1 h15)
    (cut4_2_z_10s r 2 h9)
    (cut4_5_z_us r 2 4 h17)
    (cut5_1_z_us r 4 5 h20)
    (cut5_10_z_us r 4 1 h14)
    (cut5_2_z_10s r 4 h7)
    (cut5_4_z_us r 4 2 h19)

theorem seed26480 (r : Model) : Yes (asgn r) (seeds 26480) :=
  moveClause r 26480 (sparseMask 0x1e50299031105b10719075b099d09b509c70a4d0a7d0b593119311d314b32053209321532193639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 2 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h11)
    (cut1_2_6_10s r h6)
    (cut1_4_6_us r 2 h13)
    (cut1_6_z_us r 6 4 h18)
    (cut10_1_z_up r 1 6)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_6_z_up r 1 4)
    (cut2_1_10_6s r h5)
    (cut2_10_z_us r 10 1 h16)
    (cut2_4_10_us r 2 h10)
    (cut2_6_10_us r 4 h8)
    (cut4_1_z_6s r 2 h12)
    (cut4_10_z_us r 2 1 h15)
    (cut4_2_z_10s r 2 h9)
    (cut4_6_z_us r 2 4 h17)
    (cut6_1_z_us r 4 6 h20)
    (cut6_10_z_us r 4 1 h14)
    (cut6_2_z_10s r 4 h7)
    (cut6_4_z_us r 4 2 h19)

theorem seed26481 (r : Model) : Yes (asgn r) (seeds 26481) :=
  moveClause r 26481 (sparseMask 0x1eb02af031105c707df081b099d09b509cd0a4d0a7d0b633159315d318932053209321d3221373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 2 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_2_7_10s r h6)
    (cut1_4_7_us r 2 h13)
    (cut1_7_z_us r 7 4 h18)
    (cut10_1_z_up r 1 7)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_7_z_up r 1 4)
    (cut2_1_10_7s r h5)
    (cut2_10_z_us r 10 1 h16)
    (cut2_4_10_us r 2 h10)
    (cut2_7_10_us r 4 h8)
    (cut4_1_z_7s r 2 h12)
    (cut4_10_z_us r 2 1 h15)
    (cut4_2_z_10s r 2 h9)
    (cut4_7_z_us r 2 4 h17)
    (cut7_1_z_us r 4 7 h20)
    (cut7_10_z_us r 4 1 h14)
    (cut7_2_z_10s r 4 h7)
    (cut7_4_z_us r 4 2 h19)

theorem seed26482 (r : Model) : Yes (asgn r) (seeds 26482) :=
  moveClause r 26482 (sparseMask 0x1f102c3031103ce05db088f08c5099d09b509d00a4d0a7d0b6b3197319b31c332053209322538173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 2 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_2_8_10s r h6)
    (cut1_4_8_us r 2 h12)
    (cut1_8_z_us r 8 4 h16)
    (cut10_1_z_up r 1 8)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_8_z_up r 1 4)
    (cut2_1_10_8s r h5)
    (cut2_10_z_us r 10 1 h14)
    (cut2_4_10_us r 2 h9)
    (cut2_8_10_us r 4 h7)
    (cut4_1_z_8s r 2 h11)
    (cut4_10_z_us r 2 1 h13)
    (cut4_2_z_10s r 2 h8)
    (cut4_8_z_us r 2 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_2_z_10p r 4 h19)
    (cut8_4_z_us r 4 2 h17)

theorem seed26483 (r : Model) : Yes (asgn r) (seeds 26483) :=
  moveClause r 26483 (sparseMask 0x4b009f02c303ce05db088f08c5099d09b509d00a4d0a7d0b6b3197319b31c332053209322538173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_2_8_10s r h6)
    (cut1_4_8_us r 2 h12)
    (cut1_8_z_us r 8 4 h16)
    (cut10_1_z_up r 1 8)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_8_z_up r 1 4)
    (cut2_1_10_8s r h5)
    (cut2_10_z_us r 10 1 h14)
    (cut2_4_10_us r 2 h9)
    (cut2_8_10_us r 4 h7)
    (cut4_1_z_8s r 2 h11)
    (cut4_10_z_us r 2 1 h13)
    (cut4_2_z_10s r 2 h8)
    (cut4_8_z_us r 2 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_2_z_10p r 4 h19)
    (cut8_4_z_us r 4 2 h17)

theorem seed26484 (r : Model) : Yes (asgn r) (seeds 26484) :=
  moveClause r 26484 (sparseMask 0x281031104010497063d066d0991099d09bf0a4d0a8b0ac330cf30d3320d3211323b3297329935833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq514 r) rfl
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
  fiveTest r.q 1 10 2 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_2_z_10s r 3 h8)
    (cut1_5_z_us r 3 2 h18)
    (cut1_3_z_5s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_3_z_up r 1 5)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h15)
    (cut2_5_10_us r 2 h11)
    (cut2_3_10_5s r h6)
    (cut5_1_z_us r 2 3 h20)
    (cut5_10_z_us r 2 1 h14)
    (cut5_2_z_10s r 2 h10)
    (cut5_3_z_us r 2 5 h19)
    (cut3_1_5_us r 3 h12)
    (cut3_10_5_us r 1 h9)
    (cut3_2_5_10s r h5)
    (cut3_5_z_us r 5 2 h17)

theorem seed26485 (r : Model) : Yes (asgn r) (seeds 26485) :=
  moveClause r 26485 (sparseMask 0x281031105090599063d06850991099d09bf0a4d0a8b0b2530d730db320d32113297329932b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq646 r) rfl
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
  fiveTest r.q 1 10 2 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_2_z_10s r 4 h9)
    (cut1_5_z_us r 4 2 h18)
    (cut1_4_z_5s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_4_z_up r 1 5)
    (cut2_1_10_us r 4 h8)
    (cut2_10_z_us r 10 1 h15)
    (cut2_5_10_us r 2 h11)
    (cut2_4_10_5s r h6)
    (cut5_1_z_us r 2 4 h20)
    (cut5_10_z_us r 2 1 h14)
    (cut5_2_z_10s r 2 h10)
    (cut5_4_z_us r 2 5 h19)
    (cut4_1_5_us r 4 h12)
    (cut4_10_5_us r 1 h7)
    (cut4_2_5_10s r h5)
    (cut4_5_z_us r 5 2 h17)

theorem seed26486 (r : Model) : Yes (asgn r) (seeds 26486) :=
  moveClause r 26486 (sparseMask 0x1e502990311069b06e7076f099d09bf09c70a4d0a8b30e331213125314b320d32113219358b3639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq7153 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 2 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h11)
    (cut1_2_6_10s r h6)
    (cut1_5_6_us r 2 h13)
    (cut1_6_z_5s r 6 h14)
    (cut10_1_z_up r 1 6)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_6_z_up r 1 5)
    (cut2_1_10_6s r h5)
    (cut2_10_z_us r 10 1 h17)
    (cut2_5_10_us r 2 h10)
    (cut2_6_10_5s r h7)
    (cut5_1_z_6s r 2 h12)
    (cut5_10_z_us r 2 1 h16)
    (cut5_2_z_10s r 2 h9)
    (cut5_6_z_us r 2 5 h18)
    (cut6_1_z_us r 5 6 h20)
    (cut6_10_z_us r 5 1 h15)
    (cut6_2_z_10s r 5 h8)
    (cut6_5_z_us r 5 2 h19)

theorem seed26487 (r : Model) : Yes (asgn r) (seeds 26487) :=
  moveClause r 26487 (sparseMask 0x2990311040704af071907450991099d09c70a4d0a970ac33111311532153219324f3297329936853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq517 r) rfl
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
  fiveTest r.q 1 10 2 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_2_z_10s r 3 h8)
    (cut1_6_z_us r 3 2 h18)
    (cut1_3_z_6s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_3_z_up r 1 6)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h15)
    (cut2_6_10_us r 2 h11)
    (cut2_3_10_6s r h6)
    (cut6_1_z_us r 2 3 h20)
    (cut6_10_z_us r 2 1 h14)
    (cut6_2_z_10s r 2 h10)
    (cut6_3_z_us r 2 6 h19)
    (cut3_1_6_us r 3 h12)
    (cut3_10_6_us r 1 h9)
    (cut3_2_6_10s r h5)
    (cut3_6_z_us r 6 2 h17)

theorem seed26488 (r : Model) : Yes (asgn r) (seeds 26488) :=
  moveClause r 26488 (sparseMask 0x2990311050f05b10719075b0991099d09c70a4d0a970b253119311d321532193297329932c33689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 2 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_2_z_10s r 4 h9)
    (cut1_6_z_us r 4 2 h18)
    (cut1_4_z_6s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_4_z_up r 1 6)
    (cut2_1_10_us r 4 h8)
    (cut2_10_z_us r 10 1 h15)
    (cut2_6_10_us r 2 h11)
    (cut2_4_10_6s r h6)
    (cut6_1_z_us r 2 4 h20)
    (cut6_10_z_us r 2 1 h14)
    (cut6_2_z_10s r 2 h10)
    (cut6_4_z_us r 2 6 h19)
    (cut4_1_6_us r 4 h12)
    (cut4_10_6_us r 1 h7)
    (cut4_2_6_10s r h5)
    (cut4_6_z_us r 6 2 h17)

theorem seed26489 (r : Model) : Yes (asgn r) (seeds 26489) :=
  moveClause r 26489 (sparseMask 0x1df029903110609069b076f099d09c70a4d0a9730e3310b3121312532153219334d352f3531368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7108 r) rfl
  let h8 := neg h (eq7107 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 2 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h14)
    (cut1_2_5_10s r h8)
    (cut1_6_5_us r 2 h15)
    (cut1_5_z_6s r 5 h13)
    (cut10_1_z_up r 1 5)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_5_z_up r 1 6)
    (cut2_1_10_5s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut2_6_10_us r 2 h11)
    (cut2_5_10_6s r h6)
    (cut6_1_z_us r 2 5 h20)
    (cut6_10_z_us r 2 1 h16)
    (cut6_2_z_10s r 2 h10)
    (cut6_5_z_us r 2 6 h19)
    (cut5_1_6_us r 5 h12)
    (cut5_10_6_us r 1 h9)
    (cut5_2_6_10s r h5)
    (cut5_6_z_us r 6 2 h18)

theorem seed26490 (r : Model) : Yes (asgn r) (seeds 26490) :=
  moveClause r 26490 (sparseMask 0x2af0311051505c707df081b0991099d09cd0a4d0aa10b253159315d321d32213297329932d137833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 2 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_2_z_10s r 4 h9)
    (cut1_7_z_us r 4 2 h18)
    (cut1_4_z_7s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_4_z_up r 1 7)
    (cut2_1_10_us r 4 h8)
    (cut2_10_z_us r 10 1 h15)
    (cut2_7_10_us r 2 h11)
    (cut2_4_10_7s r h6)
    (cut7_1_z_us r 2 4 h20)
    (cut7_10_z_us r 2 1 h14)
    (cut7_2_z_10s r 2 h10)
    (cut7_4_z_us r 2 7 h19)
    (cut4_1_7_us r 4 h12)
    (cut4_10_7_us r 1 h7)
    (cut4_2_7_10s r h5)
    (cut4_7_z_us r 7 2 h17)

theorem seed26491 (r : Model) : Yes (asgn r) (seeds 26491) :=
  moveClause r 26491 (sparseMask 0x1df02af0311060f06af082d099d09cd0a4d0aa130ed310b31613165321d3221335f352f353137873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7108 r) rfl
  let h8 := neg h (eq7107 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h14)
    (cut1_2_5_10s r h8)
    (cut1_7_5_us r 2 h15)
    (cut1_5_z_7s r 5 h13)
    (cut10_1_z_up r 1 5)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_5_z_up r 1 7)
    (cut2_1_10_5s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut2_7_10_us r 2 h11)
    (cut2_5_10_7s r h6)
    (cut7_1_z_us r 2 5 h20)
    (cut7_10_z_us r 2 1 h16)
    (cut7_2_z_10s r 2 h10)
    (cut7_5_z_us r 2 7 h19)
    (cut5_1_7_us r 5 h12)
    (cut5_10_7_us r 1 h9)
    (cut5_2_7_10s r h5)
    (cut5_7_z_us r 7 2 h18)

theorem seed26492 (r : Model) : Yes (asgn r) (seeds 26492) :=
  moveClause r 26492 (sparseMask 0x1e502af031106ed0781083d099d09cd0a4d0aa1312d314b3169316d321d322133e73639363b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7241 r) rfl
  let h8 := neg h (eq7240 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 2 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h14)
    (cut1_2_6_10s r h8)
    (cut1_7_6_us r 2 h15)
    (cut1_6_z_7s r 6 h13)
    (cut10_1_z_up r 1 6)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_6_z_up r 1 7)
    (cut2_1_10_6s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut2_7_10_us r 2 h11)
    (cut2_6_10_7s r h6)
    (cut7_1_z_us r 2 6 h20)
    (cut7_10_z_us r 2 1 h16)
    (cut7_2_z_10s r 2 h10)
    (cut7_6_z_us r 2 7 h19)
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut6_2_7_10s r h5)
    (cut6_7_z_us r 7 2 h18)

theorem seed26493 (r : Model) : Yes (asgn r) (seeds 26493) :=
  moveClause r 26493 (sparseMask 0x2d40311052105ec0921094b0991099d0a4d0aaf0b2531cf31d332293297329932f138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 2 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_2_z_10s r 4 h9)
    (cut1_9_z_us r 4 2 h16)
    (cut1_4_z_9s r 4 h12)
    (cut10_1_z_up r 1 4)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut10_4_z_up r 1 9)
    (cut2_1_10_us r 4 h8)
    (cut2_10_z_us r 10 1 h13)
    (cut2_9_10_us r 2 h10)
    (cut2_4_10_9s r h6)
    (cut9_1_z_up r 2 4 h17)
    (cut9_10_z_up r 2 1)
    (cut9_2_z_10p r 2)
    (cut9_4_z_up r 2 9 h18)
    (cut4_1_9_us r 4 h11)
    (cut4_10_9_us r 1 h7)
    (cut4_2_9_10s r h5)
    (cut4_9_z_us r 9 2 h15)

theorem seed26494 (r : Model) : Yes (asgn r) (seeds 26494) :=
  moveClause r 26494 (sparseMask 0x41009f02d403b807c108560969099d09ca0a4d0aaf317f318931e731eb3229373f374138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7372 r) rfl
  let h7 := neg h (eq7371 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 1 10 2 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_2_7_10s r h7)
    (cut1_9_7_us r 2 h12)
    (cut1_7_z_9s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut10_7_z_up r 1 9)
    (cut2_1_10_7s r h6)
    (cut2_10_z_us r 10 1 h13)
    (cut2_9_10_us r 2 h8)
    (cut2_7_10_9s r h5)
    (cut9_1_z_up r 2 7 h15)
    (cut9_10_z_up r 2 1)
    (cut9_2_z_10p r 2)
    (cut9_7_z_up r 2 9 h17)
    (cut7_1_9_us r 7 h9)
    (cut7_10_9_up r 1 h18)
    (cut7_2_9_10p r h16)
    (cut7_9_z_us r 9 2 h14)

theorem seed26495 (r : Model) : Yes (asgn r) (seeds 26495) :=
  moveClause r 26495 (sparseMask 0x4b009f02c202d4087308f6096e099d0a4d0aaf31bb31c331ef32293817381938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7480 r) rfl
  let h7 := neg h (eq7479 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 10 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_2_8_10s r h7)
    (cut1_9_8_us r 2 h11)
    (cut1_8_z_9s r 8 h9)
    (cut10_1_z_up r 1 8)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut10_8_z_up r 1 9)
    (cut2_1_10_8s r h6)
    (cut2_10_z_us r 10 1 h12)
    (cut2_9_10_us r 2 h8)
    (cut2_8_10_9s r h5)
    (cut9_1_z_up r 2 8 h14)
    (cut9_10_z_up r 2 1)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut8_1_9_up r 8 h13)
    (cut8_10_9_up r 1)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)

theorem seed26496 (r : Model) : Yes (asgn r) (seeds 26496) :=
  moveClause r 26496 (sparseMask 0x4b00d902c303d104d6088f08a1099d09a909d00a4d0aa90ad131c331fd32013267326932ab381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 3 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_3_8_10s r h6)
    (cut1_2_8_us r 3 h9)
    (cut1_8_z_us r 8 2 h16)
    (cut10_1_z_up r 1 8)
    (cut10_3_z_up r 1 10)
    (cut10_2_z_up r 1 3)
    (cut10_8_z_up r 1 2)
    (cut3_1_10_8s r h5)
    (cut3_10_z_us r 10 1 h13)
    (cut3_2_10_us r 3 h10)
    (cut3_8_10_us r 2 h7)
    (cut2_1_z_8s r 3 h8)
    (cut2_10_z_us r 3 1 h14)
    (cut2_3_z_10s r 3 h11)
    (cut2_8_z_us r 3 2 h15)
    (cut8_1_z_us r 2 8 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut8_3_z_10p r 2 h19)
    (cut8_2_z_us r 2 3 h17)

theorem seed26497 (r : Model) : Yes (asgn r) (seeds 26497) :=
  moveClause r 26497 (sparseMask 0x5500d902d403e20921092f099d09a90a4d0aaf0ad131f731fd3201327f328132ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 1 10 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_3_9_10s r h6)
    (cut1_2_9_us r 3 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut10_1_z_up r 1 9)
    (cut10_3_z_up r 1 10)
    (cut10_2_z_up r 1 3)
    (cut10_9_z_up r 1 2)
    (cut3_1_10_9s r h5)
    (cut3_10_z_us r 10 1 h13)
    (cut3_2_10_us r 3 h10)
    (cut3_9_10_us r 2 h7)
    (cut2_1_z_9s r 3 h8)
    (cut2_10_z_us r 3 1 h14)
    (cut2_3_z_10s r 3 h11)
    (cut2_9_z_us r 3 2 h15)
    (cut9_1_z_up r 2 9 h17)
    (cut9_10_z_up r 2 1)
    (cut9_3_z_10p r 2)
    (cut9_2_z_up r 2 3 h18)

theorem seed26498 (r : Model) : Yes (asgn r) (seeds 26498) :=
  moveClause r 26498 (sparseMask 0x1df0281041f0599063d068509a909b509bf0a4d0adf0b4d30d730db310b329b329d329f32a135333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 10 3 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_5_us r 1 h11)
    (cut1_3_5_10s r h6)
    (cut1_4_5_us r 3 h13)
    (cut1_5_z_us r 5 4 h18)
    (cut10_1_z_up r 1 5)
    (cut10_3_z_up r 1 10)
    (cut10_4_z_up r 1 3)
    (cut10_5_z_up r 1 4)
    (cut3_1_10_5s r h5)
    (cut3_10_z_us r 10 1 h16)
    (cut3_4_10_us r 3 h10)
    (cut3_5_10_us r 4 h8)
    (cut4_1_z_5s r 3 h12)
    (cut4_10_z_us r 3 1 h15)
    (cut4_3_z_10s r 3 h9)
    (cut4_5_z_us r 3 4 h17)
    (cut5_1_z_us r 4 5 h20)
    (cut5_10_z_us r 4 1 h14)
    (cut5_3_z_10s r 4 h7)
    (cut5_4_z_us r 4 3 h19)

theorem seed26499 (r : Model) : Yes (asgn r) (seeds 26499) :=
  moveClause r 26499 (sparseMask 0x1f102c3041f04d605db088f08c509a909b509d00a4d0adf0b6b3197319b31c3329b329d32ab381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTest r.q 1 10 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_3_8_10s r h6)
    (cut1_4_8_us r 3 h12)
    (cut1_8_z_us r 8 4 h16)
    (cut10_1_z_up r 1 8)
    (cut10_3_z_up r 1 10)
    (cut10_4_z_up r 1 3)
    (cut10_8_z_up r 1 4)
    (cut3_1_10_8s r h5)
    (cut3_10_z_us r 10 1 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_8_10_us r 4 h7)
    (cut4_1_z_8s r 3 h11)
    (cut4_10_z_us r 3 1 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h17)

theorem seed26500 (r : Model) : Yes (asgn r) (seeds 26500) :=
  moveClause r 26500 (sparseMask 0x4b00d902c304d605db088f08c509a909b509d00a4d0adf0b6b3197319b31c3329b329d32ab381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAlt r.q 1 10 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_3_8_10s r h6)
    (cut1_4_8_us r 3 h12)
    (cut1_8_z_us r 8 4 h16)
    (cut10_1_z_up r 1 8)
    (cut10_3_z_up r 1 10)
    (cut10_4_z_up r 1 3)
    (cut10_8_z_up r 1 4)
    (cut3_1_10_8s r h5)
    (cut3_10_z_us r 10 1 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_8_10_us r 4 h7)
    (cut4_1_z_8s r 3 h11)
    (cut4_10_z_us r 3 1 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_1_z_us r 4 8 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h17)

theorem seed26501 (r : Model) : Yes (asgn r) (seeds 26501) :=
  moveClause r 26501 (sparseMask 0x5500d902d405ec0921094b09a909b50a4d0adf0b7131cf31d331f7329b329d32ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 1 10 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_3_9_10s r h6)
    (cut1_4_9_us r 3 h12)
    (cut1_9_z_us r 9 4 h16)
    (cut10_1_z_up r 1 9)
    (cut10_3_z_up r 1 10)
    (cut10_4_z_up r 1 3)
    (cut10_9_z_up r 1 4)
    (cut3_1_10_9s r h5)
    (cut3_10_z_us r 10 1 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_9_10_us r 4 h7)
    (cut4_1_z_9s r 3 h11)
    (cut4_10_z_us r 3 1 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h18)

theorem seed26502 (r : Model) : Yes (asgn r) (seeds 26502) :=
  moveClause r 26502 (sparseMask 0x28102f3038f041f063d0655099109a909bf0a4d0a5f0aed310d31fb31ff322b322d329f32a135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 10 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_3_z_10s r 2 h12)
    (cut1_5_z_us r 2 3 h18)
    (cut1_2_z_5s r 2 h10)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_2_z_up r 1 5)
    (cut3_1_10_us r 2 h11)
    (cut3_10_z_us r 10 1 h15)
    (cut3_5_10_us r 3 h8)
    (cut3_2_10_5s r h5)
    (cut5_1_z_us r 3 2 h20)
    (cut5_10_z_us r 3 1 h14)
    (cut5_3_z_10s r 3 h7)
    (cut5_2_z_us r 3 5 h19)
    (cut2_1_5_us r 2 h9)
    (cut2_10_5_us r 1 h13)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h17)

theorem seed26503 (r : Model) : Yes (asgn r) (seeds 26503) :=
  moveClause r 26503 (sparseMask 0x1e50299041f069b06e7076f09a909bf09c70a4d0aed30e331213125314b329f32a132a535c7363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq7183 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h11)
    (cut1_3_6_10s r h6)
    (cut1_5_6_us r 3 h13)
    (cut1_6_z_5s r 6 h14)
    (cut10_1_z_up r 1 6)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_6_z_up r 1 5)
    (cut3_1_10_6s r h5)
    (cut3_10_z_us r 10 1 h17)
    (cut3_5_10_us r 3 h10)
    (cut3_6_10_5s r h7)
    (cut5_1_z_6s r 3 h12)
    (cut5_10_z_us r 3 1 h16)
    (cut5_3_z_10s r 3 h9)
    (cut5_6_z_us r 3 5 h18)
    (cut6_1_z_us r 5 6 h20)
    (cut6_10_z_us r 5 1 h15)
    (cut6_3_z_10s r 5 h8)
    (cut6_5_z_us r 5 3 h19)

theorem seed26504 (r : Model) : Yes (asgn r) (seeds 26504) :=
  moveClause r 26504 (sparseMask 0x1eb02af041f06af07b1082d09a909bf09cd0a4d0aed30ed316131653189329f32a132a935c937433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq7184 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_3_7_10s r h6)
    (cut1_5_7_us r 3 h13)
    (cut1_7_z_5s r 7 h14)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_7_z_up r 1 5)
    (cut3_1_10_7s r h5)
    (cut3_10_z_us r 10 1 h17)
    (cut3_5_10_us r 3 h10)
    (cut3_7_10_5s r h7)
    (cut5_1_z_7s r 3 h12)
    (cut5_10_z_us r 3 1 h16)
    (cut5_3_z_10s r 3 h9)
    (cut5_7_z_us r 3 5 h18)
    (cut7_1_z_us r 5 7 h20)
    (cut7_10_z_us r 5 1 h15)
    (cut7_3_z_10s r 5 h8)
    (cut7_5_z_us r 5 3 h19)

theorem seed26505 (r : Model) : Yes (asgn r) (seeds 26505) :=
  moveClause r 26505 (sparseMask 0x1f102c3041f04d606c1086508d509a909bf09d00a4d0aed30f7319f31a331c3329f32a135cb381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq7185 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_3_8_10s r h6)
    (cut1_5_8_us r 3 h12)
    (cut1_8_z_5s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_8_z_up r 1 5)
    (cut3_1_10_8s r h5)
    (cut3_10_z_us r 10 1 h15)
    (cut3_5_10_us r 3 h9)
    (cut3_8_10_5s r h7)
    (cut5_1_z_8s r 3 h11)
    (cut5_10_z_us r 3 1 h14)
    (cut5_3_z_10s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_1_z_us r 5 8 h18)
    (cut8_10_z_up r 5 1 h20)
    (cut8_3_z_10p r 5 h19)
    (cut8_5_z_us r 5 3 h17)

theorem seed26506 (r : Model) : Yes (asgn r) (seeds 26506) :=
  moveClause r 26506 (sparseMask 0x5500d902d406d008fd095709a909bf0a4d0aed310131d731db31f7329f32a135cd38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7186 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 1 10 3 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_3_9_10s r h6)
    (cut1_5_9_us r 3 h12)
    (cut1_9_z_5s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_9_z_up r 1 5)
    (cut3_1_10_9s r h5)
    (cut3_10_z_us r 10 1 h15)
    (cut3_5_10_us r 3 h9)
    (cut3_9_10_5s r h7)
    (cut5_1_z_9s r 3 h11)
    (cut5_10_z_us r 3 1 h14)
    (cut5_3_z_10s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_1_z_up r 5 9 h17)
    (cut9_10_z_up r 5 1)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h18)

theorem seed26507 (r : Model) : Yes (asgn r) (seeds 26507) :=
  moveClause r 26507 (sparseMask 0x1e502af041f06ed0781083d09a909cd0a4d0b03312d314b3169316d32a732a933e7363d363f37bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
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
  fiveTest r.q 1 10 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h14)
    (cut1_3_6_10s r h8)
    (cut1_7_6_us r 3 h15)
    (cut1_6_z_7s r 6 h13)
    (cut10_1_z_up r 1 6)
    (cut10_3_z_up r 1 10)
    (cut10_7_z_up r 1 3)
    (cut10_6_z_up r 1 7)
    (cut3_1_10_6s r h7)
    (cut3_10_z_us r 10 1 h17)
    (cut3_7_10_us r 3 h11)
    (cut3_6_10_7s r h6)
    (cut7_1_z_us r 3 6 h20)
    (cut7_10_z_us r 3 1 h16)
    (cut7_3_z_10s r 3 h10)
    (cut7_6_z_us r 3 7 h19)
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut6_3_7_10s r h5)
    (cut6_7_z_us r 7 3 h18)

theorem seed26508 (r : Model) : Yes (asgn r) (seeds 26508) :=
  moveClause r 26508 (sparseMask 0x1eb02c3041f04c204d607bb084b08ef09a909cc09d00a4d0b0b3175318931af31b332ab374337453873) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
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
  fiveTest r.q 1 10 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_3_7_10s r h7)
    (cut1_8_7_us r 3 h12)
    (cut1_7_z_8s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut10_8_z_up r 1 3)
    (cut10_7_z_up r 1 8)
    (cut3_1_10_7s r h6)
    (cut3_10_z_us r 10 1 h13)
    (cut3_8_10_us r 3 h8)
    (cut3_7_10_8s r h5)
    (cut8_1_z_us r 3 7 h16)
    (cut8_10_z_up r 3 1 h20)
    (cut8_3_z_10p r 3 h18)
    (cut8_7_z_us r 3 8 h15)
    (cut7_1_8_us r 7 h9)
    (cut7_10_8_up r 1 h19)
    (cut7_3_8_10p r h17)
    (cut7_8_z_us r 8 3 h14)

theorem seed26509 (r : Model) : Yes (asgn r) (seeds 26509) :=
  moveClause r 26509 (sparseMask 0x2d4030b03e2041f0921092f099109a90a4d0a5f0b1131f931fb31ff327f328132ad38b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 10 3 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_3_z_10s r 2 h11)
    (cut1_9_z_us r 2 3 h16)
    (cut1_2_z_9s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_2_z_up r 1 9)
    (cut3_1_10_us r 2 h10)
    (cut3_10_z_us r 10 1 h13)
    (cut3_9_10_us r 3 h7)
    (cut3_2_10_9s r h5)
    (cut9_1_z_up r 3 2 h17)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_2_z_up r 3 9 h18)
    (cut2_1_9_us r 2 h8)
    (cut2_10_9_us r 1 h12)
    (cut2_3_9_10s r h6)
    (cut2_9_z_us r 9 3 h15)

theorem seed26510 (r : Model) : Yes (asgn r) (seeds 26510) :=
  moveClause r 26510 (sparseMask 0x2d4041f052105ec0921094b099109a90a4d0b110b2531cf31d331fb31ff32ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_3_z_10s r 4 h10)
    (cut1_9_z_us r 4 3 h16)
    (cut1_4_z_9s r 4 h12)
    (cut10_1_z_up r 1 4)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_4_z_up r 1 9)
    (cut3_1_10_us r 4 h9)
    (cut3_10_z_us r 10 1 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_4_10_9s r h6)
    (cut9_1_z_up r 3 4 h17)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h18)
    (cut4_1_9_us r 4 h11)
    (cut4_10_9_us r 1 h7)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed26511 (r : Model) : Yes (asgn r) (seeds 26511) :=
  moveClause r 26511 (sparseMask 0x1df02d4041f061b06d0095709a90a4d0b113101310b31d731db32ad33873533353538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7110 r) rfl
  let h8 := neg h (eq7109 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 10 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_3_5_10s r h8)
    (cut1_9_5_us r 3 h14)
    (cut1_5_z_9s r 5 h12)
    (cut10_1_z_up r 1 5)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_5_z_up r 1 9)
    (cut3_1_10_5s r h7)
    (cut3_10_z_us r 10 1 h15)
    (cut3_9_10_us r 3 h10)
    (cut3_5_10_9s r h6)
    (cut9_1_z_up r 3 5 h17)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h18)
    (cut5_1_9_us r 5 h11)
    (cut5_10_9_us r 1 h9)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)

theorem seed26512 (r : Model) : Yes (asgn r) (seeds 26512) :=
  moveClause r 26512 (sparseMask 0x1e502d4041f06f9079e096109a90a4d0b113141314b31df31e332ad3403363d363f38d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7243 r) rfl
  let h8 := neg h (eq7242 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 10 3 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_3_6_10s r h8)
    (cut1_9_6_us r 3 h14)
    (cut1_6_z_9s r 6 h12)
    (cut10_1_z_up r 1 6)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_6_z_up r 1 9)
    (cut3_1_10_6s r h7)
    (cut3_10_z_us r 10 1 h15)
    (cut3_9_10_us r 3 h10)
    (cut3_6_10_9s r h6)
    (cut9_1_z_up r 3 6 h17)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h18)
    (cut6_1_9_us r 6 h11)
    (cut6_10_9_us r 1 h9)
    (cut6_3_9_10s r h5)
    (cut6_9_z_us r 9 3 h16)

theorem seed26513 (r : Model) : Yes (asgn r) (seeds 26513) :=
  moveClause r 26513 (sparseMask 0x1eb02d4041f04c007c10856096909a909ca0a4d0b11317f318931e731eb32ad3743374538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_3_7_10s r h7)
    (cut1_9_7_us r 3 h12)
    (cut1_7_z_9s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_7_z_up r 1 9)
    (cut3_1_10_7s r h6)
    (cut3_10_z_us r 10 1 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_7_10_9s r h5)
    (cut9_1_z_up r 3 7 h15)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut7_1_9_us r 7 h9)
    (cut7_10_9_up r 1 h18)
    (cut7_3_9_10p r h16)
    (cut7_9_z_us r 9 3 h14)

theorem seed26514 (r : Model) : Yes (asgn r) (seeds 26514) :=
  moveClause r 26514 (sparseMask 0x55011302d403e20921092f099d09b50a4d0aaf0b3331f732053209327f3281330138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq139 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 1 10 4 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_4_9_10s r h6)
    (cut1_2_9_us r 4 h9)
    (cut1_9_z_us r 9 2 h16)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_2_z_up r 1 4)
    (cut10_9_z_up r 1 2)
    (cut4_1_10_9s r h5)
    (cut4_10_z_us r 10 1 h13)
    (cut4_2_10_us r 4 h10)
    (cut4_9_10_us r 2 h7)
    (cut2_1_z_9s r 4 h8)
    (cut2_10_z_us r 4 1 h14)
    (cut2_4_z_10s r 4 h11)
    (cut2_9_z_us r 4 2 h15)
    (cut9_1_z_up r 2 9 h17)
    (cut9_10_z_up r 2 1)
    (cut9_4_z_10p r 2)
    (cut9_2_z_up r 2 4 h18)

theorem seed26515 (r : Model) : Yes (asgn r) (seeds 26515) :=
  moveClause r 26515 (sparseMask 0x3701130299069b06e7076f09b509bf09c70a4d0b4d30e331213125314b32f332f532f935ef36413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq139 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq7203 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 10 4 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h11)
    (cut1_4_6_10s r h6)
    (cut1_5_6_us r 4 h13)
    (cut1_6_z_5s r 6 h14)
    (cut10_1_z_up r 1 6)
    (cut10_4_z_up r 1 10)
    (cut10_5_z_up r 1 4)
    (cut10_6_z_up r 1 5)
    (cut4_1_10_6s r h5)
    (cut4_10_z_us r 10 1 h17)
    (cut4_5_10_us r 4 h10)
    (cut4_6_10_5s r h7)
    (cut5_1_z_6s r 4 h12)
    (cut5_10_z_us r 4 1 h16)
    (cut5_4_z_10s r 4 h9)
    (cut5_6_z_us r 4 5 h18)
    (cut6_1_z_us r 5 6 h20)
    (cut6_10_z_us r 5 1 h15)
    (cut6_4_z_10s r 5 h8)
    (cut6_5_z_us r 5 4 h19)

theorem seed26516 (r : Model) : Yes (asgn r) (seeds 26516) :=
  moveClause r 26516 (sparseMask 0x1f702d4052706d008fd095709b509bf0a4d0b4d310131d731db31f732f332f535f538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7206 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 10 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_4_9_10s r h6)
    (cut1_5_9_us r 4 h12)
    (cut1_9_z_5s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_5_z_up r 1 4)
    (cut10_9_z_up r 1 5)
    (cut4_1_10_9s r h5)
    (cut4_10_z_us r 10 1 h15)
    (cut4_5_10_us r 4 h9)
    (cut4_9_10_5s r h7)
    (cut5_1_z_9s r 4 h11)
    (cut5_10_z_us r 4 1 h14)
    (cut5_4_z_10s r 4 h8)
    (cut5_9_z_us r 4 5 h16)
    (cut9_1_z_up r 5 9 h17)
    (cut9_10_z_up r 5 1)
    (cut9_4_z_10p r 5)
    (cut9_5_z_up r 5 4 h18)

theorem seed26517 (r : Model) : Yes (asgn r) (seeds 26517) :=
  moveClause r 26517 (sparseMask 0x1f702d40527079e0901096109b509c70a4d0b59314131df31e331f732f732f936f538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7334 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 10 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_4_9_10s r h6)
    (cut1_6_9_us r 4 h12)
    (cut1_9_z_6s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_6_z_up r 1 4)
    (cut10_9_z_up r 1 6)
    (cut4_1_10_9s r h5)
    (cut4_10_z_us r 10 1 h15)
    (cut4_6_10_us r 4 h9)
    (cut4_9_10_6s r h7)
    (cut6_1_z_9s r 4 h11)
    (cut6_10_z_us r 4 1 h14)
    (cut6_4_z_10s r 4 h8)
    (cut6_9_z_us r 4 6 h16)
    (cut9_1_z_up r 6 9 h17)
    (cut9_10_z_up r 6 1)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h18)

theorem seed26518 (r : Model) : Yes (asgn r) (seeds 26518) :=
  moveClause r 26518 (sparseMask 0x1f702d4052708560905096909b509cd0a4d0b63317f31e731eb31f732fb32fd37e538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7454 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 1 10 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_4_9_10s r h6)
    (cut1_7_9_us r 4 h12)
    (cut1_9_z_7s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_7_z_up r 1 4)
    (cut10_9_z_up r 1 7)
    (cut4_1_10_9s r h5)
    (cut4_10_z_us r 10 1 h15)
    (cut4_7_10_us r 4 h9)
    (cut4_9_10_7s r h7)
    (cut7_1_z_9s r 4 h11)
    (cut7_10_z_us r 4 1 h14)
    (cut7_4_z_10s r 4 h8)
    (cut7_9_z_us r 4 7 h16)
    (cut9_1_z_up r 7 9 h17)
    (cut9_10_z_up r 7 1)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h18)

theorem seed26519 (r : Model) : Yes (asgn r) (seeds 26519) :=
  moveClause r 26519 (sparseMask 0x2c3030503d1052705d8088f08a1099109b509d00a4d0a5f0b6b31c5320332073267326932ff38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_4_z_10s r 2 h11)
    (cut1_8_z_us r 2 4 h16)
    (cut1_2_z_8s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_2_z_up r 1 8)
    (cut4_1_10_us r 2 h10)
    (cut4_10_z_us r 10 1 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_2_10_8s r h5)
    (cut8_1_z_us r 4 2 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_2_z_us r 4 8 h17)
    (cut2_1_8_us r 2 h8)
    (cut2_10_8_us r 1 h12)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed26520 (r : Model) : Yes (asgn r) (seeds 26520) :=
  moveClause r 26520 (sparseMask 0x2c3041304d9052705d8088f08b3099109b509d00a4d0ac30b6b318f319332033207327d32ff38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_4_z_10s r 3 h10)
    (cut1_8_z_us r 3 4 h16)
    (cut1_3_z_8s r 3 h12)
    (cut10_1_z_up r 1 3)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_3_z_up r 1 8)
    (cut4_1_10_us r 3 h9)
    (cut4_10_z_us r 10 1 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_3_10_8s r h5)
    (cut8_1_z_us r 4 3 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_3_z_us r 4 8 h17)
    (cut3_1_8_us r 3 h11)
    (cut3_10_8_us r 1 h8)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed26521 (r : Model) : Yes (asgn r) (seeds 26521) :=
  moveClause r 26521 (sparseMask 0x1df02c3052705d8061506c108d509b509d00a4d0b6b30f7310b319f31a332ff33733537353938833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_4_5_10s r h8)
    (cut1_8_5_us r 4 h14)
    (cut1_5_z_8s r 5 h12)
    (cut10_1_z_up r 1 5)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_5_z_up r 1 8)
    (cut4_1_10_5s r h7)
    (cut4_10_z_us r 10 1 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_5_10_8s r h6)
    (cut8_1_z_us r 4 5 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_5_z_us r 4 8 h17)
    (cut5_1_8_us r 5 h11)
    (cut5_10_8_us r 1 h9)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed26522 (r : Model) : Yes (asgn r) (seeds 26522) :=
  moveClause r 26522 (sparseMask 0x1e502c3052705d806f3079108e309b509d00a4d0b6b3137314b31a731ab32ff33f53641364338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7245 r) rfl
  let h8 := neg h (eq7244 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_4_6_10s r h8)
    (cut1_8_6_us r 4 h14)
    (cut1_6_z_8s r 6 h12)
    (cut10_1_z_up r 1 6)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_6_z_up r 1 8)
    (cut4_1_10_6s r h7)
    (cut4_10_z_us r 10 1 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_6_10_8s r h6)
    (cut8_1_z_us r 4 6 h18)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut6_1_8_us r 6 h11)
    (cut6_10_8_us r 1 h9)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed26523 (r : Model) : Yes (asgn r) (seeds 26523) :=
  moveClause r 26523 (sparseMask 0x1eb02c3052705c405d807bb084b08ef09b509cc09d00a4d0b6b3175318931af31b332ff37473749388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_4_7_10s r h7)
    (cut1_8_7_us r 4 h12)
    (cut1_7_z_8s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_7_z_up r 1 8)
    (cut4_1_10_7s r h6)
    (cut4_10_z_us r 10 1 h13)
    (cut4_8_10_us r 4 h8)
    (cut4_7_10_8s r h5)
    (cut8_1_z_us r 4 7 h16)
    (cut8_10_z_up r 4 1 h20)
    (cut8_4_z_10p r 4 h18)
    (cut8_7_z_us r 4 8 h15)
    (cut7_1_8_us r 7 h9)
    (cut7_10_8_up r 1 h19)
    (cut7_4_8_10p r h17)
    (cut7_8_z_us r 8 4 h14)

theorem seed26524 (r : Model) : Yes (asgn r) (seeds 26524) :=
  moveClause r 26524 (sparseMask 0x1f702c202d4052705d808f60909096e09b509d00a4d0b6b31bb31ef31f732ff388d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7538 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h9)
    (cut1_4_9_10s r h6)
    (cut1_8_9_us r 4 h10)
    (cut1_9_z_8s r 9 h11)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut10_9_z_up r 1 8)
    (cut4_1_10_9s r h5)
    (cut4_10_z_us r 10 1 h12)
    (cut4_8_10_us r 4 h8)
    (cut4_9_10_8s r h7)
    (cut8_1_z_9p r 4 h13)
    (cut8_10_z_up r 4 1 h18)
    (cut8_4_z_10p r 4 h15)
    (cut8_9_z_up r 4 8 h17)
    (cut9_1_z_up r 8 9 h14)
    (cut9_10_z_up r 8 1)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h16)

theorem seed26525 (r : Model) : Yes (asgn r) (seeds 26525) :=
  moveClause r 26525 (sparseMask 0x2d4030b03e205270921092f099109b50a4d0a5f0b7131f932033207327f3281330138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 10 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_4_z_10s r 2 h11)
    (cut1_9_z_us r 2 4 h16)
    (cut1_2_z_9s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_2_z_up r 1 9)
    (cut4_1_10_us r 2 h10)
    (cut4_10_z_us r 10 1 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_2_10_9s r h5)
    (cut9_1_z_up r 4 2 h17)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_2_z_up r 4 9 h18)
    (cut2_1_9_us r 2 h8)
    (cut2_10_9_us r 1 h12)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h15)

theorem seed26526 (r : Model) : Yes (asgn r) (seeds 26526) :=
  moveClause r 26526 (sparseMask 0x2d4041904ea05270921093d099109b50a4d0ac30b7131c731cb320332073295330138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 10 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_4_z_10s r 3 h10)
    (cut1_9_z_us r 3 4 h16)
    (cut1_3_z_9s r 3 h12)
    (cut10_1_z_up r 1 3)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_3_z_up r 1 9)
    (cut4_1_10_us r 3 h9)
    (cut4_10_z_us r 10 1 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_3_10_9s r h5)
    (cut9_1_z_up r 4 3 h17)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_3_z_up r 4 9 h18)
    (cut3_1_9_us r 3 h11)
    (cut3_10_9_us r 1 h8)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed26527 (r : Model) : Yes (asgn r) (seeds 26527) :=
  moveClause r 26527 (sparseMask 0x1df02d40527061b06d0095709b50a4d0b713101310b31d731db330133873537353938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 10 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_4_5_10s r h8)
    (cut1_9_5_us r 4 h14)
    (cut1_5_z_9s r 5 h12)
    (cut10_1_z_up r 1 5)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_5_z_up r 1 9)
    (cut4_1_10_5s r h7)
    (cut4_10_z_us r 10 1 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_5_10_9s r h6)
    (cut9_1_z_up r 4 5 h17)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h18)
    (cut5_1_9_us r 5 h11)
    (cut5_10_9_us r 1 h9)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed26528 (r : Model) : Yes (asgn r) (seeds 26528) :=
  moveClause r 26528 (sparseMask 0x1e502d4052706f9079e096109b50a4d0b713141314b31df31e3330134033641364338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7245 r) rfl
  let h8 := neg h (eq7244 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 10 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_4_6_10s r h8)
    (cut1_9_6_us r 4 h14)
    (cut1_6_z_9s r 6 h12)
    (cut10_1_z_up r 1 6)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_6_z_up r 1 9)
    (cut4_1_10_6s r h7)
    (cut4_10_z_us r 10 1 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_6_10_9s r h6)
    (cut9_1_z_up r 4 6 h17)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h18)
    (cut6_1_9_us r 6 h11)
    (cut6_10_9_us r 1 h9)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed26529 (r : Model) : Yes (asgn r) (seeds 26529) :=
  moveClause r 26529 (sparseMask 0x1eb02d4052705c207c10856096909b509ca0a4d0b71317f318931e731eb33013747374938e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_4_7_10s r h7)
    (cut1_9_7_us r 4 h12)
    (cut1_7_z_9s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_7_z_up r 1 9)
    (cut4_1_10_7s r h6)
    (cut4_10_z_us r 10 1 h13)
    (cut4_9_10_us r 4 h8)
    (cut4_7_10_9s r h5)
    (cut9_1_z_up r 4 7 h15)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut7_1_9_us r 7 h9)
    (cut7_10_9_up r 1 h18)
    (cut7_4_9_10p r h16)
    (cut7_9_z_us r 9 4 h14)

theorem seed26530 (r : Model) : Yes (asgn r) (seeds 26530) :=
  moveClause r 26530 (sparseMask 0x1f102c202d40527087308f6096e09b50a4d0b7131bb31c331ef3301381f382138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 10 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_4_8_10s r h7)
    (cut1_9_8_us r 4 h11)
    (cut1_8_z_9s r 8 h9)
    (cut10_1_z_up r 1 8)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_8_z_up r 1 9)
    (cut4_1_10_8s r h6)
    (cut4_10_z_us r 10 1 h12)
    (cut4_9_10_us r 4 h8)
    (cut4_8_10_9s r h5)
    (cut9_1_z_up r 4 8 h14)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut8_1_9_up r 8 h13)
    (cut8_10_9_up r 1)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)

theorem seed26531 (r : Model) : Yes (asgn r) (seeds 26531) :=
  moveClause r 26531 (sparseMask 0x4b014102c302f303d106be088f09bf09d00a4d0aa930f9310d31c3320d321133973507350938233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7088 r) rfl
  let h8 := neg h (eq7087 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 5 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_5_8_10s r h6)
    (cut1_2_8_5s r h8)
    (cut1_8_z_us r 8 2 h16)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut10_2_z_up r 1 5)
    (cut10_8_z_up r 1 2)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_2_10_us r 5 h10)
    (cut5_8_10_us r 2 h9)
    (cut2_1_5_8s r h7)
    (cut2_10_5_us r 1 h13)
    (cut2_5_z_10s r 5 h11)
    (cut2_8_5_us r 2 h14)
    (cut8_1_z_us r 2 8 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut8_5_z_10p r 2 h19)
    (cut8_2_z_us r 2 5 h17)

theorem seed26532 (r : Model) : Yes (asgn r) (seeds 26532) :=
  moveClause r 26532 (sparseMask 0x2230331050906210991099d09bf0a4d0a5f0b3330d730d930db30dd320b320d320f321132b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6553 r) rfl
  let h14 := neg h (eq6552 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 10 5 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h18)
    (cut1_5_z_10s r 2 h11)
    (cut1_4_z_5s r 2 h15)
    (cut1_2_z_us r 2 4 h19)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut10_4_z_up r 1 5)
    (cut10_2_z_up r 1 4)
    (cut5_1_10_us r 2 h9)
    (cut5_10_z_us r 10 1 h16)
    (cut5_4_10_us r 5 h5)
    (cut5_2_10_us r 4 h8)
    (cut4_1_5_us r 2 h13)
    (cut4_10_5_us r 1 h7)
    (cut4_5_z_10s r 5 h6)
    (cut4_2_5_us r 4 h12)
    (cut2_1_z_us r 4 2 h20)
    (cut2_10_z_us r 4 1 h17)
    (cut2_5_z_10s r 4 h10)
    (cut2_4_z_5s r 4 h14)

theorem seed26533 (r : Model) : Yes (asgn r) (seeds 26533) :=
  moveClause r 26533 (sparseMask 0x1e50299050905b10621071909bf09c70a4d0b59314b32af32b732f332f5338b338d34e734e936453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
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
  fiveTest r.q 1 10 5 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h15)
    (cut1_5_6_10s r h6)
    (cut1_4_6_5s r h8)
    (cut1_6_z_us r 6 4 h18)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_4_z_up r 1 5)
    (cut10_6_z_up r 1 4)
    (cut5_1_10_6s r h5)
    (cut5_10_z_us r 10 1 h17)
    (cut5_4_10_us r 5 h11)
    (cut5_6_10_us r 4 h10)
    (cut4_1_5_6s r h7)
    (cut4_10_5_us r 1 h13)
    (cut4_5_z_10s r 5 h12)
    (cut4_6_5_us r 4 h14)
    (cut6_1_z_us r 4 6 h20)
    (cut6_10_z_us r 4 1 h16)
    (cut6_5_z_10s r 4 h9)
    (cut6_4_z_us r 4 5 h19)

theorem seed26534 (r : Model) : Yes (asgn r) (seeds 26534) :=
  moveClause r 26534 (sparseMask 0x1f702d4050905ec0621092109bf0a4d0b7131f732b532b732f332f5339b3523352538ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 5 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h14)
    (cut1_5_9_10s r h6)
    (cut1_4_9_5s r h8)
    (cut1_9_z_us r 9 4 h16)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut10_4_z_up r 1 5)
    (cut10_9_z_up r 1 4)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut4_1_5_9s r h7)
    (cut4_10_5_us r 1 h12)
    (cut4_5_z_10s r 5 h11)
    (cut4_9_5_us r 4 h13)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_5_z_10p r 4)
    (cut9_4_z_up r 4 5 h18)

theorem seed26535 (r : Model) : Yes (asgn r) (seeds 26535) :=
  moveClause r 26535 (sparseMask 0x29902f903a7062106e7099109bf09c70a4d0a5f30e330e5314d320b320f323d323f338b338d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h18)
    (cut1_5_z_10s r 2 h12)
    (cut1_6_z_5s r 2 h15)
    (cut1_2_z_6s r 2 h10)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_2_z_up r 1 6)
    (cut5_1_10_us r 2 h11)
    (cut5_10_z_us r 10 1 h17)
    (cut5_6_10_us r 5 h8)
    (cut5_2_10_6s r h5)
    (cut6_1_z_us r 5 2 h20)
    (cut6_10_z_us r 5 1 h16)
    (cut6_5_z_10s r 5 h7)
    (cut6_2_z_us r 5 6 h19)
    (cut2_1_6_us r 2 h9)
    (cut2_10_6_us r 1 h13)
    (cut2_5_6_10s r h6)
    (cut2_6_z_5s r 6 h14)

theorem seed26536 (r : Model) : Yes (asgn r) (seeds 26536) :=
  moveClause r 26536 (sparseMask 0x1eb02af062106e7078107b5083d09bf09c709cd0a4d312d316d3189338b338d339334ff3709374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7344 r) rfl
  let h8 := neg h (eq7083 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_5_7_10s r h6)
    (cut1_6_7_5s r h8)
    (cut1_7_z_6s r 7 h14)
    (cut10_1_z_up r 1 7)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_7_z_up r 1 6)
    (cut5_1_10_7s r h5)
    (cut5_10_z_us r 10 1 h17)
    (cut5_6_10_us r 5 h11)
    (cut5_7_10_6s r h7)
    (cut6_1_z_7s r 5 h13)
    (cut6_10_z_us r 5 1 h16)
    (cut6_5_z_10s r 5 h10)
    (cut6_7_z_us r 5 6 h18)
    (cut7_1_z_us r 6 7 h20)
    (cut7_10_z_us r 6 1 h15)
    (cut7_5_z_10s r 6 h9)
    (cut7_6_z_us r 6 5 h19)

theorem seed26537 (r : Model) : Yes (asgn r) (seeds 26537) :=
  moveClause r 26537 (sparseMask 0x1f702d4062106e7079e0901096109bf09c70a4d314131e331f7338b338d3527370d38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq7103 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 10 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_5_9_10s r h6)
    (cut1_6_9_5s r h8)
    (cut1_9_z_6s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_9_z_up r 1 6)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_9_10_6s r h7)
    (cut6_1_z_9s r 5 h12)
    (cut6_10_z_us r 5 1 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_9_z_us r 5 6 h16)
    (cut9_1_z_up r 6 9 h17)
    (cut9_10_z_up r 6 1)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h18)

theorem seed26538 (r : Model) : Yes (asgn r) (seeds 26538) :=
  moveClause r 26538 (sparseMask 0x55014102d406e7079e0901096109bf09c70a4d314131e331f7338b338d3527370d38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq7103 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 1 10 5 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_5_9_10s r h6)
    (cut1_6_9_5s r h8)
    (cut1_9_z_6s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_9_z_up r 1 6)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_9_10_6s r h7)
    (cut6_1_z_9s r 5 h12)
    (cut6_10_z_us r 5 1 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_9_z_us r 5 6 h16)
    (cut9_1_z_up r 6 9 h17)
    (cut9_10_z_up r 6 1)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h18)

theorem seed26539 (r : Model) : Yes (asgn r) (seeds 26539) :=
  moveClause r 26539 (sparseMask 0x2af040d04c5062107b1099109bf09cd0a4d0ac330ed31513155320b320f323532653391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h18)
    (cut1_5_z_10s r 3 h12)
    (cut1_7_z_5s r 3 h15)
    (cut1_3_z_7s r 3 h14)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_3_z_up r 1 7)
    (cut5_1_10_us r 3 h11)
    (cut5_10_z_us r 10 1 h17)
    (cut5_7_10_us r 5 h8)
    (cut5_3_10_7s r h5)
    (cut7_1_z_us r 5 3 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut7_5_z_10s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut3_1_7_us r 3 h13)
    (cut3_10_7_us r 1 h9)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed26540 (r : Model) : Yes (asgn r) (seeds 26540) :=
  moveClause r 26540 (sparseMask 0x1e502af062106ed078107b1083d09bf09cd0a4d314b3169316d3391339333e734eb3645364737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq7073 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6900 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h15)
    (cut1_5_6_10s r h8)
    (cut1_7_6_5s r h9)
    (cut1_6_z_7s r 6 h14)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_6_z_up r 1 7)
    (cut5_1_10_6s r h7)
    (cut5_10_z_us r 10 1 h17)
    (cut5_7_10_us r 5 h12)
    (cut5_6_10_7s r h6)
    (cut7_1_z_us r 5 6 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut7_5_z_10s r 5 h11)
    (cut7_6_z_us r 5 7 h19)
    (cut6_1_7_us r 6 h13)
    (cut6_10_7_us r 1 h10)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h18)

theorem seed26541 (r : Model) : Yes (asgn r) (seeds 26541) :=
  moveClause r 26541 (sparseMask 0x1f102c3062106be07b1084b086d08ef09bf09cd09d00a4d317531b331c333913393351537fb38233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq7094 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_5_8_10s r h6)
    (cut1_7_8_5s r h8)
    (cut1_8_z_7s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_8_z_up r 1 7)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_8_10_7s r h7)
    (cut7_1_z_8s r 5 h12)
    (cut7_10_z_us r 5 1 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_1_z_us r 7 8 h18)
    (cut8_10_z_up r 7 1 h20)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)

theorem seed26542 (r : Model) : Yes (asgn r) (seeds 26542) :=
  moveClause r 26542 (sparseMask 0x4b014102c306be07b1084b086d08ef09bf09cd09d00a4d317531b331c333913393351537fb38233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq7094 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 5 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_5_8_10s r h6)
    (cut1_7_8_5s r h8)
    (cut1_8_z_7s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_8_z_up r 1 7)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_8_10_7s r h7)
    (cut7_1_z_8s r 5 h12)
    (cut7_10_z_us r 5 1 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_1_z_us r 7 8 h18)
    (cut8_10_z_up r 7 1 h20)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)

theorem seed26543 (r : Model) : Yes (asgn r) (seeds 26543) :=
  moveClause r 26543 (sparseMask 0x55014102d407b108560905096909bf09cd0a4d317f31eb31f733913393352937fd38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7466 r) rfl
  let h8 := neg h (eq7104 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 10 5 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_5_9_10s r h6)
    (cut1_7_9_5s r h8)
    (cut1_9_z_7s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_9_z_up r 1 7)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_9_10_7s r h7)
    (cut7_1_z_9s r 5 h12)
    (cut7_10_z_us r 5 1 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_9_z_us r 5 7 h16)
    (cut9_1_z_up r 7 9 h17)
    (cut9_10_z_up r 7 1)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h18)

theorem seed26544 (r : Model) : Yes (asgn r) (seeds 26544) :=
  moveClause r 26544 (sparseMask 0x2c3030503d1062106be0865099109bf09d00a4d0a5f30f730f931c5320b320f326732693397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_5_z_10s r 2 h11)
    (cut1_8_z_5s r 2 h14)
    (cut1_2_z_8s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut10_2_z_up r 1 8)
    (cut5_1_10_us r 2 h10)
    (cut5_10_z_us r 10 1 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_2_10_8s r h5)
    (cut8_1_z_us r 5 2 h18)
    (cut8_10_z_up r 5 1 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_2_z_us r 5 8 h17)
    (cut2_1_8_us r 2 h8)
    (cut2_10_8_us r 1 h12)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h13)

theorem seed26545 (r : Model) : Yes (asgn r) (seeds 26545) :=
  moveClause r 26545 (sparseMask 0x2c3051b05db062106be0865099109bf09d00a4d0b2530f73197319b320b320f32b332e1339738833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6649 r) rfl
  let h13 := neg h (eq6647 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_5_z_10s r 4 h11)
    (cut1_8_z_5s r 4 h14)
    (cut1_4_z_8s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut10_4_z_up r 1 8)
    (cut5_1_10_us r 4 h10)
    (cut5_10_z_us r 10 1 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_4_10_8s r h5)
    (cut8_1_z_us r 5 4 h18)
    (cut8_10_z_up r 5 1 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_4_z_us r 5 8 h17)
    (cut4_1_8_us r 4 h12)
    (cut4_10_8_us r 1 h8)
    (cut4_5_8_10s r h6)
    (cut4_8_z_5s r 8 h9)

theorem seed26546 (r : Model) : Yes (asgn r) (seeds 26546) :=
  moveClause r 26546 (sparseMask 0x1e502c3062106be06f30791086508e309bf09d00a4d314b31a731ab339733f534ed3645364738973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq7074 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6903 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h14)
    (cut1_5_6_10s r h8)
    (cut1_8_6_5s r h9)
    (cut1_6_z_8s r 6 h13)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut10_6_z_up r 1 8)
    (cut5_1_10_6s r h7)
    (cut5_10_z_us r 10 1 h15)
    (cut5_8_10_us r 5 h11)
    (cut5_6_10_8s r h6)
    (cut8_1_z_us r 5 6 h18)
    (cut8_10_z_up r 5 1 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_6_z_us r 5 8 h17)
    (cut6_1_8_us r 6 h12)
    (cut6_10_8_us r 1 h10)
    (cut6_5_8_10s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed26547 (r : Model) : Yes (asgn r) (seeds 26547) :=
  moveClause r 26547 (sparseMask 0x1eb02c3062106ac06be07bb084b086508ef09bf09cc09d00a4d318931af31b333973501374b374d389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq7084 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_5_7_10s r h7)
    (cut1_8_7_5s r h8)
    (cut1_7_z_8s r 7 h11)
    (cut10_1_z_up r 1 7)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut10_7_z_up r 1 8)
    (cut5_1_10_7s r h6)
    (cut5_10_z_us r 10 1 h13)
    (cut5_8_10_us r 5 h9)
    (cut5_7_10_8s r h5)
    (cut8_1_z_us r 5 7 h16)
    (cut8_10_z_up r 5 1 h20)
    (cut8_5_z_10p r 5 h18)
    (cut8_7_z_us r 5 8 h15)
    (cut7_1_8_us r 7 h10)
    (cut7_10_8_up r 1 h19)
    (cut7_5_8_10p r h17)
    (cut7_8_z_us r 8 5 h14)

theorem seed26548 (r : Model) : Yes (asgn r) (seeds 26548) :=
  moveClause r 26548 (sparseMask 0x2d4030b03e2062108fd099109bf0a4d0a5f3101310331f9320b320f327f3281339b38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 10 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_5_z_10s r 2 h11)
    (cut1_9_z_5s r 2 h14)
    (cut1_2_z_9s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_2_z_up r 1 9)
    (cut5_1_10_us r 2 h10)
    (cut5_10_z_us r 10 1 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_2_10_9s r h5)
    (cut9_1_z_up r 5 2 h17)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h18)
    (cut2_1_9_us r 2 h8)
    (cut2_10_9_us r 1 h12)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h13)

theorem seed26549 (r : Model) : Yes (asgn r) (seeds 26549) :=
  moveClause r 26549 (sparseMask 0x2d4041904ea062108fd099109bf0a4d0ac3310131c731cb320b320f32393295339b38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 10 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_5_z_10s r 3 h11)
    (cut1_9_z_5s r 3 h14)
    (cut1_3_z_9s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_3_z_up r 1 9)
    (cut5_1_10_us r 3 h10)
    (cut5_10_z_us r 10 1 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_3_10_9s r h5)
    (cut9_1_z_up r 5 3 h17)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_3_z_up r 5 9 h18)
    (cut3_1_9_us r 3 h12)
    (cut3_10_9_us r 1 h8)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed26550 (r : Model) : Yes (asgn r) (seeds 26550) :=
  moveClause r 26550 (sparseMask 0x2d4052105ec062108fd099109bf0a4d0b25310131cf31d3320b320f32b532f1339b38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_5_z_10s r 4 h11)
    (cut1_9_z_5s r 4 h14)
    (cut1_4_z_9s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_4_z_up r 1 9)
    (cut5_1_10_us r 4 h10)
    (cut5_10_z_us r 10 1 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_4_10_9s r h5)
    (cut9_1_z_up r 5 4 h17)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_4_z_up r 5 9 h18)
    (cut4_1_9_us r 4 h12)
    (cut4_10_9_us r 1 h8)
    (cut4_5_9_10s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed26551 (r : Model) : Yes (asgn r) (seeds 26551) :=
  moveClause r 26551 (sparseMask 0x1e502d4062106f9079e08fd096109bf0a4d314b31df31e3339b340334ef3645364738e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq7075 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6905 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 10 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h14)
    (cut1_5_6_10s r h8)
    (cut1_9_6_5s r h9)
    (cut1_6_z_9s r 6 h13)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_6_z_up r 1 9)
    (cut5_1_10_6s r h7)
    (cut5_10_z_us r 10 1 h15)
    (cut5_9_10_us r 5 h11)
    (cut5_6_10_9s r h6)
    (cut9_1_z_up r 5 6 h17)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h18)
    (cut6_1_9_us r 6 h12)
    (cut6_10_9_us r 1 h10)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h16)

theorem seed26552 (r : Model) : Yes (asgn r) (seeds 26552) :=
  moveClause r 26552 (sparseMask 0x1eb02d4062106aa07c1085608fd096909bf09ca0a4d318931e731eb339b3503374b374d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq7085 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_5_7_10s r h7)
    (cut1_9_7_5s r h8)
    (cut1_7_z_9s r 7 h11)
    (cut10_1_z_up r 1 7)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_7_z_up r 1 9)
    (cut5_1_10_7s r h6)
    (cut5_10_z_us r 10 1 h13)
    (cut5_9_10_us r 5 h9)
    (cut5_7_10_9s r h5)
    (cut9_1_z_up r 5 7 h15)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut7_1_9_us r 7 h10)
    (cut7_10_9_up r 1 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)

theorem seed26553 (r : Model) : Yes (asgn r) (seeds 26553) :=
  moveClause r 26553 (sparseMask 0x1f102c202d40621087308f608fd096e09bf0a4d31c331ef339b35173823382538ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq7095 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 10 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_5_8_10s r h7)
    (cut1_9_8_5s r h8)
    (cut1_8_z_9s r 8 h10)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut10_8_z_up r 1 9)
    (cut5_1_10_8s r h6)
    (cut5_10_z_us r 10 1 h12)
    (cut5_9_10_us r 5 h9)
    (cut5_8_10_9s r h5)
    (cut9_1_z_up r 5 8 h14)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h15)
    (cut8_1_9_up r 8 h13)
    (cut8_10_9_up r 1)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)

theorem seed26554 (r : Model) : Yes (asgn r) (seeds 26554) :=
  moveClause r 26554 (sparseMask 0x2230331050f06ff0991099d09c70a4d0a5f0b333119311b311d311f321332153217321932c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 10 6 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h18)
    (cut1_6_z_10s r 2 h11)
    (cut1_4_z_6s r 2 h15)
    (cut1_2_z_us r 2 4 h19)
    (cut10_1_z_up r 1 2)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_2_z_up r 1 4)
    (cut6_1_10_us r 2 h9)
    (cut6_10_z_us r 10 1 h16)
    (cut6_4_10_us r 6 h5)
    (cut6_2_10_us r 4 h8)
    (cut4_1_6_us r 2 h13)
    (cut4_10_6_us r 1 h7)
    (cut4_6_z_10s r 6 h6)
    (cut4_2_6_us r 4 h12)
    (cut2_1_z_us r 4 2 h20)
    (cut2_10_z_us r 4 1 h17)
    (cut2_6_z_10s r 4 h10)
    (cut2_4_z_6s r 4 h14)

theorem seed26555 (r : Model) : Yes (asgn r) (seeds 26555) :=
  moveClause r 26555 (sparseMask 0x245043f050f06ff099109a909c70a4d0ac30b413119311d321332173241324332a332a532c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 10 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h18)
    (cut1_6_z_10s r 3 h13)
    (cut1_4_z_6s r 3 h15)
    (cut1_3_z_us r 3 4 h19)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_3_z_up r 1 4)
    (cut6_1_10_us r 3 h12)
    (cut6_10_z_us r 10 1 h16)
    (cut6_4_10_us r 6 h5)
    (cut6_3_10_us r 4 h8)
    (cut4_1_6_us r 3 h14)
    (cut4_10_6_us r 1 h7)
    (cut4_6_z_10s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_1_z_us r 4 3 h20)
    (cut3_10_z_us r 4 1 h17)
    (cut3_6_z_10s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed26556 (r : Model) : Yes (asgn r) (seeds 26556) :=
  moveClause r 26556 (sparseMask 0x1df0281050f063d06ff09bf09c70a4d0b4d310b321732b932bb32c332f732f9338b338d34e734e9353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq7072 r) rfl
  let h7 := neg h (eq7071 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6793 r) rfl
  let h14 := neg h (eq6792 r) rfl
  let h15 := neg h (eq6711 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 10 6 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_5_us r 1 h16)
    (cut1_6_5_10s r h5)
    (cut1_4_5_6s r h7)
    (cut1_5_z_us r 5 4 h19)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_5_z_up r 1 4)
    (cut6_1_10_us r 5 h15)
    (cut6_10_z_us r 10 1 h17)
    (cut6_4_10_us r 6 h10)
    (cut6_5_10_us r 4 h8)
    (cut4_1_6_5s r h6)
    (cut4_10_6_us r 1 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_5_6_us r 4 h14)
    (cut5_1_z_us r 4 5 h20)
    (cut5_10_z_us r 4 1 h18)
    (cut5_6_z_10s r 4 h9)
    (cut5_4_z_6s r 4 h13)

theorem seed26557 (r : Model) : Yes (asgn r) (seeds 26557) :=
  moveClause r 26557 (sparseMask 0x1f702d4050f05ec06ff092109c70a4d0b7131f732c132c332f732f93411362b362d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h14)
    (cut1_6_9_10s r h6)
    (cut1_4_9_6s r h8)
    (cut1_9_z_us r 9 4 h16)
    (cut10_1_z_up r 1 9)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_9_z_up r 1 4)
    (cut6_1_10_9s r h5)
    (cut6_10_z_us r 10 1 h15)
    (cut6_4_10_us r 6 h10)
    (cut6_9_10_us r 4 h9)
    (cut4_1_6_9s r h7)
    (cut4_10_6_us r 1 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_9_6_us r 4 h13)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h18)

theorem seed26558 (r : Model) : Yes (asgn r) (seeds 26558) :=
  moveClause r 26558 (sparseMask 0x55016902d4050f05ec092109c70a4d0b7131f732c132c332f732f93411362b362d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 1 10 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h14)
    (cut1_6_9_10s r h6)
    (cut1_4_9_6s r h8)
    (cut1_9_z_us r 9 4 h16)
    (cut10_1_z_up r 1 9)
    (cut10_6_z_up r 1 10)
    (cut10_4_z_up r 1 6)
    (cut10_9_z_up r 1 4)
    (cut6_1_10_9s r h5)
    (cut6_10_z_us r 10 1 h15)
    (cut6_4_10_us r 6 h10)
    (cut6_9_10_us r 4 h9)
    (cut4_1_6_9s r h7)
    (cut4_10_6_us r 1 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_9_6_us r 4 h13)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h18)

theorem seed26559 (r : Model) : Yes (asgn r) (seeds 26559) :=
  moveClause r 26559 (sparseMask 0x2f3060906ff099109c70a4d0a5f310d3121312331253127321332173219322b322d334d338b338d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h20)
    (cut1_6_z_10s r 2 h13)
    (cut1_5_z_6s r 2 h17)
    (cut1_2_z_5s r 2 h10)
    (cut10_1_z_up r 1 2)
    (cut10_6_z_up r 1 10)
    (cut10_5_z_up r 1 6)
    (cut10_2_z_up r 1 5)
    (cut6_1_10_us r 2 h12)
    (cut6_10_z_us r 10 1 h19)
    (cut6_5_10_us r 6 h6)
    (cut6_2_10_us r 5 h11)
    (cut5_1_6_us r 2 h15)
    (cut5_10_6_us r 1 h8)
    (cut5_6_z_10s r 6 h7)
    (cut5_2_6_us r 5 h14)
    (cut2_1_5_us r 2 h9)
    (cut2_10_5_us r 1 h18)
    (cut2_6_5_10s r h5)
    (cut2_5_z_6s r 5 h16)

end ElevenFiveSAT
