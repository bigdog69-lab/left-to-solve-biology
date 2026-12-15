import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25600 (r : Model) : Yes (asgn r) (seeds 25600) :=
  moveClause r 25600 (sparseMask 0x1fd04ea052105ec093d094b099109a909f90b110b7531fb31ff32273283328532f138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 3 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_9_10_us r 3 h10)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h14)
    (cut3_1_z_10s r 1 h11)
    (cut3_9_z_us r 1 3 h16)
    (cut3_4_z_9s r 1 h9)
    (cut3_10_z_us r 1 4 h13)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_10_z_up r 3 4)
    (cut4_1_9_10s r h5)
    (cut4_3_9_us r 1 h8)
    (cut4_9_z_us r 9 3 h15)
    (cut4_10_9_us r 4 h7)
    (cut10_1_z_up r 4 10)
    (cut10_3_z_up r 4 1)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)

theorem seed25601 (r : Model) : Yes (asgn r) (seeds 25601) :=
  moveClause r 25601 (sparseMask 0x24502d402f303e2043f04ea061b06d00921093d095709f90a5f0b1130d130d5310331d731d931db31dd322b322d32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h19)
    (cut1_9_z_us r 2 3 h18)
    (cut1_5_z_9s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut3_1_z_us r 1 2 h20)
    (cut3_9_z_us r 1 3 h17)
    (cut3_5_z_9s r 1 h6)
    (cut3_2_z_5s r 1 h14)
    (cut9_1_z_up r 3 2 h21)
    (cut9_3_z_up r 3 1 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut9_2_z_up r 3 5 h22)
    (cut5_1_9_us r 2 h10)
    (cut5_3_9_us r 1 h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_2_9_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_3_5_us r 1 h15)
    (cut2_9_5_us r 3 h13)
    (cut2_5_z_9s r 5 h11)

theorem seed25602 (r : Model) : Yes (asgn r) (seeds 25602) :=
  moveClause r 25602 (sparseMask 0x1e5029902d404af04ea061b06d006e7079e093d0957096109f90b1130e331113115314132333287328933773379362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6604 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h14)
    (cut1_9_6_us r 3 h12)
    (cut1_5_6_9s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut3_1_z_6s r 1 h13)
    (cut3_9_z_us r 1 3 h18)
    (cut3_5_z_9s r 1 h10)
    (cut3_6_z_5s r 1 h11)
    (cut9_1_z_up r 3 6 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_5_z_up r 3 9 h23)
    (cut9_6_z_up r 3 5 h24)
    (cut5_1_9_6s r h5)
    (cut5_3_9_us r 1 h9)
    (cut5_9_z_us r 9 3 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_1_z_us r 5 6 h20)
    (cut6_3_z_us r 5 1 h19)
    (cut6_9_z_us r 5 3 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed25603 (r : Model) : Yes (asgn r) (seeds 25603) :=
  moveClause r 25603 (sparseMask 0x1f102c302d404d904ea061b06c006d0086508f6093d0957096e09f90b1130f7318f319331bb3237328732893383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_9_8_us r 3 h11)
    (cut1_5_8_9s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut3_1_z_8s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_5_z_9s r 1 h9)
    (cut3_8_z_5s r 1 h10)
    (cut9_1_z_up r 3 8 h19)
    (cut9_3_z_up r 3 1 h20)
    (cut9_5_z_up r 3 9 h22)
    (cut9_8_z_up r 3 5 h23)
    (cut5_1_9_8s r h5)
    (cut5_3_9_us r 1 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_1_z_us r 5 8 h18)
    (cut8_3_z_us r 5 1 h17)
    (cut8_9_z_up r 5 3 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed25604 (r : Model) : Yes (asgn r) (seeds 25604) :=
  moveClause r 25604 (sparseMask 0x1fd04ea061b06d0093d0957097109f90b11310b31fb31ff3227323b32873289338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_9_10_us r 3 h11)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_5_z_9s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut5_1_9_10s r h5)
    (cut5_3_9_us r 1 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed25605 (r : Model) : Yes (asgn r) (seeds 25605) :=
  moveClause r 25605 (sparseMask 0x24502d402f903e2043f04ea06f9079e0921093d096109f90a5f0b1131133117314331df31e131e331e5323d323f328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h19)
    (cut1_9_z_us r 2 3 h18)
    (cut1_6_z_9s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut3_1_z_us r 1 2 h20)
    (cut3_9_z_us r 1 3 h17)
    (cut3_6_z_9s r 1 h6)
    (cut3_2_z_6s r 1 h14)
    (cut9_1_z_up r 3 2 h21)
    (cut9_3_z_up r 3 1 h23)
    (cut9_6_z_up r 3 9 h24)
    (cut9_2_z_up r 3 6 h22)
    (cut6_1_9_us r 2 h10)
    (cut6_3_9_us r 1 h5)
    (cut6_9_z_us r 9 3 h16)
    (cut6_2_9_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_3_6_us r 1 h15)
    (cut2_9_6_us r 3 h13)
    (cut2_6_z_9s r 6 h11)

theorem seed25606 (r : Model) : Yes (asgn r) (seeds 25606) :=
  moveClause r 25606 (sparseMask 0x1df02d404ea060906d006f9079e093d096109f90b1130cf30d331013121312531e332453247328b328d3349337733793527) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7103 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_9_5_us r 3 h16)
    (cut1_6_5_9s r h5)
    (cut1_5_z_6s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_9_z_us r 1 3 h20)
    (cut3_6_z_9s r 1 h10)
    (cut3_5_z_6s r 1 h12)
    (cut9_1_z_up r 3 5 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_6_z_up r 3 9 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut6_1_9_us r 5 h13)
    (cut6_3_9_us r 1 h9)
    (cut6_9_z_us r 9 3 h19)
    (cut6_5_9_us r 6 h6)
    (cut5_1_6_us r 5 h14)
    (cut5_3_6_us r 1 h11)
    (cut5_9_6_us r 3 h8)
    (cut5_6_z_9s r 6 h7)

theorem seed25607 (r : Model) : Yes (asgn r) (seeds 25607) :=
  moveClause r 25607 (sparseMask 0x1eb02af02d404c504ea06f9079e07b50856093d0961096909f90b11312d31513155317f3249328b328d33f933fb37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h14)
    (cut1_9_7_us r 3 h12)
    (cut1_6_7_9s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut3_1_z_7s r 1 h13)
    (cut3_9_z_us r 1 3 h18)
    (cut3_6_z_9s r 1 h10)
    (cut3_7_z_6s r 1 h11)
    (cut9_1_z_up r 3 7 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_6_z_up r 3 9 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut6_1_9_7s r h5)
    (cut6_3_9_us r 1 h9)
    (cut6_9_z_us r 9 3 h17)
    (cut6_7_9_us r 6 h8)
    (cut7_1_z_us r 6 7 h20)
    (cut7_3_z_us r 6 1 h19)
    (cut7_9_z_us r 6 3 h16)
    (cut7_6_z_9s r 6 h7)

theorem seed25608 (r : Model) : Yes (asgn r) (seeds 25608) :=
  moveClause r 25608 (sparseMask 0x1fd04ea06f9079e093d0961097509f90b11314b31fb31ff3227324f328b328d340338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_9_10_us r 3 h11)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_6_z_9s r 1 h9)
    (cut3_10_z_6s r 1 h10)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h17)
    (cut9_6_z_up r 3 9 h18)
    (cut9_10_z_up r 3 6)
    (cut6_1_9_10s r h5)
    (cut6_3_9_us r 1 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)

theorem seed25609 (r : Model) : Yes (asgn r) (seeds 25609) :=
  moveClause r 25609 (sparseMask 0x24502d4043f04ea051505ec07c108560921093d096909f90b110b253159315d31e731eb32553257328f329132cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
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
  fiveTest r.q 1 3 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h19)
    (cut1_9_z_us r 4 3 h18)
    (cut1_7_z_9s r 4 h13)
    (cut1_4_z_7s r 4 h15)
    (cut3_1_z_us r 1 4 h20)
    (cut3_9_z_us r 1 3 h17)
    (cut3_7_z_9s r 1 h9)
    (cut3_4_z_7s r 1 h11)
    (cut9_1_z_up r 3 4 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut9_4_z_up r 3 7 h23)
    (cut7_1_9_us r 4 h12)
    (cut7_3_9_us r 1 h8)
    (cut7_9_z_us r 9 3 h16)
    (cut7_4_9_us r 7 h5)
    (cut4_1_7_us r 4 h14)
    (cut4_3_7_us r 1 h10)
    (cut4_9_7_us r 3 h7)
    (cut4_7_z_9s r 7 h6)

theorem seed25610 (r : Model) : Yes (asgn r) (seeds 25610) :=
  moveClause r 25610 (sparseMask 0x1df02d404ea060f06d007c10856093d096909f90b1130cf30d331013161316531eb3259325b328f3291335b337d337f3529) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7104 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6689 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_9_5_us r 3 h16)
    (cut1_7_5_9s r h5)
    (cut1_5_z_7s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_9_z_us r 1 3 h20)
    (cut3_7_z_9s r 1 h10)
    (cut3_5_z_7s r 1 h12)
    (cut9_1_z_up r 3 5 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut9_5_z_up r 3 7 h23)
    (cut7_1_9_us r 5 h13)
    (cut7_3_9_us r 1 h9)
    (cut7_9_z_us r 9 3 h19)
    (cut7_5_9_us r 7 h6)
    (cut5_1_7_us r 5 h14)
    (cut5_3_7_us r 1 h11)
    (cut5_9_7_us r 3 h8)
    (cut5_7_z_9s r 7 h7)

theorem seed25611 (r : Model) : Yes (asgn r) (seeds 25611) :=
  moveClause r 25611 (sparseMask 0x24502c202d4043f04d804ea051b05da05ec087308f60921093d096e09f90b110b253197319b31ef326b326d329332df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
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
  fiveTest r.q 1 3 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h15)
    (cut1_9_z_us r 4 3 h14)
    (cut1_8_z_9s r 4 h10)
    (cut1_4_z_8s r 4 h12)
    (cut3_1_z_us r 1 4 h16)
    (cut3_9_z_us r 1 3 h13)
    (cut3_8_z_9s r 1 h7)
    (cut3_4_z_8s r 1 h9)
    (cut9_1_z_up r 3 4 h18)
    (cut9_3_z_up r 3 1 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut9_4_z_up r 3 8 h22)
    (cut8_1_9_up r 4 h17)
    (cut8_3_9_up r 1 h19)
    (cut8_9_z_up r 9 3 h24)
    (cut8_4_9_up r 8 h21)
    (cut4_1_8_us r 4 h11)
    (cut4_3_8_us r 1 h8)
    (cut4_9_8_us r 3 h6)
    (cut4_8_z_9s r 8 h5)

theorem seed25612 (r : Model) : Yes (asgn r) (seeds 25612) :=
  moveClause r 25612 (sparseMask 0x1fd04d804ea087308f6093d096e097d09f90b1131c331fb31ff3227327d329338b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_9_10_us r 3 h8)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut3_1_z_10s r 1 h9)
    (cut3_9_z_us r 1 3 h12)
    (cut3_8_z_9s r 1 h6)
    (cut3_10_z_8s r 1 h7)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h14)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut8_1_9_10p r )
    (cut8_3_9_up r 1 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed25613 (r : Model) : Yes (asgn r) (seeds 25613) :=
  moveClause r 25613 (sparseMask 0x24502d4043f04ea05270921093d098109f90b110b2531f7320332073295329b329d32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h15)
    (cut1_9_z_us r 4 3 h14)
    (cut1_10_z_9s r 4 h12)
    (cut1_4_z_10s r 4 h11)
    (cut3_1_z_us r 1 4 h16)
    (cut3_9_z_us r 1 3 h13)
    (cut3_10_z_9s r 1 h9)
    (cut3_4_z_10s r 1 h8)
    (cut9_1_z_up r 3 4 h17)
    (cut9_3_z_up r 3 1 h18)
    (cut9_10_z_up r 3 9)
    (cut9_4_z_10p r 3)
    (cut10_1_z_up r 9 4)
    (cut10_3_z_up r 9 1)
    (cut10_9_z_up r 9 3)
    (cut10_4_z_up r 9 10)
    (cut4_1_10_us r 4 h10)
    (cut4_3_10_us r 1 h7)
    (cut4_9_10_us r 3 h5)
    (cut4_10_z_9s r 10 h6)

theorem seed25614 (r : Model) : Yes (asgn r) (seeds 25614) :=
  moveClause r 25614 (sparseMask 0x1f702d4031104ea0921093d099d09a909f90aaf0b1531c731cb31f731fd32013229389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 10 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_10_9_us r 3 h10)
    (cut1_2_9_10s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut3_1_z_9s r 1 h11)
    (cut3_10_z_us r 1 3 h13)
    (cut3_2_z_10s r 1 h8)
    (cut3_9_z_us r 1 2 h15)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut2_1_10_9s r h5)
    (cut2_3_10_us r 1 h9)
    (cut2_10_z_us r 10 3 h14)
    (cut2_9_10_us r 2 h7)
    (cut9_1_z_up r 2 9 h17)
    (cut9_3_z_up r 2 1 h18)
    (cut9_10_z_up r 2 3)
    (cut9_2_z_10p r 2)

theorem seed25615 (r : Model) : Yes (asgn r) (seeds 25615) :=
  moveClause r 25615 (sparseMask 0x223024503310353043f045b05270991099d09a909b509f90a5f0b150b333203320532073209329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq292 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 3 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h16)
    (cut1_10_z_us r 2 3 h14)
    (cut1_4_z_10s r 2 h10)
    (cut1_2_z_us r 2 4 h18)
    (cut3_1_z_us r 1 2 h19)
    (cut3_10_z_us r 1 3 h12)
    (cut3_4_z_10s r 1 h6)
    (cut3_2_z_us r 1 4 h17)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_2_z_up r 3 4)
    (cut4_1_10_us r 2 h8)
    (cut4_3_10_us r 1 h5)
    (cut4_10_z_us r 10 3 h11)
    (cut4_2_10_us r 4 h7)
    (cut2_1_z_us r 4 2 h20)
    (cut2_3_z_us r 4 1 h15)
    (cut2_10_z_us r 4 3 h13)
    (cut2_4_z_10s r 4 h9)

theorem seed25616 (r : Model) : Yes (asgn r) (seeds 25616) :=
  moveClause r 25616 (sparseMask 0x1df028104970527063d066d09a909b509bf09f90b150b4d30cf30d3310b329b329d32f332f535373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6822 r) rfl
  let h8 := neg h (eq6821 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 3 10 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_5_us r 1 h13)
    (cut1_10_5_us r 3 h11)
    (cut1_4_5_10s r h6)
    (cut1_5_z_us r 5 4 h18)
    (cut3_1_z_5s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_4_z_10s r 1 h10)
    (cut3_5_z_us r 1 4 h17)
    (cut10_1_z_up r 3 5)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut4_1_10_5s r h5)
    (cut4_3_10_us r 1 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_5_10_us r 4 h8)
    (cut5_1_z_us r 4 5 h20)
    (cut5_3_z_us r 4 1 h19)
    (cut5_10_z_us r 4 3 h14)
    (cut5_4_z_10s r 4 h7)

theorem seed25617 (r : Model) : Yes (asgn r) (seeds 25617) :=
  moveClause r 25617 (sparseMask 0x1e5029904af05270719074509a909b509c709f90b150b5931113115314b329b329d32f732f936413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h13)
    (cut1_10_6_us r 3 h11)
    (cut1_4_6_10s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut3_1_z_6s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_4_z_10s r 1 h10)
    (cut3_6_z_us r 1 4 h17)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut4_1_10_6s r h5)
    (cut4_3_10_us r 1 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_6_10_us r 4 h8)
    (cut6_1_z_us r 4 6 h20)
    (cut6_3_z_us r 4 1 h19)
    (cut6_10_z_us r 4 3 h14)
    (cut6_4_z_10s r 4 h7)

theorem seed25618 (r : Model) : Yes (asgn r) (seeds 25618) :=
  moveClause r 25618 (sparseMask 0x1eb02af04c5052707df080709a909b509cd09f90b150b63315131553189329b329d32fb32fd37473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h13)
    (cut1_10_7_us r 3 h11)
    (cut1_4_7_10s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut3_1_z_7s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_4_z_10s r 1 h10)
    (cut3_7_z_us r 1 4 h17)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut4_1_10_7s r h5)
    (cut4_3_10_us r 1 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_7_10_us r 4 h8)
    (cut7_1_z_us r 4 7 h20)
    (cut7_3_z_us r 4 1 h19)
    (cut7_10_z_us r 4 3 h14)
    (cut7_4_z_10s r 4 h7)

theorem seed25619 (r : Model) : Yes (asgn r) (seeds 25619) :=
  moveClause r 25619 (sparseMask 0x1f102c304d9052705d8088f08b309a909b509d009f90b150b6b318f319331c3329b329d32ff381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_10_8_us r 3 h10)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut3_1_z_8s r 1 h11)
    (cut3_10_z_us r 1 3 h14)
    (cut3_4_z_10s r 1 h9)
    (cut3_8_z_us r 1 4 h15)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_1_10_8s r h5)
    (cut4_3_10_us r 1 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut4_8_10_us r 4 h7)
    (cut8_1_z_us r 4 8 h18)
    (cut8_3_z_us r 4 1 h17)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed25620 (r : Model) : Yes (asgn r) (seeds 25620) :=
  moveClause r 25620 (sparseMask 0x1f702d404ea05270921093d09a909b509f90b150b7131c731cb31f7329b329d330138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_10_9_us r 3 h10)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut3_1_z_9s r 1 h11)
    (cut3_10_z_us r 1 3 h14)
    (cut3_4_z_10s r 1 h9)
    (cut3_9_z_us r 1 4 h15)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut4_1_10_9s r h5)
    (cut4_3_10_us r 1 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut4_9_10_us r 4 h7)
    (cut9_1_z_up r 4 9 h17)
    (cut9_3_z_up r 4 1 h18)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)

theorem seed25621 (r : Model) : Yes (asgn r) (seeds 25621) :=
  moveClause r 25621 (sparseMask 0x24502f3043f0621099109a909bf09f90a5f0b1530d130d5310d320b320d320f3211322b322d329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h19)
    (cut1_10_z_us r 2 3 h18)
    (cut1_5_z_10s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut3_1_z_us r 1 2 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_5_z_10s r 1 h6)
    (cut3_2_z_5s r 1 h14)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_2_z_up r 3 5)
    (cut5_1_10_us r 2 h10)
    (cut5_3_10_us r 1 h5)
    (cut5_10_z_us r 10 3 h16)
    (cut5_2_10_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_3_5_us r 1 h15)
    (cut2_10_5_us r 3 h13)
    (cut2_5_z_10s r 5 h11)

theorem seed25622 (r : Model) : Yes (asgn r) (seeds 25622) :=
  moveClause r 25622 (sparseMask 0x245043f05090621099109a909bf09f90b150b2530d730db320b320f322f3231329f32a132b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h19)
    (cut1_10_z_us r 4 3 h18)
    (cut1_5_z_10s r 4 h13)
    (cut1_4_z_5s r 4 h15)
    (cut3_1_z_us r 1 4 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_5_z_10s r 1 h9)
    (cut3_4_z_5s r 1 h11)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_4_z_up r 3 5)
    (cut5_1_10_us r 4 h12)
    (cut5_3_10_us r 1 h8)
    (cut5_10_z_us r 10 3 h16)
    (cut5_4_10_us r 5 h5)
    (cut4_1_5_us r 4 h14)
    (cut4_3_5_us r 1 h10)
    (cut4_10_5_us r 3 h7)
    (cut4_5_z_10s r 5 h6)

theorem seed25623 (r : Model) : Yes (asgn r) (seeds 25623) :=
  moveClause r 25623 (sparseMask 0x1e5029904af062106e709a909bf09c709f90b1530e331113115314b3233329f32a1338b338d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h14)
    (cut1_10_6_us r 3 h12)
    (cut1_5_6_10s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut3_1_z_6s r 1 h13)
    (cut3_10_z_us r 1 3 h18)
    (cut3_5_z_10s r 1 h10)
    (cut3_6_z_5s r 1 h11)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_6_z_up r 3 5)
    (cut5_1_10_6s r h5)
    (cut5_3_10_us r 1 h9)
    (cut5_10_z_us r 10 3 h17)
    (cut5_6_10_us r 5 h8)
    (cut6_1_z_us r 5 6 h20)
    (cut6_3_z_us r 5 1 h19)
    (cut6_10_z_us r 5 3 h16)
    (cut6_5_z_10s r 5 h7)

theorem seed25624 (r : Model) : Yes (asgn r) (seeds 25624) :=
  moveClause r 25624 (sparseMask 0x1eb02af04c5062107b109a909bf09cd09f90b1530ed3151315531893235329f32a133913393374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h14)
    (cut1_10_7_us r 3 h12)
    (cut1_5_7_10s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut3_1_z_7s r 1 h13)
    (cut3_10_z_us r 1 3 h18)
    (cut3_5_z_10s r 1 h10)
    (cut3_7_z_5s r 1 h11)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut5_1_10_7s r h5)
    (cut5_3_10_us r 1 h9)
    (cut5_10_z_us r 10 3 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_1_z_us r 5 7 h20)
    (cut7_3_z_us r 5 1 h19)
    (cut7_10_z_us r 5 3 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed25625 (r : Model) : Yes (asgn r) (seeds 25625) :=
  moveClause r 25625 (sparseMask 0x1f102c304d9062106be086509a909bf09d009f90b1530f7318f319331c33237329f32a1339738233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_10_8_us r 3 h11)
    (cut1_5_8_10s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut3_1_z_8s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_5_z_10s r 1 h9)
    (cut3_8_z_5s r 1 h10)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_1_10_8s r h5)
    (cut5_3_10_us r 1 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_8_10_us r 5 h7)
    (cut8_1_z_us r 5 8 h18)
    (cut8_3_z_us r 5 1 h17)
    (cut8_10_z_up r 5 3 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed25626 (r : Model) : Yes (asgn r) (seeds 25626) :=
  moveClause r 25626 (sparseMask 0x1f702d404ea062108fd09a909bf09f90b15310131c731cb31f73239329f32a1339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_10_9_us r 3 h11)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut3_1_z_9s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_5_z_10s r 1 h9)
    (cut3_9_z_5s r 1 h10)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_1_10_9s r h5)
    (cut5_3_10_us r 1 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_1_z_up r 5 9 h17)
    (cut9_3_z_up r 5 1 h18)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed25627 (r : Model) : Yes (asgn r) (seeds 25627) :=
  moveClause r 25627 (sparseMask 0x24502f9043f06ff099109a909c709f90a5f0b1531133117314d3213321532173219323d323f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h19)
    (cut1_10_z_us r 2 3 h18)
    (cut1_6_z_10s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut3_1_z_us r 1 2 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_6_z_10s r 1 h6)
    (cut3_2_z_6s r 1 h14)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_2_z_up r 3 6)
    (cut6_1_10_us r 2 h10)
    (cut6_3_10_us r 1 h5)
    (cut6_10_z_us r 10 3 h16)
    (cut6_2_10_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_3_6_us r 1 h15)
    (cut2_10_6_us r 3 h13)
    (cut2_6_z_10s r 6 h11)

theorem seed25628 (r : Model) : Yes (asgn r) (seeds 25628) :=
  moveClause r 25628 (sparseMask 0x245043f050f06ff099109a909c709f90b150b253119311d321332173241324332a332a532c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq649 r) rfl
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
  fiveTest r.q 1 3 10 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h19)
    (cut1_10_z_us r 4 3 h18)
    (cut1_6_z_10s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut3_1_z_us r 1 4 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_6_z_10s r 1 h9)
    (cut3_4_z_6s r 1 h11)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_4_z_up r 3 6)
    (cut6_1_10_us r 4 h12)
    (cut6_3_10_us r 1 h8)
    (cut6_10_z_us r 10 3 h16)
    (cut6_4_10_us r 6 h5)
    (cut4_1_6_us r 4 h14)
    (cut4_3_6_us r 1 h10)
    (cut4_10_6_us r 3 h7)
    (cut4_6_z_10s r 6 h6)

theorem seed25629 (r : Model) : Yes (asgn r) (seeds 25629) :=
  moveClause r 25629 (sparseMask 0x1df060906ff09a909c709f90b1530cf30d3310b3121312532173245324732a332a5334d338b338d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTest r.q 1 3 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_10_5_us r 3 h16)
    (cut1_6_5_10s r h5)
    (cut1_5_z_6s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_10_z_us r 1 3 h20)
    (cut3_6_z_10s r 1 h10)
    (cut3_5_z_6s r 1 h12)
    (cut10_1_z_up r 3 5)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_5_z_up r 3 6)
    (cut6_1_10_us r 5 h13)
    (cut6_3_10_us r 1 h9)
    (cut6_10_z_us r 10 3 h19)
    (cut6_5_10_us r 6 h6)
    (cut5_1_6_us r 5 h14)
    (cut5_3_6_us r 1 h11)
    (cut5_10_6_us r 3 h8)
    (cut5_6_z_10s r 6 h7)

theorem seed25630 (r : Model) : Yes (asgn r) (seeds 25630) :=
  moveClause r 25630 (sparseMask 0x1eb02af04c506ff07b509a909c709cd09f90b15312d315131553189324932a332a534073409374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h14)
    (cut1_10_7_us r 3 h12)
    (cut1_6_7_10s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut3_1_z_7s r 1 h13)
    (cut3_10_z_us r 1 3 h18)
    (cut3_6_z_10s r 1 h10)
    (cut3_7_z_6s r 1 h11)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_7_z_up r 3 6)
    (cut6_1_10_7s r h5)
    (cut6_3_10_us r 1 h9)
    (cut6_10_z_us r 10 3 h17)
    (cut6_7_10_us r 6 h8)
    (cut7_1_z_us r 6 7 h20)
    (cut7_3_z_us r 6 1 h19)
    (cut7_10_z_us r 6 3 h16)
    (cut7_6_z_10s r 6 h7)

theorem seed25631 (r : Model) : Yes (asgn r) (seeds 25631) :=
  moveClause r 25631 (sparseMask 0x1f702d404ea06ff090109a909c709f90b15314131c731cb31f7324d32a332a5341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_10_9_us r 3 h11)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut3_1_z_9s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut3_6_z_10s r 1 h9)
    (cut3_9_z_6s r 1 h10)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_1_10_9s r h5)
    (cut6_3_10_us r 1 h8)
    (cut6_10_z_us r 10 3 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_1_z_up r 6 9 h17)
    (cut9_3_z_up r 6 1 h18)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed25632 (r : Model) : Yes (asgn r) (seeds 25632) :=
  moveClause r 25632 (sparseMask 0x24502ff043f07c7099109a909cd09f90a5f0b1531533157318b321b321d321f32213251325332a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h19)
    (cut1_10_z_us r 2 3 h18)
    (cut1_7_z_10s r 2 h12)
    (cut1_2_z_7s r 2 h8)
    (cut3_1_z_us r 1 2 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_7_z_10s r 1 h6)
    (cut3_2_z_7s r 1 h14)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut10_2_z_up r 3 7)
    (cut7_1_10_us r 2 h10)
    (cut7_3_10_us r 1 h5)
    (cut7_10_z_us r 10 3 h16)
    (cut7_2_10_us r 7 h9)
    (cut2_1_7_us r 2 h7)
    (cut2_3_7_us r 1 h15)
    (cut2_10_7_us r 3 h13)
    (cut2_7_z_10s r 7 h11)

theorem seed25633 (r : Model) : Yes (asgn r) (seeds 25633) :=
  moveClause r 25633 (sparseMask 0x245043f051507c7099109a909cd09f90b150b253159315d321b321f3255325732a732a932d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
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
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h19)
    (cut1_10_z_us r 4 3 h18)
    (cut1_7_z_10s r 4 h13)
    (cut1_4_z_7s r 4 h15)
    (cut3_1_z_us r 1 4 h20)
    (cut3_10_z_us r 1 3 h17)
    (cut3_7_z_10s r 1 h9)
    (cut3_4_z_7s r 1 h11)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut7_1_10_us r 4 h12)
    (cut7_3_10_us r 1 h8)
    (cut7_10_z_us r 10 3 h16)
    (cut7_4_10_us r 7 h5)
    (cut4_1_7_us r 4 h14)
    (cut4_3_7_us r 1 h10)
    (cut4_10_7_us r 3 h7)
    (cut4_7_z_10s r 7 h6)

theorem seed25634 (r : Model) : Yes (asgn r) (seeds 25634) :=
  moveClause r 25634 (sparseMask 0x1df060f07c709a909cd09f90b1530cf30d3310b31613165321f3259325b32a732a9335f33913393353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTest r.q 1 3 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_10_5_us r 3 h16)
    (cut1_7_5_10s r h5)
    (cut1_5_z_7s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_10_z_us r 1 3 h20)
    (cut3_7_z_10s r 1 h10)
    (cut3_5_z_7s r 1 h12)
    (cut10_1_z_up r 3 5)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut7_1_10_us r 5 h13)
    (cut7_3_10_us r 1 h9)
    (cut7_10_z_us r 10 3 h19)
    (cut7_5_10_us r 7 h6)
    (cut5_1_7_us r 5 h14)
    (cut5_3_7_us r 1 h11)
    (cut5_10_7_us r 3 h8)
    (cut5_7_z_10s r 7 h7)

theorem seed25635 (r : Model) : Yes (asgn r) (seeds 25635) :=
  moveClause r 25635 (sparseMask 0x1e506ed07c709a909cd09f90b1531113115314b3169316d321f325d325f32a732a933e7340734093649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTest r.q 1 3 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h18)
    (cut1_10_6_us r 3 h16)
    (cut1_7_6_10s r h5)
    (cut1_6_z_7s r 6 h15)
    (cut3_1_z_6s r 1 h17)
    (cut3_10_z_us r 1 3 h20)
    (cut3_7_z_10s r 1 h10)
    (cut3_6_z_7s r 1 h12)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut10_6_z_up r 3 7)
    (cut7_1_10_us r 6 h13)
    (cut7_3_10_us r 1 h9)
    (cut7_10_z_us r 10 3 h19)
    (cut7_6_10_us r 7 h6)
    (cut6_1_7_us r 6 h14)
    (cut6_3_7_us r 1 h11)
    (cut6_10_7_us r 3 h8)
    (cut6_7_z_10s r 7 h7)

theorem seed25636 (r : Model) : Yes (asgn r) (seeds 25636) :=
  moveClause r 25636 (sparseMask 0x1f102ac02c304d907c70848086d08ec09a909cd09d009f90b153175318f319331c3326132a732a9382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h11)
    (cut1_10_8_us r 3 h9)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut3_1_z_8s r 1 h10)
    (cut3_10_z_us r 1 3 h14)
    (cut3_7_z_10s r 1 h7)
    (cut3_8_z_7s r 1 h8)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut10_8_z_up r 3 7)
    (cut7_1_10_8p r h17)
    (cut7_3_10_us r 1 h6)
    (cut7_10_z_us r 10 3 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_1_z_us r 7 8 h16)
    (cut8_3_z_us r 7 1 h15)
    (cut8_10_z_up r 7 3 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed25637 (r : Model) : Yes (asgn r) (seeds 25637) :=
  moveClause r 25637 (sparseMask 0x24502c0030503ce043f04d60879099109a909d009f90a5f0b153191319531c5322332253267326932ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h15)
    (cut1_10_z_us r 2 3 h14)
    (cut1_8_z_10s r 2 h9)
    (cut1_2_z_8s r 2 h7)
    (cut3_1_z_us r 1 2 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut3_8_z_10s r 1 h5)
    (cut3_2_z_8s r 1 h11)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut8_1_10_up r 2 h17)
    (cut8_3_10_up r 1 h19)
    (cut8_10_z_up r 10 3 h20)
    (cut8_2_10_up r 8 h18)
    (cut2_1_8_us r 2 h6)
    (cut2_3_8_us r 1 h12)
    (cut2_10_8_us r 3 h10)
    (cut2_8_z_10s r 8 h8)

theorem seed25638 (r : Model) : Yes (asgn r) (seeds 25638) :=
  moveClause r 25638 (sparseMask 0x24502c0043f04d6051b05d80879099109a909d009f90b150b253197319b3223326b326d32ab32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h15)
    (cut1_10_z_us r 4 3 h14)
    (cut1_8_z_10s r 4 h10)
    (cut1_4_z_8s r 4 h12)
    (cut3_1_z_us r 1 4 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut3_8_z_10s r 1 h7)
    (cut3_4_z_8s r 1 h9)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_8_z_up r 3 10)
    (cut10_4_z_up r 3 8)
    (cut8_1_10_up r 4 h17)
    (cut8_3_10_up r 1 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut8_4_10_up r 8 h19)
    (cut4_1_8_us r 4 h11)
    (cut4_3_8_us r 1 h8)
    (cut4_10_8_us r 3 h6)
    (cut4_8_z_10s r 8 h5)

theorem seed25639 (r : Model) : Yes (asgn r) (seeds 25639) :=
  moveClause r 25639 (sparseMask 0x245043f0521090f099109a909f90b150b2531cf31d332273283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h15)
    (cut1_10_z_us r 4 3 h14)
    (cut1_9_z_10s r 4 h10)
    (cut1_4_z_9s r 4 h12)
    (cut3_1_z_us r 1 4 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut3_9_z_10s r 1 h7)
    (cut3_4_z_9s r 1 h9)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut9_1_10_up r 4)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut4_1_9_us r 4 h11)
    (cut4_3_9_us r 1 h8)
    (cut4_10_9_us r 3 h6)
    (cut4_9_z_10s r 9 h5)

theorem seed25640 (r : Model) : Yes (asgn r) (seeds 25640) :=
  moveClause r 25640 (sparseMask 0x1e502990375038f03a70563059905b106550685069b06e7076f0a0d0a8b0b3330e330e53119311d31213125323d323f32af) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6731 r) rfl
  let h7 := neg h (eq6730 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 2 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h11)
    (cut1_2_6_us r 4 h7)
    (cut1_5_6_us r 2 h9)
    (cut1_6_z_5s r 6 h13)
    (cut4_1_z_6s r 1 h10)
    (cut4_2_z_us r 1 4 h23)
    (cut4_5_z_us r 1 2 h16)
    (cut4_6_z_5s r 1 h5)
    (cut2_1_z_6s r 4 h6)
    (cut2_4_z_us r 4 1 h20)
    (cut2_5_z_us r 4 2 h17)
    (cut2_6_z_5s r 4 h12)
    (cut5_1_z_6s r 2 h8)
    (cut5_4_z_us r 2 1 h19)
    (cut5_2_z_us r 2 4 h22)
    (cut5_6_z_us r 2 5 h14)
    (cut6_1_z_us r 5 6 h24)
    (cut6_4_z_us r 5 1 h18)
    (cut6_2_z_us r 5 4 h21)
    (cut6_5_z_us r 5 2 h15)

theorem seed25641 (r : Model) : Yes (asgn r) (seeds 25641) :=
  moveClause r 25641 (sparseMask 0x1eb02af0375038f03bd0563059905c70655068506af07b1082d0a0d0a8b0b3330ed30ef3159315d316131653251325332b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 2 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h11)
    (cut1_2_7_us r 4 h7)
    (cut1_5_7_us r 2 h9)
    (cut1_7_z_5s r 7 h13)
    (cut4_1_z_7s r 1 h10)
    (cut4_2_z_us r 1 4 h23)
    (cut4_5_z_us r 1 2 h16)
    (cut4_7_z_5s r 1 h5)
    (cut2_1_z_7s r 4 h6)
    (cut2_4_z_us r 4 1 h20)
    (cut2_5_z_us r 4 2 h17)
    (cut2_7_z_5s r 4 h12)
    (cut5_1_z_7s r 2 h8)
    (cut5_4_z_us r 2 1 h19)
    (cut5_2_z_us r 2 4 h22)
    (cut5_7_z_us r 2 5 h14)
    (cut7_1_z_us r 5 7 h24)
    (cut7_4_z_us r 5 1 h18)
    (cut7_2_z_us r 5 4 h21)
    (cut7_5_z_us r 5 2 h15)

theorem seed25642 (r : Model) : Yes (asgn r) (seeds 25642) :=
  moveClause r 25642 (sparseMask 0x1f102c3037503bd03d1056305c705db07f3081b084b086d08ef0a0d0aa10b33317531773197319b31af31b33267326932cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6802 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1039 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 4 2 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h11)
    (cut1_2_8_us r 4 h7)
    (cut1_7_8_us r 2 h9)
    (cut1_8_z_7s r 8 h13)
    (cut4_1_z_8s r 1 h10)
    (cut4_2_z_us r 1 4 h23)
    (cut4_7_z_us r 1 2 h16)
    (cut4_8_z_7s r 1 h5)
    (cut2_1_z_8s r 4 h6)
    (cut2_4_z_us r 4 1 h20)
    (cut2_7_z_us r 4 2 h17)
    (cut2_8_z_7s r 4 h12)
    (cut7_1_z_8s r 2 h8)
    (cut7_4_z_us r 2 1 h19)
    (cut7_2_z_us r 2 4 h22)
    (cut7_8_z_us r 2 7 h14)
    (cut8_1_z_us r 7 8 h24)
    (cut8_4_z_us r 7 1 h18)
    (cut8_2_z_us r 7 4 h21)
    (cut8_7_z_us r 7 2 h15)

theorem seed25643 (r : Model) : Yes (asgn r) (seeds 25643) :=
  moveClause r 25643 (sparseMask 0x1f702d4037503bd03e2056305c705ec07f3081b0856090509690a0d0aa10b33317f318131cf31d331e731eb327f328132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 2 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_2_9_us r 4 h7)
    (cut1_7_9_us r 2 h9)
    (cut1_9_z_7s r 9 h13)
    (cut4_1_z_9s r 1 h10)
    (cut4_2_z_us r 1 4 h20)
    (cut4_7_z_us r 1 2 h15)
    (cut4_9_z_7s r 1 h5)
    (cut2_1_z_9s r 4 h6)
    (cut2_4_z_us r 4 1 h18)
    (cut2_7_z_us r 4 2 h16)
    (cut2_9_z_7s r 4 h12)
    (cut7_1_z_9s r 2 h8)
    (cut7_4_z_us r 2 1 h17)
    (cut7_2_z_us r 2 4 h19)
    (cut7_9_z_us r 2 7 h14)
    (cut9_1_z_up r 7 9 h21)
    (cut9_4_z_up r 7 1 h23)
    (cut9_2_z_up r 7 4 h22)
    (cut9_7_z_up r 7 2 h24)

theorem seed25644 (r : Model) : Yes (asgn r) (seeds 25644) :=
  moveClause r 25644 (sparseMask 0x1fd02c0037503d1056305db08a108c5097d09d00a0d0aa90b3331c331c53203320732233297329932e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 2 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_2_10_us r 4 h7)
    (cut1_8_10_us r 2 h8)
    (cut1_10_z_8s r 10 h12)
    (cut4_1_z_10s r 1 h9)
    (cut4_2_z_us r 1 4 h18)
    (cut4_8_z_us r 1 2 h13)
    (cut4_10_z_8s r 1 h5)
    (cut2_1_z_10s r 4 h6)
    (cut2_4_z_us r 4 1 h16)
    (cut2_8_z_us r 4 2 h14)
    (cut2_10_z_8s r 4 h11)
    (cut8_1_z_10p r 2 h19)
    (cut8_4_z_us r 2 1 h15)
    (cut8_2_z_us r 2 4 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_2_z_up r 8 4)
    (cut10_8_z_up r 8 2)

theorem seed25645 (r : Model) : Yes (asgn r) (seeds 25645) :=
  moveClause r 25645 (sparseMask 0x1eb0375056307c7099d09b509cd0a0d0ab30b333159315d3189321b321d321f32213251325332fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 1 4 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h15)
    (cut1_2_7_us r 4 h8)
    (cut1_10_7_us r 2 h13)
    (cut1_7_z_10s r 7 h12)
    (cut4_1_z_7s r 1 h14)
    (cut4_2_z_us r 1 4 h20)
    (cut4_10_z_us r 1 2 h17)
    (cut4_7_z_10s r 1 h6)
    (cut2_1_z_7s r 4 h7)
    (cut2_4_z_us r 4 1 h19)
    (cut2_10_z_us r 4 2 h18)
    (cut2_7_z_10s r 4 h11)
    (cut10_1_z_up r 2 7)
    (cut10_4_z_up r 2 1)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_us r 7 h10)
    (cut7_4_10_us r 1 h5)
    (cut7_2_10_us r 4 h9)
    (cut7_10_z_us r 10 2 h16)

theorem seed25646 (r : Model) : Yes (asgn r) (seeds 25646) :=
  moveClause r 25646 (sparseMask 0x1f102c0037503ce056305d80879099d09b509d00a0d0ab30b333197319b31c3322332253267326932ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h12)
    (cut1_2_8_us r 4 h7)
    (cut1_10_8_us r 2 h10)
    (cut1_8_z_10s r 8 h9)
    (cut4_1_z_8s r 1 h11)
    (cut4_2_z_us r 1 4 h16)
    (cut4_10_z_us r 1 2 h13)
    (cut4_8_z_10s r 1 h5)
    (cut2_1_z_8s r 4 h6)
    (cut2_4_z_us r 4 1 h15)
    (cut2_10_z_us r 4 2 h14)
    (cut2_8_z_10s r 4 h8)
    (cut10_1_z_up r 2 8)
    (cut10_4_z_up r 2 1)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h17)
    (cut8_4_10_up r 1 h19)
    (cut8_2_10_up r 4 h18)
    (cut8_10_z_up r 10 2 h20)

theorem seed25647 (r : Model) : Yes (asgn r) (seeds 25647) :=
  moveClause r 25647 (sparseMask 0x2450267028102f3038f043f047d04970547057f0599063d0655066d06850a0d0a5f0aed0b4130d130d530d930dd322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6552 r) rfl
  let h9 := neg h (eq6550 r) rfl
  let h10 := neg h (eq6548 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq800 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 4 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h17)
    (cut1_3_z_us r 2 4 h20)
    (cut1_5_z_us r 2 3 h14)
    (cut1_2_z_5s r 2 h6)
    (cut4_1_z_us r 1 2 h23)
    (cut4_3_z_us r 1 4 h19)
    (cut4_5_z_us r 1 3 h11)
    (cut4_2_z_5s r 1 h7)
    (cut3_1_z_us r 4 2 h24)
    (cut3_4_z_us r 4 1 h16)
    (cut3_5_z_us r 4 3 h12)
    (cut3_2_z_5s r 4 h9)
    (cut5_1_z_us r 3 2 h22)
    (cut5_4_z_us r 3 1 h15)
    (cut5_3_z_us r 3 4 h18)
    (cut5_2_z_us r 3 5 h21)
    (cut2_1_5_us r 2 h5)
    (cut2_4_5_us r 1 h8)
    (cut2_3_5_us r 4 h10)
    (cut2_5_z_us r 5 3 h13)

theorem seed25648 (r : Model) : Yes (asgn r) (seeds 25648) :=
  moveClause r 25648 (sparseMask 0x1e50299047d049704af057f059905b1066d0685069b06e7076f0a0d0aed0b4130e3311131153119311d31213125323332af) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6725 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6586 r) rfl
  let h10 := neg h (eq6584 r) rfl
  let h11 := neg h (eq6582 r) rfl
  let h12 := neg h (eq6580 r) rfl
  let h13 := neg h (eq6557 r) rfl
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
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h10)
    (cut1_3_6_us r 4 h12)
    (cut1_5_6_us r 3 h8)
    (cut1_6_z_5s r 6 h13)
    (cut4_1_z_6s r 1 h9)
    (cut4_3_z_us r 1 4 h23)
    (cut4_5_z_us r 1 3 h16)
    (cut4_6_z_5s r 1 h5)
    (cut3_1_z_6s r 4 h11)
    (cut3_4_z_us r 4 1 h20)
    (cut3_5_z_us r 4 3 h17)
    (cut3_6_z_5s r 4 h6)
    (cut5_1_z_6s r 3 h7)
    (cut5_4_z_us r 3 1 h19)
    (cut5_3_z_us r 3 4 h22)
    (cut5_6_z_us r 3 5 h14)
    (cut6_1_z_us r 5 6 h24)
    (cut6_4_z_us r 5 1 h18)
    (cut6_3_z_us r 5 4 h21)
    (cut6_5_z_us r 5 3 h15)

theorem seed25649 (r : Model) : Yes (asgn r) (seeds 25649) :=
  moveClause r 25649 (sparseMask 0x1eb02af047d049704c5057f059905c7066d068506af07b1082d0a0d0aed0b4130ed315131553159315d31613165323532b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6726 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6562 r) rfl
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
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h10)
    (cut1_3_7_us r 4 h12)
    (cut1_5_7_us r 3 h8)
    (cut1_7_z_5s r 7 h13)
    (cut4_1_z_7s r 1 h9)
    (cut4_3_z_us r 1 4 h23)
    (cut4_5_z_us r 1 3 h16)
    (cut4_7_z_5s r 1 h5)
    (cut3_1_z_7s r 4 h11)
    (cut3_4_z_us r 4 1 h20)
    (cut3_5_z_us r 4 3 h17)
    (cut3_7_z_5s r 4 h6)
    (cut5_1_z_7s r 3 h7)
    (cut5_4_z_us r 3 1 h19)
    (cut5_3_z_us r 3 4 h22)
    (cut5_7_z_us r 3 5 h14)
    (cut7_1_z_us r 5 7 h24)
    (cut7_4_z_us r 5 1 h18)
    (cut7_3_z_us r 5 4 h21)
    (cut7_5_z_us r 5 3 h15)

theorem seed25650 (r : Model) : Yes (asgn r) (seeds 25650) :=
  moveClause r 25650 (sparseMask 0x1f102c3047d049704d9057f059905db066d068506c1086508d50a0d0aed0b4130f7318f31933197319b319f31a3323732b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6789 r) rfl
  let h6 := neg h (eq6727 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6567 r) rfl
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
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 4 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h10)
    (cut1_3_8_us r 4 h12)
    (cut1_5_8_us r 3 h8)
    (cut1_8_z_5s r 8 h13)
    (cut4_1_z_8s r 1 h9)
    (cut4_3_z_us r 1 4 h23)
    (cut4_5_z_us r 1 3 h16)
    (cut4_8_z_5s r 1 h5)
    (cut3_1_z_8s r 4 h11)
    (cut3_4_z_us r 4 1 h20)
    (cut3_5_z_us r 4 3 h17)
    (cut3_8_z_5s r 4 h6)
    (cut5_1_z_8s r 3 h7)
    (cut5_4_z_us r 3 1 h19)
    (cut5_3_z_us r 3 4 h22)
    (cut5_8_z_us r 3 5 h14)
    (cut8_1_z_us r 5 8 h24)
    (cut8_4_z_us r 5 1 h18)
    (cut8_3_z_us r 5 4 h21)
    (cut8_5_z_us r 5 3 h15)

theorem seed25651 (r : Model) : Yes (asgn r) (seeds 25651) :=
  moveClause r 25651 (sparseMask 0x1fd047d0497057f0599066d0685097109bf0a0d0aed0b41310b31fb31ff32033207320b320f323b32b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6729 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 4 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_3_10_us r 4 h12)
    (cut1_5_10_us r 3 h8)
    (cut1_10_z_5s r 10 h13)
    (cut4_1_z_10s r 1 h9)
    (cut4_3_z_us r 1 4 h20)
    (cut4_5_z_us r 1 3 h15)
    (cut4_10_z_5s r 1 h5)
    (cut3_1_z_10s r 4 h11)
    (cut3_4_z_us r 4 1 h18)
    (cut3_5_z_us r 4 3 h16)
    (cut3_10_z_5s r 4 h6)
    (cut5_1_z_10s r 3 h7)
    (cut5_4_z_us r 3 1 h17)
    (cut5_3_z_us r 3 4 h19)
    (cut5_10_z_us r 3 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_3_z_up r 5 4)
    (cut10_5_z_up r 5 3)

theorem seed25652 (r : Model) : Yes (asgn r) (seeds 25652) :=
  moveClause r 25652 (sparseMask 0x1e502af047d04c5057f05c706ed07810807081b083d0a0d0b030b41311131153119311d312d3169316d325d325f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h13)
    (cut1_3_6_us r 4 h15)
    (cut1_7_6_us r 3 h11)
    (cut1_6_z_7s r 6 h10)
    (cut4_1_z_6s r 1 h12)
    (cut4_3_z_us r 1 4 h23)
    (cut4_7_z_us r 1 3 h17)
    (cut4_6_z_7s r 1 h6)
    (cut3_1_z_6s r 4 h14)
    (cut3_4_z_us r 4 1 h21)
    (cut3_7_z_us r 4 3 h18)
    (cut3_6_z_7s r 4 h8)
    (cut7_1_z_us r 3 6 h24)
    (cut7_4_z_us r 3 1 h20)
    (cut7_3_z_us r 3 4 h22)
    (cut7_6_z_us r 3 7 h19)
    (cut6_1_7_us r 6 h9)
    (cut6_4_7_us r 1 h5)
    (cut6_3_7_us r 4 h7)
    (cut6_7_z_us r 7 3 h16)

theorem seed25653 (r : Model) : Yes (asgn r) (seeds 25653) :=
  moveClause r 25653 (sparseMask 0x1eb02c3047d04d9057f05db07bb084b08b308c508ef0a0d0b0b0b41315131553159315d317531af31b33277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 4 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_3_7_us r 4 h15)
    (cut1_8_7_us r 3 h11)
    (cut1_7_z_8s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_3_z_us r 1 4 h23)
    (cut4_8_z_us r 1 3 h17)
    (cut4_7_z_8s r 1 h6)
    (cut3_1_z_7s r 4 h14)
    (cut3_4_z_us r 4 1 h21)
    (cut3_8_z_us r 4 3 h18)
    (cut3_7_z_8s r 4 h8)
    (cut8_1_z_us r 3 7 h24)
    (cut8_4_z_us r 3 1 h20)
    (cut8_3_z_us r 3 4 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut7_1_8_us r 7 h9)
    (cut7_4_8_us r 1 h5)
    (cut7_3_8_us r 4 h7)
    (cut7_8_z_us r 8 3 h16)

theorem seed25654 (r : Model) : Yes (asgn r) (seeds 25654) :=
  moveClause r 25654 (sparseMask 0x1e502d4047d04ea057f05ec06f9079e093d094b09610a0d0b110b41311131153119311d314131df31e3328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6604 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 4 3 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h13)
    (cut1_3_6_us r 4 h15)
    (cut1_9_6_us r 3 h11)
    (cut1_6_z_9s r 6 h10)
    (cut4_1_z_6s r 1 h12)
    (cut4_3_z_us r 1 4 h20)
    (cut4_9_z_us r 1 3 h17)
    (cut4_6_z_9s r 1 h6)
    (cut3_1_z_6s r 4 h14)
    (cut3_4_z_us r 4 1 h19)
    (cut3_9_z_us r 4 3 h18)
    (cut3_6_z_9s r 4 h8)
    (cut9_1_z_up r 3 6 h21)
    (cut9_4_z_up r 3 1 h23)
    (cut9_3_z_up r 3 4 h22)
    (cut9_6_z_up r 3 9 h24)
    (cut6_1_9_us r 6 h9)
    (cut6_4_9_us r 1 h5)
    (cut6_3_9_us r 4 h7)
    (cut6_9_z_us r 9 3 h16)

theorem seed25655 (r : Model) : Yes (asgn r) (seeds 25655) :=
  moveClause r 25655 (sparseMask 0x1eb02d4047d04ea057f05ec07c10856093d094b09690a0d0b110b41315131553159315d317f31e731eb328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_3_7_us r 4 h15)
    (cut1_9_7_us r 3 h11)
    (cut1_7_z_9s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_3_z_us r 1 4 h20)
    (cut4_9_z_us r 1 3 h17)
    (cut4_7_z_9s r 1 h6)
    (cut3_1_z_7s r 4 h14)
    (cut3_4_z_us r 4 1 h19)
    (cut3_9_z_us r 4 3 h18)
    (cut3_7_z_9s r 4 h8)
    (cut9_1_z_up r 3 7 h21)
    (cut9_4_z_up r 3 1 h23)
    (cut9_3_z_up r 3 4 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_1_9_us r 7 h9)
    (cut7_4_9_us r 1 h5)
    (cut7_3_9_us r 4 h7)
    (cut7_9_z_us r 9 3 h16)

theorem seed25656 (r : Model) : Yes (asgn r) (seeds 25656) :=
  moveClause r 25656 (sparseMask 0x1f102c202d4047d04d804ea057f05da05ec087308f6093d094b096e0a0d0b110b41318f31933197319b31bb31ef329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 3 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h10)
    (cut1_3_8_us r 4 h12)
    (cut1_9_8_us r 3 h8)
    (cut1_8_z_9s r 8 h7)
    (cut4_1_z_8s r 1 h9)
    (cut4_3_z_us r 1 4 h16)
    (cut4_9_z_us r 1 3 h13)
    (cut4_8_z_9s r 1 h5)
    (cut3_1_z_8s r 4 h11)
    (cut3_4_z_us r 4 1 h15)
    (cut3_9_z_us r 4 3 h14)
    (cut3_8_z_9s r 4 h6)
    (cut9_1_z_up r 3 8 h18)
    (cut9_4_z_up r 3 1 h22)
    (cut9_3_z_up r 3 4 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_1_9_up r 8 h17)
    (cut8_4_9_up r 1 h21)
    (cut8_3_9_up r 4 h19)
    (cut8_9_z_up r 9 3 h24)

theorem seed25657 (r : Model) : Yes (asgn r) (seeds 25657) :=
  moveClause r 25657 (sparseMask 0x24502670311043f047d0547057f0991099d09a909b50a0d0a5f0b150b4131fd32013205320932973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq394 r) rfl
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
  fiveTest r.q 1 4 3 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h16)
    (cut1_3_z_us r 2 4 h18)
    (cut1_10_z_us r 2 3 h14)
    (cut1_2_z_10s r 2 h6)
    (cut4_1_z_us r 1 2 h19)
    (cut4_3_z_us r 1 4 h17)
    (cut4_10_z_us r 1 3 h11)
    (cut4_2_z_10s r 1 h7)
    (cut3_1_z_us r 4 2 h20)
    (cut3_4_z_us r 4 1 h15)
    (cut3_10_z_us r 4 3 h12)
    (cut3_2_z_10s r 4 h9)
    (cut10_1_z_up r 3 2)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_2_z_up r 3 10)
    (cut2_1_10_us r 2 h5)
    (cut2_4_10_us r 1 h8)
    (cut2_3_10_us r 4 h10)
    (cut2_10_z_us r 10 3 h13)

theorem seed25658 (r : Model) : Yes (asgn r) (seeds 25658) :=
  moveClause r 25658 (sparseMask 0x1df047d057f062109a909b509bf0a0d0b150b4130cf30d330d730db310b320b320f329f32a132f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 4 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h13)
    (cut1_3_5_us r 4 h15)
    (cut1_10_5_us r 3 h11)
    (cut1_5_z_10s r 5 h10)
    (cut4_1_z_5s r 1 h12)
    (cut4_3_z_us r 1 4 h20)
    (cut4_10_z_us r 1 3 h17)
    (cut4_5_z_10s r 1 h6)
    (cut3_1_z_5s r 4 h14)
    (cut3_4_z_us r 4 1 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_5_z_10s r 4 h8)
    (cut10_1_z_up r 3 5)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut5_1_10_us r 5 h9)
    (cut5_4_10_us r 1 h5)
    (cut5_3_10_us r 4 h7)
    (cut5_10_z_us r 10 3 h16)

theorem seed25659 (r : Model) : Yes (asgn r) (seeds 25659) :=
  moveClause r 25659 (sparseMask 0x1e5047d057f06ff09a909b509c70a0d0b150b41311131153119311d314b3213321732a332a532f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 4 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h13)
    (cut1_3_6_us r 4 h15)
    (cut1_10_6_us r 3 h11)
    (cut1_6_z_10s r 6 h10)
    (cut4_1_z_6s r 1 h12)
    (cut4_3_z_us r 1 4 h20)
    (cut4_10_z_us r 1 3 h17)
    (cut4_6_z_10s r 1 h6)
    (cut3_1_z_6s r 4 h14)
    (cut3_4_z_us r 4 1 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_6_z_10s r 4 h8)
    (cut10_1_z_up r 3 6)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut6_1_10_us r 6 h9)
    (cut6_4_10_us r 1 h5)
    (cut6_3_10_us r 4 h7)
    (cut6_10_z_us r 10 3 h16)

theorem seed25660 (r : Model) : Yes (asgn r) (seeds 25660) :=
  moveClause r 25660 (sparseMask 0x1eb047d057f07c709a909b509cd0a0d0b150b41315131553159315d3189321b321f32a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 4 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_3_7_us r 4 h15)
    (cut1_10_7_us r 3 h11)
    (cut1_7_z_10s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_3_z_us r 1 4 h20)
    (cut4_10_z_us r 1 3 h17)
    (cut4_7_z_10s r 1 h6)
    (cut3_1_z_7s r 4 h14)
    (cut3_4_z_us r 4 1 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_7_z_10s r 4 h8)
    (cut10_1_z_up r 3 7)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut7_1_10_us r 7 h9)
    (cut7_4_10_us r 1 h5)
    (cut7_3_10_us r 4 h7)
    (cut7_10_z_us r 10 3 h16)

theorem seed25661 (r : Model) : Yes (asgn r) (seeds 25661) :=
  moveClause r 25661 (sparseMask 0x1f102c0047d04d6057f05d8087909a909b509d00a0d0b150b41318f31933197319b31c3322332ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h10)
    (cut1_3_8_us r 4 h12)
    (cut1_10_8_us r 3 h8)
    (cut1_8_z_10s r 8 h7)
    (cut4_1_z_8s r 1 h9)
    (cut4_3_z_us r 1 4 h16)
    (cut4_10_z_us r 1 3 h13)
    (cut4_8_z_10s r 1 h5)
    (cut3_1_z_8s r 4 h11)
    (cut3_4_z_us r 4 1 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_8_z_10s r 4 h6)
    (cut10_1_z_up r 3 8)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h17)
    (cut8_4_10_up r 1 h19)
    (cut8_3_10_up r 4 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed25662 (r : Model) : Yes (asgn r) (seeds 25662) :=
  moveClause r 25662 (sparseMask 0x1f7047d057f090f09a909b50a0d0b150b4131c731cb31cf31d331f7322732ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  fiveTest r.q 1 4 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_9_us r 1 h10)
    (cut1_3_9_us r 4 h12)
    (cut1_10_9_us r 3 h8)
    (cut1_9_z_10s r 9 h7)
    (cut4_1_z_9s r 1 h9)
    (cut4_3_z_us r 1 4 h16)
    (cut4_10_z_us r 1 3 h13)
    (cut4_9_z_10s r 1 h5)
    (cut3_1_z_9s r 4 h11)
    (cut3_4_z_us r 4 1 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_9_z_10s r 4 h6)
    (cut10_1_z_up r 3 9)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)

theorem seed25663 (r : Model) : Yes (asgn r) (seeds 25663) :=
  moveClause r 25663 (sparseMask 0x1f702d402f3038f03e2059905ec0655068506d00921094b09570a0d0aaf0b4d30d930dd310331cf31d331d731db351b351d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7098 r) rfl
  let h6 := neg h (eq7097 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 4 5 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h10)
    (cut1_5_9_us r 4 h8)
    (cut1_2_9_5s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut4_1_z_9s r 1 h9)
    (cut4_5_z_us r 1 4 h17)
    (cut4_2_z_5s r 1 h12)
    (cut4_9_z_us r 1 2 h15)
    (cut5_1_z_9s r 4 h7)
    (cut5_4_z_us r 4 1 h19)
    (cut5_2_z_us r 4 5 h20)
    (cut5_9_z_us r 4 2 h14)
    (cut2_1_5_9s r h5)
    (cut2_4_5_us r 1 h13)
    (cut2_5_z_us r 5 4 h18)
    (cut2_9_5_us r 2 h11)
    (cut9_1_z_up r 2 9 h21)
    (cut9_4_z_up r 2 1 h23)
    (cut9_5_z_up r 2 4 h24)
    (cut9_2_z_up r 2 5 h22)

theorem seed25664 (r : Model) : Yes (asgn r) (seeds 25664) :=
  moveClause r 25664 (sparseMask 0x1fd02f3038f059906550685099109b509bf0a0d0ab30b4d30d930dd310d32033207320b320f352f3531) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7108 r) rfl
  let h6 := neg h (eq7107 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 4 5 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_5_10_us r 4 h8)
    (cut1_2_10_5s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut4_1_z_10s r 1 h9)
    (cut4_5_z_us r 1 4 h17)
    (cut4_2_z_5s r 1 h12)
    (cut4_10_z_us r 1 2 h15)
    (cut5_1_z_10s r 4 h7)
    (cut5_4_z_us r 4 1 h19)
    (cut5_2_z_us r 4 5 h20)
    (cut5_10_z_us r 4 2 h14)
    (cut2_1_5_10s r h5)
    (cut2_4_5_us r 1 h13)
    (cut2_5_z_us r 5 4 h18)
    (cut2_10_5_us r 2 h11)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_5_z_up r 2 4)
    (cut10_2_z_up r 2 5)

theorem seed25665 (r : Model) : Yes (asgn r) (seeds 25665) :=
  moveClause r 25665 (sparseMask 0x2670281031105470599063d0685097109bf0a0d0a5f0b4d310b310d32053209320d32113297329932b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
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
  fiveTest r.q 1 4 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h18)
    (cut1_5_z_us r 2 4 h16)
    (cut1_10_z_5s r 2 h13)
    (cut1_2_z_10s r 2 h7)
    (cut4_1_z_us r 1 2 h20)
    (cut4_5_z_us r 1 4 h15)
    (cut4_10_z_5s r 1 h5)
    (cut4_2_z_10s r 1 h10)
    (cut5_1_z_us r 4 2 h19)
    (cut5_4_z_us r 4 1 h17)
    (cut5_10_z_us r 4 5 h14)
    (cut5_2_z_10s r 4 h8)
    (cut10_1_z_up r 5 2)
    (cut10_4_z_up r 5 1)
    (cut10_5_z_up r 5 4)
    (cut10_2_z_up r 5 10)
    (cut2_1_10_us r 2 h6)
    (cut2_4_10_us r 1 h11)
    (cut2_5_10_us r 4 h9)
    (cut2_10_z_5s r 10 h12)

theorem seed25666 (r : Model) : Yes (asgn r) (seeds 25666) :=
  moveClause r 25666 (sparseMask 0x2670281041f05470599063d0685097109bf0a0d0ac30b4d310b31fb31ff323b329b329d329f32a132b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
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
  fiveTest r.q 1 4 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h18)
    (cut1_5_z_us r 3 4 h16)
    (cut1_10_z_5s r 3 h13)
    (cut1_3_z_10s r 3 h12)
    (cut4_1_z_us r 1 3 h20)
    (cut4_5_z_us r 1 4 h15)
    (cut4_10_z_5s r 1 h5)
    (cut4_3_z_10s r 1 h8)
    (cut5_1_z_us r 4 3 h19)
    (cut5_4_z_us r 4 1 h17)
    (cut5_10_z_us r 4 5 h14)
    (cut5_3_z_10s r 4 h6)
    (cut10_1_z_up r 5 3)
    (cut10_4_z_up r 5 1)
    (cut10_5_z_up r 5 4)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h11)
    (cut3_4_10_us r 1 h9)
    (cut3_5_10_us r 4 h7)
    (cut3_10_z_5s r 10 h10)

theorem seed25667 (r : Model) : Yes (asgn r) (seeds 25667) :=
  moveClause r 25667 (sparseMask 0x1df0281029902f903a7059905b1063d0685069b072f075b076f0a0d0a8b0b5930d730db30e3311b311f3123312734df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7068 r) rfl
  let h6 := neg h (eq7067 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6587 r) rfl
  let h10 := neg h (eq6585 r) rfl
  let h11 := neg h (eq6557 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 4 6 2 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_5_us r 1 h13)
    (cut1_6_5_us r 4 h11)
    (cut1_2_5_6s r h6)
    (cut1_5_z_us r 5 2 h19)
    (cut4_1_z_5s r 1 h12)
    (cut4_6_z_us r 1 4 h15)
    (cut4_2_z_6s r 1 h9)
    (cut4_5_z_us r 1 2 h18)
    (cut6_1_z_us r 4 5 h23)
    (cut6_4_z_us r 4 1 h20)
    (cut6_2_z_us r 4 6 h22)
    (cut6_5_z_us r 4 2 h17)
    (cut2_1_6_5s r h5)
    (cut2_4_6_us r 1 h10)
    (cut2_6_z_us r 6 4 h16)
    (cut2_5_6_us r 2 h8)
    (cut5_1_z_us r 2 5 h24)
    (cut5_4_z_us r 2 1 h21)
    (cut5_6_z_us r 2 4 h14)
    (cut5_2_z_6s r 2 h7)

theorem seed25668 (r : Model) : Yes (asgn r) (seeds 25668) :=
  moveClause r 25668 (sparseMask 0x1fd02f903a705b1072f075b099109b509c70a0d0ab30b59311b311f314d32033207321332173639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 4 6 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_6_10_us r 4 h8)
    (cut1_2_10_6s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut4_1_z_10s r 1 h9)
    (cut4_6_z_us r 1 4 h17)
    (cut4_2_z_6s r 1 h12)
    (cut4_10_z_us r 1 2 h15)
    (cut6_1_z_10s r 4 h7)
    (cut6_4_z_us r 4 1 h19)
    (cut6_2_z_us r 4 6 h20)
    (cut6_10_z_us r 4 2 h14)
    (cut2_1_6_10s r h5)
    (cut2_4_6_us r 1 h13)
    (cut2_6_z_us r 6 4 h18)
    (cut2_10_6_us r 2 h11)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_6_z_up r 2 4)
    (cut10_2_z_up r 2 6)

theorem seed25669 (r : Model) : Yes (asgn r) (seeds 25669) :=
  moveClause r 25669 (sparseMask 0x267029902f303a7054705b10609069b0719075b076f0a0d0a5f0b5930d930dd30e53121312331253127322b322d32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6591 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6588 r) rfl
  let h13 := neg h (eq6558 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h21)
    (cut1_6_z_us r 2 4 h18)
    (cut1_5_z_6s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut4_1_z_us r 1 2 h24)
    (cut4_6_z_us r 1 4 h17)
    (cut4_5_z_6s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut6_1_z_us r 4 2 h23)
    (cut6_4_z_us r 4 1 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_2_z_us r 4 5 h22)
    (cut5_1_6_us r 2 h10)
    (cut5_4_6_us r 1 h5)
    (cut5_6_z_us r 6 4 h16)
    (cut5_2_6_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_6_5_us r 4 h13)
    (cut2_5_z_6s r 5 h11)

theorem seed25670 (r : Model) : Yes (asgn r) (seeds 25670) :=
  moveClause r 25670 (sparseMask 0x1eb02af05b105c70609069b06af075b076f078107b1083d0a0d0b5930ed3159315d3169316d32b132b932bb334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_6_7_us r 4 h12)
    (cut1_5_7_6s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_6_z_us r 1 4 h19)
    (cut4_5_z_6s r 1 h9)
    (cut4_7_z_5s r 1 h10)
    (cut6_1_z_7s r 4 h11)
    (cut6_4_z_us r 4 1 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_7_z_us r 4 5 h16)
    (cut5_1_6_7s r h5)
    (cut5_4_6_us r 1 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_1_z_us r 5 7 h24)
    (cut7_4_z_us r 5 1 h22)
    (cut7_6_z_us r 5 4 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed25671 (r : Model) : Yes (asgn r) (seeds 25671) :=
  moveClause r 25671 (sparseMask 0x1f102c305b105db0609069b06c1075b076f0791086508e30a0d0b5930f73197319b31a731ab32b332b932bb33453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6649 r) rfl
  let h14 := neg h (eq6647 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 4 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h14)
    (cut1_6_8_us r 4 h12)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut4_1_z_8s r 1 h13)
    (cut4_6_z_us r 1 4 h19)
    (cut4_5_z_6s r 1 h9)
    (cut4_8_z_5s r 1 h10)
    (cut6_1_z_8s r 4 h11)
    (cut6_4_z_us r 4 1 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_8_z_us r 4 5 h16)
    (cut5_1_6_8s r h5)
    (cut5_4_6_us r 1 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_1_z_us r 5 8 h24)
    (cut8_4_z_us r 5 1 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed25672 (r : Model) : Yes (asgn r) (seeds 25672) :=
  moveClause r 25672 (sparseMask 0x1fd05b10609069b075b076f097109c70a0d0b59310b320332073213321732b732b932bb334d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 1 4 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h14)
    (cut1_6_10_us r 4 h12)
    (cut1_5_10_6s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut4_1_z_10s r 1 h13)
    (cut4_6_z_us r 1 4 h18)
    (cut4_5_z_6s r 1 h9)
    (cut4_10_z_5s r 1 h10)
    (cut6_1_z_10s r 4 h11)
    (cut6_4_z_us r 4 1 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_10_z_us r 4 5 h16)
    (cut5_1_6_10s r h5)
    (cut5_4_6_us r 1 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut5_10_6_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_6_z_up r 5 4)
    (cut10_5_z_up r 5 6)

theorem seed25673 (r : Model) : Yes (asgn r) (seeds 25673) :=
  moveClause r 25673 (sparseMask 0x1df029902af05b105c7060f06af075b078107b5083d0a0d0b5930d730db30e33161316532bd32c532c733413351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h16)
    (cut1_6_5_us r 4 h14)
    (cut1_7_5_6s r h5)
    (cut1_5_z_7s r 5 h13)
    (cut4_1_z_5s r 1 h15)
    (cut4_6_z_us r 1 4 h19)
    (cut4_7_z_6s r 1 h11)
    (cut4_5_z_7s r 1 h10)
    (cut6_1_z_us r 4 5 h24)
    (cut6_4_z_us r 4 1 h22)
    (cut6_7_z_us r 4 6 h17)
    (cut6_5_z_7s r 4 h6)
    (cut7_1_z_us r 6 5 h23)
    (cut7_4_z_us r 6 1 h21)
    (cut7_6_z_us r 6 4 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_1_7_us r 5 h12)
    (cut5_4_7_us r 1 h9)
    (cut5_6_7_us r 4 h7)
    (cut5_7_z_6s r 7 h8)

theorem seed25674 (r : Model) : Yes (asgn r) (seeds 25674) :=
  moveClause r 25674 (sparseMask 0x1fd05b105c7075b078107b5083d097909cd0a0d0b5931893203320732133217321f32bd32d133e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6794 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 1 4 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_6_10_us r 4 h11)
    (cut1_7_10_6s r h5)
    (cut1_10_z_7s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_6_z_us r 1 4 h18)
    (cut4_7_z_6s r 1 h8)
    (cut4_10_z_7s r 1 h7)
    (cut6_1_z_10s r 4 h10)
    (cut6_4_z_us r 4 1 h20)
    (cut6_7_z_us r 4 6 h16)
    (cut6_10_z_7s r 4 h6)
    (cut7_1_z_10s r 6 h9)
    (cut7_4_z_us r 6 1 h19)
    (cut7_6_z_us r 6 4 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_6_z_up r 7 4)
    (cut10_7_z_up r 7 6)

theorem seed25675 (r : Model) : Yes (asgn r) (seeds 25675) :=
  moveClause r 25675 (sparseMask 0x1eb02d405b105ec075b079e07c108560901096109690a0d0b593159315d3169316d31e731eb32c132eb32ed33f933fb3609) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7216 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6618 r) rfl
  let h16 := neg h (eq6616 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h16)
    (cut1_6_7_us r 4 h14)
    (cut1_9_7_6s r h5)
    (cut1_7_z_9s r 7 h12)
    (cut4_1_z_7s r 1 h15)
    (cut4_6_z_us r 1 4 h19)
    (cut4_9_z_6s r 1 h10)
    (cut4_7_z_9s r 1 h9)
    (cut6_1_z_7s r 4 h13)
    (cut6_4_z_us r 4 1 h20)
    (cut6_9_z_us r 4 6 h18)
    (cut6_7_z_9s r 4 h7)
    (cut9_1_z_up r 6 7 h21)
    (cut9_4_z_up r 6 1 h22)
    (cut9_6_z_up r 6 4 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_1_9_us r 7 h11)
    (cut7_4_9_us r 1 h8)
    (cut7_6_9_us r 4 h6)
    (cut7_9_z_us r 9 6 h17)

theorem seed25676 (r : Model) : Yes (asgn r) (seeds 25676) :=
  moveClause r 25676 (sparseMask 0x26702990311054705b10719075b097509c70a0d0a5f0b59314b314d32053209321532193297329932c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6797 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h18)
    (cut1_6_z_us r 2 4 h16)
    (cut1_10_z_6s r 2 h13)
    (cut1_2_z_10s r 2 h7)
    (cut4_1_z_us r 1 2 h20)
    (cut4_6_z_us r 1 4 h15)
    (cut4_10_z_6s r 1 h5)
    (cut4_2_z_10s r 1 h10)
    (cut6_1_z_us r 4 2 h19)
    (cut6_4_z_us r 4 1 h17)
    (cut6_10_z_us r 4 6 h14)
    (cut6_2_z_10s r 4 h8)
    (cut10_1_z_up r 6 2)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)
    (cut10_2_z_up r 6 10)
    (cut2_1_10_us r 2 h6)
    (cut2_4_10_us r 1 h11)
    (cut2_6_10_us r 4 h9)
    (cut2_10_z_6s r 10 h12)

theorem seed25677 (r : Model) : Yes (asgn r) (seeds 25677) :=
  moveClause r 25677 (sparseMask 0x1df029905b10621075b097509c70a0d0b5930d730db30e3320b320f32c332f332f5334d338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h16)
    (cut1_6_5_us r 4 h14)
    (cut1_10_5_6s r h5)
    (cut1_5_z_10s r 5 h13)
    (cut4_1_z_5s r 1 h15)
    (cut4_6_z_us r 1 4 h18)
    (cut4_10_z_6s r 1 h11)
    (cut4_5_z_10s r 1 h10)
    (cut6_1_z_us r 4 5 h20)
    (cut6_4_z_us r 4 1 h19)
    (cut6_10_z_us r 4 6 h17)
    (cut6_5_z_10s r 4 h6)
    (cut10_1_z_up r 6 5)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)
    (cut10_5_z_up r 6 10)
    (cut5_1_10_us r 5 h12)
    (cut5_4_10_us r 1 h9)
    (cut5_6_10_us r 4 h7)
    (cut5_10_z_6s r 10 h8)

theorem seed25678 (r : Model) : Yes (asgn r) (seeds 25678) :=
  moveClause r 25678 (sparseMask 0x1eb05b1075b07c7097509c709cd0a0d0b593159315d3169316d321b321f32c332fb32fd34073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6618 r) rfl
  let h16 := neg h (eq6616 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 1 4 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h16)
    (cut1_6_7_us r 4 h14)
    (cut1_10_7_6s r h5)
    (cut1_7_z_10s r 7 h12)
    (cut4_1_z_7s r 1 h15)
    (cut4_6_z_us r 1 4 h19)
    (cut4_10_z_6s r 1 h10)
    (cut4_7_z_10s r 1 h9)
    (cut6_1_z_7s r 4 h13)
    (cut6_4_z_us r 4 1 h20)
    (cut6_10_z_us r 4 6 h18)
    (cut6_7_z_10s r 4 h7)
    (cut10_1_z_up r 6 7)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h11)
    (cut7_4_10_us r 1 h8)
    (cut7_6_10_us r 4 h6)
    (cut7_10_z_us r 10 6 h17)

theorem seed25679 (r : Model) : Yes (asgn r) (seeds 25679) :=
  moveClause r 25679 (sparseMask 0x1df028102af02ff03bd059905c7063d068506af07f3081b082d0a0d0a8b0b6330d730db30ed315b315f3163316734f334f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7078 r) rfl
  let h6 := neg h (eq7077 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6619 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6562 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 4 7 2 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_5_us r 1 h13)
    (cut1_7_5_us r 4 h11)
    (cut1_2_5_7s r h6)
    (cut1_5_z_us r 5 2 h19)
    (cut4_1_z_5s r 1 h12)
    (cut4_7_z_us r 1 4 h15)
    (cut4_2_z_7s r 1 h9)
    (cut4_5_z_us r 1 2 h18)
    (cut7_1_z_us r 4 5 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_5_z_us r 4 2 h17)
    (cut2_1_7_5s r h5)
    (cut2_4_7_us r 1 h10)
    (cut2_7_z_us r 7 4 h16)
    (cut2_5_7_us r 2 h8)
    (cut5_1_z_us r 2 5 h24)
    (cut5_4_z_us r 2 1 h21)
    (cut5_7_z_us r 2 4 h14)
    (cut5_2_z_7s r 2 h7)

theorem seed25680 (r : Model) : Yes (asgn r) (seeds 25680) :=
  moveClause r 25680 (sparseMask 0x1e5029902af02ff03bd05b105c70719075b078107f3081b083d0a0d0a970b633119311d312d315b315f316b316f35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6619 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 7 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h13)
    (cut1_7_6_us r 4 h11)
    (cut1_2_6_7s r h6)
    (cut1_6_z_us r 6 2 h19)
    (cut4_1_z_6s r 1 h12)
    (cut4_7_z_us r 1 4 h15)
    (cut4_2_z_7s r 1 h9)
    (cut4_6_z_us r 1 2 h18)
    (cut7_1_z_us r 4 6 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut7_6_z_us r 4 2 h17)
    (cut2_1_7_6s r h5)
    (cut2_4_7_us r 1 h10)
    (cut2_7_z_us r 7 4 h16)
    (cut2_6_7_us r 2 h8)
    (cut6_1_z_us r 2 6 h24)
    (cut6_4_z_us r 2 1 h21)
    (cut6_7_z_us r 2 4 h14)
    (cut6_2_z_7s r 2 h7)

theorem seed25681 (r : Model) : Yes (asgn r) (seeds 25681) :=
  moveClause r 25681 (sparseMask 0x223026702af0331037503bd040d04c50547056305c707df07f30807081b0a0d0a5f0ad10b63315131533155315732553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6615 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6613 r) rfl
  let h10 := neg h (eq6612 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 4 7 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h17)
    (cut1_7_z_us r 2 4 h14)
    (cut1_3_z_7s r 2 h10)
    (cut1_2_z_us r 2 3 h21)
    (cut4_1_z_us r 1 2 h23)
    (cut4_7_z_us r 1 4 h11)
    (cut4_3_z_7s r 1 h5)
    (cut4_2_z_us r 1 3 h20)
    (cut7_1_z_us r 4 2 h22)
    (cut7_4_z_us r 4 1 h15)
    (cut7_3_z_us r 4 7 h18)
    (cut7_2_z_us r 4 3 h19)
    (cut3_1_7_us r 2 h8)
    (cut3_4_7_us r 1 h6)
    (cut3_7_z_us r 7 4 h12)
    (cut3_2_7_us r 3 h7)
    (cut2_1_z_us r 3 2 h24)
    (cut2_4_z_us r 3 1 h16)
    (cut2_7_z_us r 3 4 h13)
    (cut2_3_z_7s r 3 h9)

theorem seed25682 (r : Model) : Yes (asgn r) (seeds 25682) :=
  moveClause r 25682 (sparseMask 0x1e5029902af040d04c505b105c70719075b07810807081b083d0a0d0af90b633119311d312d32553257325d325f35fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 7 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h13)
    (cut1_7_6_us r 4 h11)
    (cut1_3_6_7s r h6)
    (cut1_6_z_us r 6 3 h19)
    (cut4_1_z_6s r 1 h12)
    (cut4_7_z_us r 1 4 h15)
    (cut4_3_z_7s r 1 h9)
    (cut4_6_z_us r 1 3 h18)
    (cut7_1_z_us r 4 6 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_6_z_us r 4 3 h17)
    (cut3_1_7_6s r h5)
    (cut3_4_7_us r 1 h10)
    (cut3_7_z_us r 7 4 h16)
    (cut3_6_7_us r 3 h8)
    (cut6_1_z_us r 3 6 h24)
    (cut6_4_z_us r 3 1 h21)
    (cut6_7_z_us r 3 4 h14)
    (cut6_3_z_7s r 3 h7)

theorem seed25683 (r : Model) : Yes (asgn r) (seeds 25683) :=
  moveClause r 25683 (sparseMask 0x26702af02f303bd054705c7060f06af07df081b082d0a0d0a5f0b6330d930dd30ef3161316331653167322b322d32c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h21)
    (cut1_7_z_us r 2 4 h18)
    (cut1_5_z_7s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut4_1_z_us r 1 2 h24)
    (cut4_7_z_us r 1 4 h17)
    (cut4_5_z_7s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut7_1_z_us r 4 2 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_2_z_us r 4 5 h22)
    (cut5_1_7_us r 2 h10)
    (cut5_4_7_us r 1 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut5_2_7_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_7_5_us r 4 h13)
    (cut2_5_z_7s r 5 h11)

theorem seed25684 (r : Model) : Yes (asgn r) (seeds 25684) :=
  moveClause r 25684 (sparseMask 0x26702af040104c5054705c7060f06af07df081b082d0a0d0ac30b6330cf30d331613165322f323132353259325b32c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h21)
    (cut1_7_z_us r 3 4 h18)
    (cut1_5_z_7s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut4_1_z_us r 1 3 h24)
    (cut4_7_z_us r 1 4 h17)
    (cut4_5_z_7s r 1 h6)
    (cut4_3_z_5s r 1 h10)
    (cut7_1_z_us r 4 3 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_3_z_us r 4 5 h22)
    (cut5_1_7_us r 3 h12)
    (cut5_4_7_us r 1 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut5_3_7_us r 5 h7)
    (cut3_1_5_us r 3 h14)
    (cut3_4_5_us r 1 h11)
    (cut3_7_5_us r 4 h9)
    (cut3_5_z_7s r 5 h8)

theorem seed25685 (r : Model) : Yes (asgn r) (seeds 25685) :=
  moveClause r 25685 (sparseMask 0x1e5029902af05b105c7060f06af06e70781081b082d083d0a0d0b6330e33119311d312d32af32c532c73351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h14)
    (cut1_7_6_us r 4 h12)
    (cut1_5_6_7s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut4_1_z_6s r 1 h13)
    (cut4_7_z_us r 1 4 h18)
    (cut4_5_z_7s r 1 h10)
    (cut4_6_z_5s r 1 h11)
    (cut7_1_z_us r 4 6 h23)
    (cut7_4_z_us r 4 1 h21)
    (cut7_5_z_us r 4 7 h20)
    (cut7_6_z_us r 4 5 h19)
    (cut5_1_7_6s r h5)
    (cut5_4_7_us r 1 h9)
    (cut5_7_z_us r 7 4 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_1_z_us r 5 6 h24)
    (cut6_4_z_us r 5 1 h22)
    (cut6_7_z_us r 5 4 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed25686 (r : Model) : Yes (asgn r) (seeds 25686) :=
  moveClause r 25686 (sparseMask 0x1f102c305c705db060f06af06c1081b082d084b086508ef0a0d0b6330f73197319b31af31b332b332c532c73357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6649 r) rfl
  let h14 := neg h (eq6647 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 4 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h14)
    (cut1_7_8_us r 4 h12)
    (cut1_5_8_7s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut4_1_z_8s r 1 h13)
    (cut4_7_z_us r 1 4 h19)
    (cut4_5_z_7s r 1 h9)
    (cut4_8_z_5s r 1 h10)
    (cut7_1_z_8s r 4 h11)
    (cut7_4_z_us r 4 1 h23)
    (cut7_5_z_us r 4 7 h21)
    (cut7_8_z_us r 4 5 h16)
    (cut5_1_7_8s r h5)
    (cut5_4_7_us r 1 h8)
    (cut5_7_z_us r 7 4 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_1_z_us r 5 8 h24)
    (cut8_4_z_us r 5 1 h22)
    (cut8_7_z_us r 5 4 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed25687 (r : Model) : Yes (asgn r) (seeds 25687) :=
  moveClause r 25687 (sparseMask 0x1fd05c7060f06af081b082d097109cd0a0d0b63310b32033207321b321f32b732c532c7335f374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 1 4 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h14)
    (cut1_7_10_us r 4 h12)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut4_1_z_10s r 1 h13)
    (cut4_7_z_us r 1 4 h18)
    (cut4_5_z_7s r 1 h9)
    (cut4_10_z_5s r 1 h10)
    (cut7_1_z_10s r 4 h11)
    (cut7_4_z_us r 4 1 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_10_z_us r 4 5 h16)
    (cut5_1_7_10s r h5)
    (cut5_4_7_us r 1 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_7_z_up r 5 4)
    (cut10_5_z_up r 5 7)

theorem seed25688 (r : Model) : Yes (asgn r) (seeds 25688) :=
  moveClause r 25688 (sparseMask 0x26702af02f903bd054705c706ed078107df081b083d0a0d0a5f0b63311b311f312f3169316b316d316f323d323f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6627 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h21)
    (cut1_7_z_us r 2 4 h18)
    (cut1_6_z_7s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut4_1_z_us r 1 2 h24)
    (cut4_7_z_us r 1 4 h17)
    (cut4_6_z_7s r 1 h6)
    (cut4_2_z_6s r 1 h14)
    (cut7_1_z_us r 4 2 h23)
    (cut7_4_z_us r 4 1 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_2_z_us r 4 6 h22)
    (cut6_1_7_us r 2 h10)
    (cut6_4_7_us r 1 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut6_2_7_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_4_6_us r 1 h15)
    (cut2_7_6_us r 4 h13)
    (cut2_6_z_7s r 6 h11)

theorem seed25689 (r : Model) : Yes (asgn r) (seeds 25689) :=
  moveClause r 25689 (sparseMask 0x1fd05c706ed0781081b083d097509cd0a0d0b63314b32033207321b321f32c332c932cb33e7374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 1 4 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h14)
    (cut1_7_10_us r 4 h12)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h15)
    (cut4_1_z_10s r 1 h13)
    (cut4_7_z_us r 1 4 h18)
    (cut4_6_z_7s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut7_1_z_10s r 4 h11)
    (cut7_4_z_us r 4 1 h20)
    (cut7_6_z_us r 4 7 h19)
    (cut7_10_z_us r 4 6 h16)
    (cut6_1_7_10s r h5)
    (cut6_4_7_us r 1 h8)
    (cut6_7_z_us r 7 4 h17)
    (cut6_10_7_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_7_z_up r 6 4)
    (cut10_6_z_up r 6 7)

theorem seed25690 (r : Model) : Yes (asgn r) (seeds 25690) :=
  moveClause r 25690 (sparseMask 0x1df02af02c305c705db061506c1081b084b086d08ef0a0d0b6330d730db30ed319f31a332cd32d332d533573369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7084 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h16)
    (cut1_7_5_us r 4 h14)
    (cut1_8_5_7s r h5)
    (cut1_5_z_8s r 5 h13)
    (cut4_1_z_5s r 1 h15)
    (cut4_7_z_us r 1 4 h19)
    (cut4_8_z_7s r 1 h11)
    (cut4_5_z_8s r 1 h10)
    (cut7_1_z_us r 4 5 h24)
    (cut7_4_z_us r 4 1 h22)
    (cut7_8_z_us r 4 7 h17)
    (cut7_5_z_8s r 4 h6)
    (cut8_1_z_us r 7 5 h23)
    (cut8_4_z_us r 7 1 h21)
    (cut8_7_z_us r 7 4 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut5_1_8_us r 5 h12)
    (cut5_4_8_us r 1 h9)
    (cut5_7_8_us r 4 h7)
    (cut5_8_z_7s r 8 h8)

theorem seed25691 (r : Model) : Yes (asgn r) (seeds 25691) :=
  moveClause r 25691 (sparseMask 0x1e502af02c305c705db06f30791081b084b086d08ef0a0d0b633119311d312d31a731ab32cd32d732d933df33eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6586 r) rfl
  let h16 := neg h (eq6584 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h16)
    (cut1_7_6_us r 4 h14)
    (cut1_8_6_7s r h5)
    (cut1_6_z_8s r 6 h13)
    (cut4_1_z_6s r 1 h15)
    (cut4_7_z_us r 1 4 h19)
    (cut4_8_z_7s r 1 h11)
    (cut4_6_z_8s r 1 h10)
    (cut7_1_z_us r 4 6 h24)
    (cut7_4_z_us r 4 1 h22)
    (cut7_8_z_us r 4 7 h17)
    (cut7_6_z_8s r 4 h6)
    (cut8_1_z_us r 7 6 h23)
    (cut8_4_z_us r 7 1 h21)
    (cut8_7_z_us r 7 4 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_1_8_us r 6 h12)
    (cut6_4_8_us r 1 h9)
    (cut6_7_8_us r 4 h7)
    (cut6_8_z_7s r 8 h8)

theorem seed25692 (r : Model) : Yes (asgn r) (seeds 25692) :=
  moveClause r 25692 (sparseMask 0x1f702c202d405c705db05ec081b084b0856086d08ef08f609090968096e0a0d0b6331bb31cf31d331e731eb32cd32df373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_7_9_us r 4 h9)
    (cut1_8_9_7s r h5)
    (cut1_9_z_8s r 9 h12)
    (cut4_1_z_9s r 1 h10)
    (cut4_7_z_us r 1 4 h15)
    (cut4_8_z_7s r 1 h7)
    (cut4_9_z_8s r 1 h6)
    (cut7_1_z_9s r 4 h8)
    (cut7_4_z_us r 4 1 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_9_z_8p r 4 h23)
    (cut8_1_z_9p r 7 h18)
    (cut8_4_z_us r 7 1 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut9_1_z_up r 8 9 h19)
    (cut9_4_z_up r 8 1 h20)
    (cut9_7_z_up r 8 4 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed25693 (r : Model) : Yes (asgn r) (seeds 25693) :=
  moveClause r 25693 (sparseMask 0x1fd02c005c705db081b084b086d08ef097d09cc09d00a0d0b6331c332033207321b321f32cd32e13753) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h11)
    (cut1_7_10_us r 4 h9)
    (cut1_8_10_7s r h5)
    (cut1_10_z_8s r 10 h12)
    (cut4_1_z_10s r 1 h10)
    (cut4_7_z_us r 1 4 h15)
    (cut4_8_z_7s r 1 h7)
    (cut4_10_z_8s r 1 h6)
    (cut7_1_z_10s r 4 h8)
    (cut7_4_z_us r 4 1 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_10_z_8p r 4 h19)
    (cut8_1_z_10p r 7 h18)
    (cut8_4_z_us r 7 1 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed25694 (r : Model) : Yes (asgn r) (seeds 25694) :=
  moveClause r 25694 (sparseMask 0x26702af02d4030b03e2054705c705ec07df081b0856090509690a0d0a5f0b63317f318131d131d531e931ed327f328132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h18)
    (cut1_7_z_us r 2 4 h16)
    (cut1_9_z_7s r 2 h13)
    (cut1_2_z_9s r 2 h7)
    (cut4_1_z_us r 1 2 h20)
    (cut4_7_z_us r 1 4 h15)
    (cut4_9_z_7s r 1 h5)
    (cut4_2_z_9s r 1 h10)
    (cut7_1_z_us r 4 2 h19)
    (cut7_4_z_us r 4 1 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut7_2_z_9s r 4 h8)
    (cut9_1_z_up r 7 2 h21)
    (cut9_4_z_up r 7 1 h23)
    (cut9_7_z_up r 7 4 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut2_1_9_us r 2 h6)
    (cut2_4_9_us r 1 h11)
    (cut2_7_9_us r 4 h9)
    (cut2_9_z_7s r 9 h12)

theorem seed25695 (r : Model) : Yes (asgn r) (seeds 25695) :=
  moveClause r 25695 (sparseMask 0x1f102c202d405c705da05ec081b084a0856087308ee08f609050969096e0a0d0b633197319b31af31b331ef32cf32ef3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h12)
    (cut1_7_8_us r 4 h10)
    (cut1_9_8_7s r h5)
    (cut1_8_z_9s r 8 h8)
    (cut4_1_z_8s r 1 h11)
    (cut4_7_z_us r 1 4 h14)
    (cut4_9_z_7s r 1 h7)
    (cut4_8_z_9s r 1 h6)
    (cut7_1_z_8s r 4 h9)
    (cut7_4_z_us r 4 1 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_8_z_9p r 4 h22)
    (cut9_1_z_up r 7 8 h17)
    (cut9_4_z_up r 7 1 h19)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_4_9_up r 1 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed25696 (r : Model) : Yes (asgn r) (seeds 25696) :=
  moveClause r 25696 (sparseMask 0x1fd05c705ec081b085609050969098109ca0a0d0b6331f732033207321b321f32cf32f13755) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 4 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h11)
    (cut1_7_10_us r 4 h9)
    (cut1_9_10_7s r h5)
    (cut1_10_z_9s r 10 h12)
    (cut4_1_z_10s r 1 h10)
    (cut4_7_z_us r 1 4 h14)
    (cut4_9_z_7s r 1 h7)
    (cut4_10_z_9s r 1 h6)
    (cut7_1_z_10s r 4 h8)
    (cut7_4_z_us r 4 1 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_10_z_9p r 4 h18)
    (cut9_1_z_10p r 7)
    (cut9_4_z_up r 7 1 h16)
    (cut9_7_z_up r 7 4 h17)
    (cut9_10_z_up r 7 9)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed25697 (r : Model) : Yes (asgn r) (seeds 25697) :=
  moveClause r 25697 (sparseMask 0x26702af0311054705c707df081b097909cd0a0d0a5f0b633189318b32053209321d32213297329932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h18)
    (cut1_7_z_us r 2 4 h16)
    (cut1_10_z_7s r 2 h13)
    (cut1_2_z_10s r 2 h7)
    (cut4_1_z_us r 1 2 h20)
    (cut4_7_z_us r 1 4 h15)
    (cut4_10_z_7s r 1 h5)
    (cut4_2_z_10s r 1 h10)
    (cut7_1_z_us r 4 2 h19)
    (cut7_4_z_us r 4 1 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut7_2_z_10s r 4 h8)
    (cut10_1_z_up r 7 2)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)
    (cut10_2_z_up r 7 10)
    (cut2_1_10_us r 2 h6)
    (cut2_4_10_us r 1 h11)
    (cut2_7_10_us r 4 h9)
    (cut2_10_z_7s r 10 h12)

theorem seed25698 (r : Model) : Yes (asgn r) (seeds 25698) :=
  moveClause r 25698 (sparseMask 0x1e502af05c706ff081b097909cd0a0d0b633119311d312d3213321732d132f732f933e734073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6586 r) rfl
  let h16 := neg h (eq6584 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h16)
    (cut1_7_6_us r 4 h14)
    (cut1_10_6_7s r h5)
    (cut1_6_z_10s r 6 h13)
    (cut4_1_z_6s r 1 h15)
    (cut4_7_z_us r 1 4 h18)
    (cut4_10_z_7s r 1 h11)
    (cut4_6_z_10s r 1 h10)
    (cut7_1_z_us r 4 6 h20)
    (cut7_4_z_us r 4 1 h19)
    (cut7_10_z_us r 4 7 h17)
    (cut7_6_z_10s r 4 h6)
    (cut10_1_z_up r 7 6)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_1_10_us r 6 h12)
    (cut6_4_10_us r 1 h9)
    (cut6_7_10_us r 4 h7)
    (cut6_10_z_7s r 10 h8)

theorem seed25699 (r : Model) : Yes (asgn r) (seeds 25699) :=
  moveClause r 25699 (sparseMask 0x1f102c005c705d8081b0848087908ec097909cd09d00a0d0b633197319b31af31b3322332d132ff3725) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h12)
    (cut1_7_8_us r 4 h10)
    (cut1_10_8_7s r h5)
    (cut1_8_z_10s r 8 h8)
    (cut4_1_z_8s r 1 h11)
    (cut4_7_z_us r 1 4 h14)
    (cut4_10_z_7s r 1 h7)
    (cut4_8_z_10s r 1 h6)
    (cut7_1_z_8s r 4 h9)
    (cut7_4_z_us r 4 1 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_8_z_10p r 4 h19)
    (cut10_1_z_up r 7 8)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h16)
    (cut8_4_10_up r 1 h17)
    (cut8_7_10_up r 4 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed25700 (r : Model) : Yes (asgn r) (seeds 25700) :=
  moveClause r 25700 (sparseMask 0x1f705c7081b090f0966097909cd0a0d0b6331cf31d331e731eb322732d13301373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7370 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 1 4 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_9_us r 1 h12)
    (cut1_7_9_us r 4 h10)
    (cut1_10_9_7s r h5)
    (cut1_9_z_10s r 9 h8)
    (cut4_1_z_9s r 1 h11)
    (cut4_7_z_us r 1 4 h14)
    (cut4_10_z_7s r 1 h7)
    (cut4_9_z_10s r 1 h6)
    (cut7_1_z_9s r 4 h9)
    (cut7_4_z_us r 4 1 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_9_z_10p r 4 h16)
    (cut10_1_z_up r 7 9)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed25701 (r : Model) : Yes (asgn r) (seeds 25701) :=
  moveClause r 25701 (sparseMask 0x1f702c202d4030503d103e205db05ec08a108c508f60921094b096e0a0d0aaf0b6b3199319d31bd31cf31d331ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 8 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h9)
    (cut1_8_9_us r 4 h7)
    (cut1_2_9_8s r h6)
    (cut1_9_z_us r 9 2 h14)
    (cut4_1_z_9s r 1 h8)
    (cut4_8_z_us r 1 4 h15)
    (cut4_2_z_8s r 1 h11)
    (cut4_9_z_us r 1 2 h13)
    (cut8_1_z_9p r 4 h19)
    (cut8_4_z_us r 4 1 h17)
    (cut8_2_z_us r 4 8 h18)
    (cut8_9_z_up r 4 2 h24)
    (cut2_1_8_9s r h5)
    (cut2_4_8_us r 1 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut2_9_8_us r 2 h10)
    (cut9_1_z_up r 2 9 h20)
    (cut9_4_z_up r 2 1 h22)
    (cut9_8_z_up r 2 4 h23)
    (cut9_2_z_up r 2 8 h21)

theorem seed25702 (r : Model) : Yes (asgn r) (seeds 25702) :=
  moveClause r 25702 (sparseMask 0x1fd02c0030503d105db08a108c5099109b509d00a0d0ab30b6b3199319d31c532033207322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h9)
    (cut1_8_10_us r 4 h7)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut4_1_z_10s r 1 h8)
    (cut4_8_z_us r 1 4 h15)
    (cut4_2_z_8s r 1 h11)
    (cut4_10_z_us r 1 2 h13)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h17)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut2_1_8_10s r h5)
    (cut2_4_8_us r 1 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut2_10_8_us r 2 h10)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_8_z_up r 2 4)
    (cut10_2_z_up r 2 8)

theorem seed25703 (r : Model) : Yes (asgn r) (seeds 25703) :=
  moveClause r 25703 (sparseMask 0x223026702c30331037503d1041304d90547056305db088f08a108b308c50a0d0a5f0ad10b6b318f319131933195326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6646 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 4 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h17)
    (cut1_8_z_us r 2 4 h14)
    (cut1_3_z_8s r 2 h10)
    (cut1_2_z_us r 2 3 h21)
    (cut4_1_z_us r 1 2 h23)
    (cut4_8_z_us r 1 4 h11)
    (cut4_3_z_8s r 1 h5)
    (cut4_2_z_us r 1 3 h20)
    (cut8_1_z_us r 4 2 h22)
    (cut8_4_z_us r 4 1 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_2_z_us r 4 3 h19)
    (cut3_1_8_us r 2 h8)
    (cut3_4_8_us r 1 h6)
    (cut3_8_z_us r 8 4 h12)
    (cut3_2_8_us r 3 h7)
    (cut2_1_z_us r 3 2 h24)
    (cut2_4_z_us r 3 1 h16)
    (cut2_8_z_us r 3 4 h13)
    (cut2_3_z_8s r 3 h9)

theorem seed25704 (r : Model) : Yes (asgn r) (seeds 25704) :=
  moveClause r 25704 (sparseMask 0x26702c302f303d1054705db061506c1088f08c508d50a0d0a5f0b6b30d930dd30f9319f31a131a331a5322b322d32d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h21)
    (cut1_8_z_us r 2 4 h18)
    (cut1_5_z_8s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut4_1_z_us r 1 2 h24)
    (cut4_8_z_us r 1 4 h17)
    (cut4_5_z_8s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut8_1_z_us r 4 2 h23)
    (cut8_4_z_us r 4 1 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut8_2_z_us r 4 5 h22)
    (cut5_1_8_us r 2 h10)
    (cut5_4_8_us r 1 h5)
    (cut5_8_z_us r 8 4 h16)
    (cut5_2_8_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_8_5_us r 4 h13)
    (cut2_5_z_8s r 5 h11)

theorem seed25705 (r : Model) : Yes (asgn r) (seeds 25705) :=
  moveClause r 25705 (sparseMask 0x1e5029902c305b105db061506c106e7079108c508d508e30a0d0b6b30e33119311d313732af32d332d5336333653619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6599 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h14)
    (cut1_8_6_us r 4 h12)
    (cut1_5_6_8s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut4_1_z_6s r 1 h13)
    (cut4_8_z_us r 1 4 h18)
    (cut4_5_z_8s r 1 h10)
    (cut4_6_z_5s r 1 h11)
    (cut8_1_z_us r 4 6 h23)
    (cut8_4_z_us r 4 1 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_6_z_us r 4 5 h19)
    (cut5_1_8_6s r h5)
    (cut5_4_8_us r 1 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_6_8_us r 5 h8)
    (cut6_1_z_us r 5 6 h24)
    (cut6_4_z_us r 5 1 h22)
    (cut6_8_z_us r 5 4 h16)
    (cut6_5_z_8s r 5 h7)

theorem seed25706 (r : Model) : Yes (asgn r) (seeds 25706) :=
  moveClause r 25706 (sparseMask 0x1eb02af02c305c705db061506c107b1084b08c508d508ef0a0d0b6b30ed3159315d317532b132d332d53369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_8_7_us r 4 h12)
    (cut1_5_7_8s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_8_z_us r 1 4 h18)
    (cut4_5_z_8s r 1 h10)
    (cut4_7_z_5s r 1 h11)
    (cut8_1_z_us r 4 7 h23)
    (cut8_4_z_us r 4 1 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_7_z_us r 4 5 h19)
    (cut5_1_8_7s r h5)
    (cut5_4_8_us r 1 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_1_z_us r 5 7 h24)
    (cut7_4_z_us r 5 1 h22)
    (cut7_8_z_us r 5 4 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed25707 (r : Model) : Yes (asgn r) (seeds 25707) :=
  moveClause r 25707 (sparseMask 0x1fd02c005db061506c108c508d5097109d00a0d0b6b310b32033207322332b732d332d5337338233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_8_10_us r 4 h11)
    (cut1_5_10_8s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_8_z_us r 1 4 h16)
    (cut4_5_z_8s r 1 h9)
    (cut4_10_z_5s r 1 h10)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut5_1_8_10s r h5)
    (cut5_4_8_us r 1 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_8_z_up r 5 4)
    (cut10_5_z_up r 5 8)

theorem seed25708 (r : Model) : Yes (asgn r) (seeds 25708) :=
  moveClause r 25708 (sparseMask 0x26702c302f903d1054705db06f30791088f08c508e30a0d0a5f0b6b311b311f313931a731a931ab31ad323d323f32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h21)
    (cut1_8_z_us r 2 4 h18)
    (cut1_6_z_8s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut4_1_z_us r 1 2 h24)
    (cut4_8_z_us r 1 4 h17)
    (cut4_6_z_8s r 1 h6)
    (cut4_2_z_6s r 1 h14)
    (cut8_1_z_us r 4 2 h23)
    (cut8_4_z_us r 4 1 h20)
    (cut8_6_z_us r 4 8 h19)
    (cut8_2_z_us r 4 6 h22)
    (cut6_1_8_us r 2 h10)
    (cut6_4_8_us r 1 h5)
    (cut6_8_z_us r 8 4 h16)
    (cut6_2_8_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_4_6_us r 1 h15)
    (cut2_8_6_us r 4 h13)
    (cut2_6_z_8s r 6 h11)

theorem seed25709 (r : Model) : Yes (asgn r) (seeds 25709) :=
  moveClause r 25709 (sparseMask 0x1fd02c005db06f3079108c508e3097509d00a0d0b6b314b32033207322332c332d732d933f538273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_8_10_us r 4 h11)
    (cut1_6_10_8s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_8_z_us r 1 4 h16)
    (cut4_6_z_8s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut6_1_8_10s r h5)
    (cut6_4_8_us r 1 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut6_10_8_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)

theorem seed25710 (r : Model) : Yes (asgn r) (seeds 25710) :=
  moveClause r 25710 (sparseMask 0x26702c3040d04d9054705db07bb084b088f08c508ef0a0d0ac30b6b3151315531af31b33255325732613277327932db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq677 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h21)
    (cut1_8_z_us r 3 4 h18)
    (cut1_7_z_8s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut4_1_z_us r 1 3 h24)
    (cut4_8_z_us r 1 4 h17)
    (cut4_7_z_8s r 1 h6)
    (cut4_3_z_7s r 1 h10)
    (cut8_1_z_us r 4 3 h23)
    (cut8_4_z_us r 4 1 h20)
    (cut8_7_z_us r 4 8 h19)
    (cut8_3_z_us r 4 7 h22)
    (cut7_1_8_us r 3 h12)
    (cut7_4_8_us r 1 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut7_3_8_us r 7 h7)
    (cut3_1_7_us r 3 h14)
    (cut3_4_7_us r 1 h11)
    (cut3_8_7_us r 4 h9)
    (cut3_7_z_8s r 7 h8)

theorem seed25711 (r : Model) : Yes (asgn r) (seeds 25711) :=
  moveClause r 25711 (sparseMask 0x1f702ae02c202d405db05ec07bb084b085608c508ef08f609050968096e0a0d0b6b317f31cf31d331ef32cf32db32dd3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_8_9_us r 4 h9)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut4_1_z_9s r 1 h10)
    (cut4_8_z_us r 1 4 h14)
    (cut4_7_z_8s r 1 h7)
    (cut4_9_z_7s r 1 h8)
    (cut8_1_z_9p r 4 h18)
    (cut8_4_z_us r 4 1 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut7_1_8_9p r h17)
    (cut7_4_8_us r 1 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_1_z_up r 7 9 h19)
    (cut9_4_z_up r 7 1 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed25712 (r : Model) : Yes (asgn r) (seeds 25712) :=
  moveClause r 25712 (sparseMask 0x1fd02ac02c005db07bb084b08c508ef097909cc09d00a0d0b6b318932033207322332d132db32dd382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h11)
    (cut1_8_10_us r 4 h9)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut4_1_z_10s r 1 h10)
    (cut4_8_z_us r 1 4 h14)
    (cut4_7_z_8s r 1 h7)
    (cut4_10_z_7s r 1 h8)
    (cut8_1_z_10p r 4 h18)
    (cut8_4_z_us r 4 1 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut7_1_8_10p r h17)
    (cut7_4_8_us r 1 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)

theorem seed25713 (r : Model) : Yes (asgn r) (seeds 25713) :=
  moveClause r 25713 (sparseMask 0x26702c302d4030b03d003e2054705db05ec088f08c508f60909096e0a0d0a5f0b6b31bb31bd31d131d531f1327f328132df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 8 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h16)
    (cut1_8_z_us r 2 4 h14)
    (cut1_9_z_8s r 2 h12)
    (cut1_2_z_9s r 2 h7)
    (cut4_1_z_us r 1 2 h18)
    (cut4_8_z_us r 1 4 h13)
    (cut4_9_z_8s r 1 h5)
    (cut4_2_z_9s r 1 h9)
    (cut8_1_z_us r 4 2 h17)
    (cut8_4_z_us r 4 1 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_2_z_9p r 4 h20)
    (cut9_1_z_up r 8 2 h19)
    (cut9_4_z_up r 8 1 h22)
    (cut9_8_z_up r 8 4 h23)
    (cut9_2_z_up r 8 9 h21)
    (cut2_1_9_us r 2 h6)
    (cut2_4_9_us r 1 h10)
    (cut2_8_9_us r 4 h8)
    (cut2_9_z_8s r 9 h11)

theorem seed25714 (r : Model) : Yes (asgn r) (seeds 25714) :=
  moveClause r 25714 (sparseMask 0x1eb02c302d405db05ec07c1084a085608c508ee08f609090968096e0a0d0b6b3159315d317531e731eb32df32eb32ed3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_8_7_us r 4 h11)
    (cut1_9_7_8s r h5)
    (cut1_7_z_9s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_8_z_us r 1 4 h14)
    (cut4_9_z_8s r 1 h8)
    (cut4_7_z_9s r 1 h7)
    (cut8_1_z_us r 4 7 h16)
    (cut8_4_z_us r 4 1 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_7_z_9p r 4 h19)
    (cut9_1_z_up r 8 7 h17)
    (cut9_4_z_up r 8 1 h18)
    (cut9_8_z_up r 8 4 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_1_9_us r 7 h9)
    (cut7_4_9_us r 1 h6)
    (cut7_8_9_up r 4 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed25715 (r : Model) : Yes (asgn r) (seeds 25715) :=
  moveClause r 25715 (sparseMask 0x1fd02c005db05ec08c508f60909096e09810a0d0b6b31f732033207322332df32f1382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_8_10_us r 4 h8)
    (cut1_9_10_8s r h5)
    (cut1_10_z_9s r 10 h11)
    (cut4_1_z_10s r 1 h9)
    (cut4_8_z_us r 1 4 h12)
    (cut4_9_z_8s r 1 h7)
    (cut4_10_z_9s r 1 h6)
    (cut8_1_z_10p r 4 h14)
    (cut8_4_z_us r 4 1 h13)
    (cut8_9_z_up r 4 8 h17)
    (cut8_10_z_9p r 4)
    (cut9_1_z_10p r 8)
    (cut9_4_z_up r 8 1 h15)
    (cut9_8_z_up r 8 4 h16)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)

theorem seed25716 (r : Model) : Yes (asgn r) (seeds 25716) :=
  moveClause r 25716 (sparseMask 0x26702c3041f04d6054705db088f08c5097d09d00a0d0ac30b6b31c331fb31ff327d329b329d32ab32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq309 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h16)
    (cut1_8_z_us r 3 4 h14)
    (cut1_10_z_8s r 3 h12)
    (cut1_3_z_10s r 3 h11)
    (cut4_1_z_us r 1 3 h18)
    (cut4_8_z_us r 1 4 h13)
    (cut4_10_z_8s r 1 h5)
    (cut4_3_z_10s r 1 h7)
    (cut8_1_z_us r 4 3 h17)
    (cut8_4_z_us r 4 1 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_3_z_10p r 4 h19)
    (cut10_1_z_up r 8 3)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)
    (cut10_3_z_up r 8 10)
    (cut3_1_10_us r 3 h10)
    (cut3_4_10_us r 1 h8)
    (cut3_8_10_us r 4 h6)
    (cut3_10_z_8s r 10 h9)

theorem seed25717 (r : Model) : Yes (asgn r) (seeds 25717) :=
  moveClause r 25717 (sparseMask 0x1e502c305db06ff078e08c5097d09d00a0d0b6b3119311d31373213321732e132f732f933f5340d3621) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h15)
    (cut1_8_6_us r 4 h13)
    (cut1_10_6_8s r h5)
    (cut1_6_z_10s r 6 h12)
    (cut4_1_z_6s r 1 h14)
    (cut4_8_z_us r 1 4 h16)
    (cut4_10_z_8s r 1 h10)
    (cut4_6_z_10s r 1 h9)
    (cut8_1_z_us r 4 6 h18)
    (cut8_4_z_us r 4 1 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut8_6_z_10p r 4 h19)
    (cut10_1_z_up r 8 6)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut6_1_10_us r 6 h11)
    (cut6_4_10_us r 1 h8)
    (cut6_8_10_us r 4 h6)
    (cut6_10_z_8s r 10 h7)

theorem seed25718 (r : Model) : Yes (asgn r) (seeds 25718) :=
  moveClause r 25718 (sparseMask 0x1eb02c305db07c7084808c508ec097d09cc09d00a0d0b6b3159315d3175321b321f32e132fb32fd3725) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_8_7_us r 4 h11)
    (cut1_10_7_8s r h5)
    (cut1_7_z_10s r 7 h10)
    (cut4_1_z_7s r 1 h12)
    (cut4_8_z_us r 1 4 h14)
    (cut4_10_z_8s r 1 h8)
    (cut4_7_z_10s r 1 h7)
    (cut8_1_z_us r 4 7 h16)
    (cut8_4_z_us r 4 1 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h17)
    (cut10_1_z_up r 8 7)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_1_10_us r 7 h9)
    (cut7_4_10_us r 1 h6)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed25719 (r : Model) : Yes (asgn r) (seeds 25719) :=
  moveClause r 25719 (sparseMask 0x1f702c205db08c5090f097d09d00a0d0b6b31cf31d331ef322732e133013815) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_8_9_us r 4 h9)
    (cut1_10_9_8s r h5)
    (cut1_9_z_10s r 9 h8)
    (cut4_1_z_9s r 1 h10)
    (cut4_8_z_us r 1 4 h12)
    (cut4_10_z_8s r 1 h7)
    (cut4_9_z_10s r 1 h6)
    (cut8_1_z_9p r 4 h14)
    (cut8_4_z_us r 4 1 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_1_z_up r 8 9)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed25720 (r : Model) : Yes (asgn r) (seeds 25720) :=
  moveClause r 25720 (sparseMask 0x245026702d4030b03e2043f047d04ea0547057f05ec0921092f093d094b0a0d0a6d0ac30b7131c931cd31d131d5327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_z_us r 3 1 h16)
    (cut1_9_z_us r 3 4 h14)
    (cut1_2_z_9s r 3 h6)
    (cut1_3_z_us r 3 2 h18)
    (cut4_1_z_us r 1 3 h19)
    (cut4_9_z_us r 1 4 h11)
    (cut4_2_z_9s r 1 h7)
    (cut4_3_z_us r 1 2 h17)
    (cut9_1_z_up r 4 3 h21)
    (cut9_4_z_up r 4 1 h24)
    (cut9_2_z_up r 4 9 h22)
    (cut9_3_z_up r 4 2 h23)
    (cut2_1_9_us r 3 h5)
    (cut2_4_9_us r 1 h8)
    (cut2_9_z_us r 9 4 h13)
    (cut2_3_9_us r 2 h10)
    (cut3_1_z_us r 2 3 h20)
    (cut3_4_z_us r 2 1 h15)
    (cut3_9_z_us r 2 4 h12)
    (cut3_2_z_9s r 2 h9)

theorem seed25721 (r : Model) : Yes (asgn r) (seeds 25721) :=
  moveClause r 25721 (sparseMask 0x1f102c302d4030b03d003e205db05ec088f08c508f6092f094b096e0a0d0aa90b713197319b31bb31d131d531f137ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 9 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h12)
    (cut1_9_8_us r 4 h10)
    (cut1_2_8_9s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut4_1_z_8s r 1 h11)
    (cut4_9_z_us r 1 4 h13)
    (cut4_2_z_9s r 1 h8)
    (cut4_8_z_us r 1 2 h15)
    (cut9_1_z_up r 4 8 h19)
    (cut9_4_z_up r 4 1 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut9_8_z_up r 4 2 h23)
    (cut2_1_9_8s r h5)
    (cut2_4_9_us r 1 h9)
    (cut2_9_z_us r 9 4 h14)
    (cut2_8_9_us r 2 h7)
    (cut8_1_z_us r 2 8 h18)
    (cut8_4_z_us r 2 1 h17)
    (cut8_9_z_up r 2 4 h24)
    (cut8_2_z_9p r 2 h20)

theorem seed25722 (r : Model) : Yes (asgn r) (seeds 25722) :=
  moveClause r 25722 (sparseMask 0x1fd030b03e205ec092f094b099109b50a0d0ab30b7131d131d531f9320332073227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h9)
    (cut1_9_10_us r 4 h7)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut4_1_z_10s r 1 h8)
    (cut4_9_z_us r 1 4 h15)
    (cut4_2_z_9s r 1 h11)
    (cut4_10_z_us r 1 2 h13)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h18)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut2_1_9_10s r h5)
    (cut2_4_9_us r 1 h12)
    (cut2_9_z_us r 9 4 h16)
    (cut2_10_9_us r 2 h10)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_9_z_up r 2 4)
    (cut10_2_z_up r 2 9)

theorem seed25723 (r : Model) : Yes (asgn r) (seeds 25723) :=
  moveClause r 25723 (sparseMask 0x223026702d40331037503e2041904ea0547056305ec0921092f093d094b0a0d0a5f0ad10b7131c731c931cb31cd32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h16)
    (cut1_9_z_us r 2 4 h14)
    (cut1_3_z_9s r 2 h10)
    (cut1_2_z_us r 2 3 h18)
    (cut4_1_z_us r 1 2 h19)
    (cut4_9_z_us r 1 4 h11)
    (cut4_3_z_9s r 1 h5)
    (cut4_2_z_us r 1 3 h17)
    (cut9_1_z_up r 4 2 h21)
    (cut9_4_z_up r 4 1 h24)
    (cut9_3_z_up r 4 9 h23)
    (cut9_2_z_up r 4 3 h22)
    (cut3_1_9_us r 2 h8)
    (cut3_4_9_us r 1 h6)
    (cut3_9_z_us r 9 4 h12)
    (cut3_2_9_us r 3 h7)
    (cut2_1_z_us r 3 2 h20)
    (cut2_4_z_us r 3 1 h15)
    (cut2_9_z_us r 3 4 h13)
    (cut2_3_z_9s r 3 h9)

theorem seed25724 (r : Model) : Yes (asgn r) (seeds 25724) :=
  moveClause r 25724 (sparseMask 0x1eb02af02d4041904ea05c705ec07df081b0856093d094b09690a0d0b030b713159315d317f32833285328f3291372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_9_7_us r 4 h11)
    (cut1_3_7_9s r h6)
    (cut1_7_z_us r 7 3 h18)
    (cut4_1_z_7s r 1 h12)
    (cut4_9_z_us r 1 4 h15)
    (cut4_3_z_9s r 1 h9)
    (cut4_7_z_us r 1 3 h17)
    (cut9_1_z_up r 4 7 h21)
    (cut9_4_z_up r 4 1 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut9_7_z_up r 4 3 h24)
    (cut3_1_9_7s r h5)
    (cut3_4_9_us r 1 h10)
    (cut3_9_z_us r 9 4 h16)
    (cut3_7_9_us r 3 h8)
    (cut7_1_z_us r 3 7 h20)
    (cut7_4_z_us r 3 1 h19)
    (cut7_9_z_us r 3 4 h14)
    (cut7_3_z_9s r 3 h7)

theorem seed25725 (r : Model) : Yes (asgn r) (seeds 25725) :=
  moveClause r 25725 (sparseMask 0x26702d402f303e2054705ec061b06d00921094b09570a0d0a5f0b7130d930dd310331d731d931db31dd322b322d32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 4 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h19)
    (cut1_9_z_us r 2 4 h18)
    (cut1_5_z_9s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut4_1_z_us r 1 2 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_5_z_9s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut9_1_z_up r 4 2 h21)
    (cut9_4_z_up r 4 1 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut9_2_z_up r 4 5 h22)
    (cut5_1_9_us r 2 h10)
    (cut5_4_9_us r 1 h5)
    (cut5_9_z_us r 9 4 h16)
    (cut5_2_9_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_9_5_us r 4 h13)
    (cut2_5_z_9s r 5 h11)

theorem seed25726 (r : Model) : Yes (asgn r) (seeds 25726) :=
  moveClause r 25726 (sparseMask 0x1e5029902d405b105ec061b06d006e7079e094b095709610a0d0b7130e33119311d314132af32e332e533773379362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6604 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 4 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h14)
    (cut1_9_6_us r 4 h12)
    (cut1_5_6_9s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut4_1_z_6s r 1 h13)
    (cut4_9_z_us r 1 4 h18)
    (cut4_5_z_9s r 1 h10)
    (cut4_6_z_5s r 1 h11)
    (cut9_1_z_up r 4 6 h21)
    (cut9_4_z_up r 4 1 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_6_z_up r 4 5 h24)
    (cut5_1_9_6s r h5)
    (cut5_4_9_us r 1 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_1_z_us r 5 6 h20)
    (cut6_4_z_us r 5 1 h19)
    (cut6_9_z_us r 5 4 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed25727 (r : Model) : Yes (asgn r) (seeds 25727) :=
  moveClause r 25727 (sparseMask 0x1eb02af02d405c705ec061b06d007b10856094b095709690a0d0b7130ed3159315d317f32b132e332e5337d337f37333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_9_7_us r 4 h12)
    (cut1_5_7_9s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_9_z_us r 1 4 h18)
    (cut4_5_z_9s r 1 h10)
    (cut4_7_z_5s r 1 h11)
    (cut9_1_z_up r 4 7 h21)
    (cut9_4_z_up r 4 1 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_7_z_up r 4 5 h24)
    (cut5_1_9_7s r h5)
    (cut5_4_9_us r 1 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_1_z_us r 5 7 h20)
    (cut7_4_z_us r 5 1 h19)
    (cut7_9_z_us r 5 4 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed25728 (r : Model) : Yes (asgn r) (seeds 25728) :=
  moveClause r 25728 (sparseMask 0x1fd05ec061b06d0094b095709710a0d0b71310b32033207322732b732e332e5338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 4 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_9_10_us r 4 h11)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_9_z_us r 1 4 h16)
    (cut4_5_z_9s r 1 h9)
    (cut4_10_z_5s r 1 h10)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h17)
    (cut9_5_z_up r 4 9 h18)
    (cut9_10_z_up r 4 5)
    (cut5_1_9_10s r h5)
    (cut5_4_9_us r 1 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)

theorem seed25729 (r : Model) : Yes (asgn r) (seeds 25729) :=
  moveClause r 25729 (sparseMask 0x26702d402f903e2054705ec06f9079e0921094b09610a0d0a5f0b71311b311f314331df31e131e331e5323d323f32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 4 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h19)
    (cut1_9_z_us r 2 4 h18)
    (cut1_6_z_9s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut4_1_z_us r 1 2 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_6_z_9s r 1 h6)
    (cut4_2_z_6s r 1 h14)
    (cut9_1_z_up r 4 2 h21)
    (cut9_4_z_up r 4 1 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut9_2_z_up r 4 6 h22)
    (cut6_1_9_us r 2 h10)
    (cut6_4_9_us r 1 h5)
    (cut6_9_z_us r 9 4 h16)
    (cut6_2_9_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_4_6_us r 1 h15)
    (cut2_9_6_us r 4 h13)
    (cut2_6_z_9s r 6 h11)

theorem seed25730 (r : Model) : Yes (asgn r) (seeds 25730) :=
  moveClause r 25730 (sparseMask 0x26702d4040704ea054705ec06f9079e0921094b09610a0d0ac30b713111311531df31e332413243324d328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 4 9 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h19)
    (cut1_9_z_us r 3 4 h18)
    (cut1_6_z_9s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut4_1_z_us r 1 3 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_6_z_9s r 1 h6)
    (cut4_3_z_6s r 1 h10)
    (cut9_1_z_up r 4 3 h21)
    (cut9_4_z_up r 4 1 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut9_3_z_up r 4 6 h22)
    (cut6_1_9_us r 3 h12)
    (cut6_4_9_us r 1 h5)
    (cut6_9_z_us r 9 4 h16)
    (cut6_3_9_us r 6 h7)
    (cut3_1_6_us r 3 h14)
    (cut3_4_6_us r 1 h11)
    (cut3_9_6_us r 4 h9)
    (cut3_6_z_9s r 6 h8)

theorem seed25731 (r : Model) : Yes (asgn r) (seeds 25731) :=
  moveClause r 25731 (sparseMask 0x1eb02af02d405c705ec06f9079e07b50856094b096109690a0d0b71312d3159315d317f32bd32e732e933f933fb37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_9_7_us r 4 h12)
    (cut1_6_7_9s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_9_z_us r 1 4 h18)
    (cut4_6_z_9s r 1 h10)
    (cut4_7_z_6s r 1 h11)
    (cut9_1_z_up r 4 7 h21)
    (cut9_4_z_up r 4 1 h22)
    (cut9_6_z_up r 4 9 h23)
    (cut9_7_z_up r 4 6 h24)
    (cut6_1_9_7s r h5)
    (cut6_4_9_us r 1 h9)
    (cut6_9_z_us r 9 4 h17)
    (cut6_7_9_us r 6 h8)
    (cut7_1_z_us r 6 7 h20)
    (cut7_4_z_us r 6 1 h19)
    (cut7_9_z_us r 6 4 h16)
    (cut7_6_z_9s r 6 h7)

theorem seed25732 (r : Model) : Yes (asgn r) (seeds 25732) :=
  moveClause r 25732 (sparseMask 0x1fd05ec06f9079e094b096109750a0d0b71314b32033207322732c332e732e9340338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 4 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_9_10_us r 4 h11)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_9_z_us r 1 4 h16)
    (cut4_6_z_9s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut6_1_9_10s r h5)
    (cut6_4_9_us r 1 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed25733 (r : Model) : Yes (asgn r) (seeds 25733) :=
  moveClause r 25733 (sparseMask 0x26702d4040d04ea054705ec07c108560921094b09690a0d0ac30b713151315531e731eb325532573263328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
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
  fiveTest r.q 1 4 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h19)
    (cut1_9_z_us r 3 4 h18)
    (cut1_7_z_9s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut4_1_z_us r 1 3 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_7_z_9s r 1 h6)
    (cut4_3_z_7s r 1 h10)
    (cut9_1_z_up r 4 3 h21)
    (cut9_4_z_up r 4 1 h23)
    (cut9_7_z_up r 4 9 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut7_1_9_us r 3 h12)
    (cut7_4_9_us r 1 h5)
    (cut7_9_z_us r 9 4 h16)
    (cut7_3_9_us r 7 h7)
    (cut3_1_7_us r 3 h14)
    (cut3_4_7_us r 1 h11)
    (cut3_9_7_us r 4 h9)
    (cut3_7_z_9s r 7 h8)

theorem seed25734 (r : Model) : Yes (asgn r) (seeds 25734) :=
  moveClause r 25734 (sparseMask 0x1df02d405ec060f06d007c10856094b09690a0d0b7130d730db31013161316531eb32c532c732eb32ed335b337d337f3529) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7104 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6689 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 4 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h18)
    (cut1_9_5_us r 4 h16)
    (cut1_7_5_9s r h5)
    (cut1_5_z_7s r 5 h15)
    (cut4_1_z_5s r 1 h17)
    (cut4_9_z_us r 1 4 h20)
    (cut4_7_z_9s r 1 h10)
    (cut4_5_z_7s r 1 h12)
    (cut9_1_z_up r 4 5 h21)
    (cut9_4_z_up r 4 1 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut9_5_z_up r 4 7 h23)
    (cut7_1_9_us r 5 h13)
    (cut7_4_9_us r 1 h9)
    (cut7_9_z_us r 9 4 h19)
    (cut7_5_9_us r 7 h6)
    (cut5_1_7_us r 5 h14)
    (cut5_4_7_us r 1 h11)
    (cut5_9_7_us r 4 h8)
    (cut5_7_z_9s r 7 h7)

theorem seed25735 (r : Model) : Yes (asgn r) (seeds 25735) :=
  moveClause r 25735 (sparseMask 0x1f102ae02c302d405db05ec07c1084a0856086d08ee08f6094b0969096e0a0d0b7131753197319b31bb32cd32eb32ed3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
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
  fiveTest r.q 1 4 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h11)
    (cut1_9_8_us r 4 h9)
    (cut1_7_8_9s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut4_1_z_8s r 1 h10)
    (cut4_9_z_us r 1 4 h14)
    (cut4_7_z_9s r 1 h7)
    (cut4_8_z_7s r 1 h8)
    (cut9_1_z_up r 4 8 h18)
    (cut9_4_z_up r 4 1 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut7_1_9_8p r h17)
    (cut7_4_9_us r 1 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_1_z_us r 7 8 h16)
    (cut8_4_z_us r 7 1 h15)
    (cut8_9_z_up r 7 4 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed25736 (r : Model) : Yes (asgn r) (seeds 25736) :=
  moveClause r 25736 (sparseMask 0x1fd02aa05ec07c10856094b0969097909ca0a0d0b71318932033207322732d132eb32ed38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 4 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h11)
    (cut1_9_10_us r 4 h9)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut4_1_z_10s r 1 h10)
    (cut4_9_z_us r 1 4 h14)
    (cut4_7_z_9s r 1 h7)
    (cut4_10_z_7s r 1 h8)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h16)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut7_1_9_10p r h15)
    (cut7_4_9_us r 1 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed25737 (r : Model) : Yes (asgn r) (seeds 25737) :=
  moveClause r 25737 (sparseMask 0x26702c202d4041304d804ea054705da05ec087308f60921094b096e0a0d0ac30b71318f319331ef326b326d327b329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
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
  fiveTest r.q 1 4 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h15)
    (cut1_9_z_us r 3 4 h14)
    (cut1_8_z_9s r 3 h10)
    (cut1_3_z_8s r 3 h12)
    (cut4_1_z_us r 1 3 h16)
    (cut4_9_z_us r 1 4 h13)
    (cut4_8_z_9s r 1 h5)
    (cut4_3_z_8s r 1 h8)
    (cut9_1_z_up r 4 3 h18)
    (cut9_4_z_up r 4 1 h22)
    (cut9_8_z_up r 4 9 h23)
    (cut9_3_z_up r 4 8 h20)
    (cut8_1_9_up r 3 h17)
    (cut8_4_9_up r 1 h21)
    (cut8_9_z_up r 9 4 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_1_8_us r 3 h11)
    (cut3_4_8_us r 1 h9)
    (cut3_9_8_us r 4 h7)
    (cut3_8_z_9s r 8 h6)

theorem seed25738 (r : Model) : Yes (asgn r) (seeds 25738) :=
  moveClause r 25738 (sparseMask 0x1fd05da05ec087308f6094b096e097d0a0d0b7131c332033207322732e132ef38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 4 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_10_us r 1 h10)
    (cut1_9_10_us r 4 h8)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut4_1_z_10s r 1 h9)
    (cut4_9_z_us r 1 4 h12)
    (cut4_8_z_9s r 1 h6)
    (cut4_10_z_8s r 1 h7)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_1_9_10p r )
    (cut8_4_9_up r 1 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed25739 (r : Model) : Yes (asgn r) (seeds 25739) :=
  moveClause r 25739 (sparseMask 0x26702d40311054705ec0921094b09810a0d0a5f0b7131f731f93205320932293297329932f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h15)
    (cut1_9_z_us r 2 4 h14)
    (cut1_10_z_9s r 2 h12)
    (cut1_2_z_10s r 2 h7)
    (cut4_1_z_us r 1 2 h16)
    (cut4_9_z_us r 1 4 h13)
    (cut4_10_z_9s r 1 h5)
    (cut4_2_z_10s r 1 h9)
    (cut9_1_z_up r 4 2 h17)
    (cut9_4_z_up r 4 1 h18)
    (cut9_10_z_up r 4 9)
    (cut9_2_z_10p r 4)
    (cut10_1_z_up r 9 2)
    (cut10_4_z_up r 9 1)
    (cut10_9_z_up r 9 4)
    (cut10_2_z_up r 9 10)
    (cut2_1_10_us r 2 h6)
    (cut2_4_10_us r 1 h10)
    (cut2_9_10_us r 4 h8)
    (cut2_10_z_9s r 10 h11)

theorem seed25740 (r : Model) : Yes (asgn r) (seeds 25740) :=
  moveClause r 25740 (sparseMask 0x26702d4041f054705ec0921094b09810a0d0ac30b7131f731fb31ff3295329b329d32ad32f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h15)
    (cut1_9_z_us r 3 4 h14)
    (cut1_10_z_9s r 3 h12)
    (cut1_3_z_10s r 3 h11)
    (cut4_1_z_us r 1 3 h16)
    (cut4_9_z_us r 1 4 h13)
    (cut4_10_z_9s r 1 h5)
    (cut4_3_z_10s r 1 h7)
    (cut9_1_z_up r 4 3 h17)
    (cut9_4_z_up r 4 1 h18)
    (cut9_10_z_up r 4 9)
    (cut9_3_z_10p r 4)
    (cut10_1_z_up r 9 3)
    (cut10_4_z_up r 9 1)
    (cut10_9_z_up r 9 4)
    (cut10_3_z_up r 9 10)
    (cut3_1_10_us r 3 h10)
    (cut3_4_10_us r 1 h8)
    (cut3_9_10_us r 4 h6)
    (cut3_10_z_9s r 10 h9)

theorem seed25741 (r : Model) : Yes (asgn r) (seeds 25741) :=
  moveClause r 25741 (sparseMask 0x1f102c002d405d805ec0879094b09810a0d0b713197319b31bb322332f132ff3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_8_us r 1 h11)
    (cut1_9_8_us r 4 h9)
    (cut1_10_8_9s r h5)
    (cut1_8_z_10s r 8 h8)
    (cut4_1_z_8s r 1 h10)
    (cut4_9_z_us r 1 4 h12)
    (cut4_10_z_9s r 1 h7)
    (cut4_8_z_10s r 1 h6)
    (cut9_1_z_up r 4 8 h14)
    (cut9_4_z_up r 4 1 h16)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_1_z_up r 9 8)
    (cut10_4_z_up r 9 1)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h13)
    (cut8_4_10_up r 1 h15)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed25742 (r : Model) : Yes (asgn r) (seeds 25742) :=
  moveClause r 25742 (sparseMask 0x1eb02af031105c707df081b099d09b509cd0a0d0aa10b753159315d318932053209321d3221373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1362 r) rfl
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
  fiveTest r.q 1 4 10 2 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h13)
    (cut1_10_7_us r 4 h11)
    (cut1_2_7_10s r h6)
    (cut1_7_z_us r 7 2 h18)
    (cut4_1_z_7s r 1 h12)
    (cut4_10_z_us r 1 4 h15)
    (cut4_2_z_10s r 1 h9)
    (cut4_7_z_us r 1 2 h17)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_7_z_up r 4 2)
    (cut2_1_10_7s r h5)
    (cut2_4_10_us r 1 h10)
    (cut2_10_z_us r 10 4 h16)
    (cut2_7_10_us r 2 h8)
    (cut7_1_z_us r 2 7 h20)
    (cut7_4_z_us r 2 1 h19)
    (cut7_10_z_us r 2 4 h14)
    (cut7_2_z_10s r 2 h7)

theorem seed25743 (r : Model) : Yes (asgn r) (seeds 25743) :=
  moveClause r 25743 (sparseMask 0x1f102c3031103ce05db088f08c5099d09b509d00a0d0aa90b753197319b31c332053209322538173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1366 r) rfl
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
  fiveTest r.q 1 4 10 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h12)
    (cut1_10_8_us r 4 h10)
    (cut1_2_8_10s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut4_1_z_8s r 1 h11)
    (cut4_10_z_us r 1 4 h13)
    (cut4_2_z_10s r 1 h8)
    (cut4_8_z_us r 1 2 h15)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut2_1_10_8s r h5)
    (cut2_4_10_us r 1 h9)
    (cut2_10_z_us r 10 4 h14)
    (cut2_8_10_us r 2 h7)
    (cut8_1_z_us r 2 8 h18)
    (cut8_4_z_us r 2 1 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut8_2_z_10p r 2 h19)

theorem seed25744 (r : Model) : Yes (asgn r) (seeds 25744) :=
  moveClause r 25744 (sparseMask 0x1f702d4041f05ec0921094b09a909b50a0d0b110b7531cf31d331f7329b329d32ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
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
  fiveTest r.q 1 4 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h12)
    (cut1_10_9_us r 4 h10)
    (cut1_3_9_10s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut4_1_z_9s r 1 h11)
    (cut4_10_z_us r 1 4 h13)
    (cut4_3_z_10s r 1 h8)
    (cut4_9_z_us r 1 3 h15)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut3_1_10_9s r h5)
    (cut3_4_10_us r 1 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut3_9_10_us r 3 h7)
    (cut9_1_z_up r 3 9 h17)
    (cut9_4_z_up r 3 1 h18)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)

theorem seed25745 (r : Model) : Yes (asgn r) (seeds 25745) :=
  moveClause r 25745 (sparseMask 0x26702f305470621099109b509bf0a0d0a5f0b7530d930dd310d320b320d320f3211322b322d32f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h19)
    (cut1_10_z_us r 2 4 h18)
    (cut1_5_z_10s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut4_1_z_us r 1 2 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_5_z_10s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut10_1_z_up r 4 2)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut10_2_z_up r 4 5)
    (cut5_1_10_us r 2 h10)
    (cut5_4_10_us r 1 h5)
    (cut5_10_z_us r 10 4 h16)
    (cut5_2_10_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_10_5_us r 4 h13)
    (cut2_5_z_10s r 5 h11)

theorem seed25746 (r : Model) : Yes (asgn r) (seeds 25746) :=
  moveClause r 25746 (sparseMask 0x267040105470621099109b509bf0a0d0ac30b7530cf30d3320b320f322f3231323b329f32a132f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h19)
    (cut1_10_z_us r 3 4 h18)
    (cut1_5_z_10s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut4_1_z_us r 1 3 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_5_z_10s r 1 h6)
    (cut4_3_z_5s r 1 h10)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut10_3_z_up r 4 5)
    (cut5_1_10_us r 3 h12)
    (cut5_4_10_us r 1 h5)
    (cut5_10_z_us r 10 4 h16)
    (cut5_3_10_us r 5 h7)
    (cut3_1_5_us r 3 h14)
    (cut3_4_5_us r 1 h11)
    (cut3_10_5_us r 4 h9)
    (cut3_5_z_10s r 5 h8)

theorem seed25747 (r : Model) : Yes (asgn r) (seeds 25747) :=
  moveClause r 25747 (sparseMask 0x1e5029905b1062106e709b509bf09c70a0d0b7530e33119311d314b32af32f332f5338b338d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 4 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_6_us r 1 h14)
    (cut1_10_6_us r 4 h12)
    (cut1_5_6_10s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut4_1_z_6s r 1 h13)
    (cut4_10_z_us r 1 4 h18)
    (cut4_5_z_10s r 1 h10)
    (cut4_6_z_5s r 1 h11)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut5_1_10_6s r h5)
    (cut5_4_10_us r 1 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_6_10_us r 5 h8)
    (cut6_1_z_us r 5 6 h20)
    (cut6_4_z_us r 5 1 h19)
    (cut6_10_z_us r 5 4 h16)
    (cut6_5_z_10s r 5 h7)

theorem seed25748 (r : Model) : Yes (asgn r) (seeds 25748) :=
  moveClause r 25748 (sparseMask 0x1eb02af05c7062107b109b509bf09cd0a0d0b7530ed3159315d318932b132f332f533913393374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_10_7_us r 4 h12)
    (cut1_5_7_10s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_10_z_us r 1 4 h18)
    (cut4_5_z_10s r 1 h10)
    (cut4_7_z_5s r 1 h11)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut5_1_10_7s r h5)
    (cut5_4_10_us r 1 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_1_z_us r 5 7 h20)
    (cut7_4_z_us r 5 1 h19)
    (cut7_10_z_us r 5 4 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed25749 (r : Model) : Yes (asgn r) (seeds 25749) :=
  moveClause r 25749 (sparseMask 0x26702f9054706ff099109b509c70a0d0a5f0b75311b311f314d3213321532173219323d323f32f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 2 1 h19)
    (cut1_10_z_us r 2 4 h18)
    (cut1_6_z_10s r 2 h12)
    (cut1_2_z_6s r 2 h8)
    (cut4_1_z_us r 1 2 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_6_z_10s r 1 h6)
    (cut4_2_z_6s r 1 h14)
    (cut10_1_z_up r 4 2)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_2_z_up r 4 6)
    (cut6_1_10_us r 2 h10)
    (cut6_4_10_us r 1 h5)
    (cut6_10_z_us r 10 4 h16)
    (cut6_2_10_us r 6 h9)
    (cut2_1_6_us r 2 h7)
    (cut2_4_6_us r 1 h15)
    (cut2_10_6_us r 4 h13)
    (cut2_6_z_10s r 6 h11)

theorem seed25750 (r : Model) : Yes (asgn r) (seeds 25750) :=
  moveClause r 25750 (sparseMask 0x2670407054706ff099109b509c70a0d0ac30b75311131153213321732413243324f32a332a532f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h19)
    (cut1_10_z_us r 3 4 h18)
    (cut1_6_z_10s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut4_1_z_us r 1 3 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_6_z_10s r 1 h6)
    (cut4_3_z_6s r 1 h10)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_3_z_up r 4 6)
    (cut6_1_10_us r 3 h12)
    (cut6_4_10_us r 1 h5)
    (cut6_10_z_us r 10 4 h16)
    (cut6_3_10_us r 6 h7)
    (cut3_1_6_us r 3 h14)
    (cut3_4_6_us r 1 h11)
    (cut3_10_6_us r 4 h9)
    (cut3_6_z_10s r 6 h8)

theorem seed25751 (r : Model) : Yes (asgn r) (seeds 25751) :=
  moveClause r 25751 (sparseMask 0x1df060906ff09b509c70a0d0b7530d730db310b31213125321732b932bb32f732f9334d338b338d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTest r.q 1 4 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h18)
    (cut1_10_5_us r 4 h16)
    (cut1_6_5_10s r h5)
    (cut1_5_z_6s r 5 h15)
    (cut4_1_z_5s r 1 h17)
    (cut4_10_z_us r 1 4 h20)
    (cut4_6_z_10s r 1 h10)
    (cut4_5_z_6s r 1 h12)
    (cut10_1_z_up r 4 5)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_5_z_up r 4 6)
    (cut6_1_10_us r 5 h13)
    (cut6_4_10_us r 1 h9)
    (cut6_10_z_us r 10 4 h19)
    (cut6_5_10_us r 6 h6)
    (cut5_1_6_us r 5 h14)
    (cut5_4_6_us r 1 h11)
    (cut5_10_6_us r 4 h8)
    (cut5_6_z_10s r 6 h7)

theorem seed25752 (r : Model) : Yes (asgn r) (seeds 25752) :=
  moveClause r 25752 (sparseMask 0x1eb02af05c706ff07b509b509c709cd0a0d0b75312d3159315d318932bd32f732f934073409374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 4 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_7_us r 1 h14)
    (cut1_10_7_us r 4 h12)
    (cut1_6_7_10s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut4_1_z_7s r 1 h13)
    (cut4_10_z_us r 1 4 h18)
    (cut4_6_z_10s r 1 h10)
    (cut4_7_z_6s r 1 h11)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut6_1_10_7s r h5)
    (cut6_4_10_us r 1 h9)
    (cut6_10_z_us r 10 4 h17)
    (cut6_7_10_us r 6 h8)
    (cut7_1_z_us r 6 7 h20)
    (cut7_4_z_us r 6 1 h19)
    (cut7_10_z_us r 6 4 h16)
    (cut7_6_z_10s r 6 h7)

theorem seed25753 (r : Model) : Yes (asgn r) (seeds 25753) :=
  moveClause r 25753 (sparseMask 0x1f702d405ec06ff090109b509c70a0d0b75314131cf31d331f732c132f732f9341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 4 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h13)
    (cut1_10_9_us r 4 h11)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut4_1_z_9s r 1 h12)
    (cut4_10_z_us r 1 4 h16)
    (cut4_6_z_10s r 1 h9)
    (cut4_9_z_6s r 1 h10)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut6_1_10_9s r h5)
    (cut6_4_10_us r 1 h8)
    (cut6_10_z_us r 10 4 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_1_z_up r 6 9 h17)
    (cut9_4_z_up r 6 1 h18)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)

theorem seed25754 (r : Model) : Yes (asgn r) (seeds 25754) :=
  moveClause r 25754 (sparseMask 0x267040d054707c7099109b509cd0a0d0ac30b7531513155321b321f32553257326532a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 4 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h19)
    (cut1_10_z_us r 3 4 h18)
    (cut1_7_z_10s r 3 h13)
    (cut1_3_z_7s r 3 h15)
    (cut4_1_z_us r 1 3 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_7_z_10s r 1 h6)
    (cut4_3_z_7s r 1 h10)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut10_3_z_up r 4 7)
    (cut7_1_10_us r 3 h12)
    (cut7_4_10_us r 1 h5)
    (cut7_10_z_us r 10 4 h16)
    (cut7_3_10_us r 7 h7)
    (cut3_1_7_us r 3 h14)
    (cut3_4_7_us r 1 h11)
    (cut3_10_7_us r 4 h9)
    (cut3_7_z_10s r 7 h8)

theorem seed25755 (r : Model) : Yes (asgn r) (seeds 25755) :=
  moveClause r 25755 (sparseMask 0x1df060f07c709b509cd0a0d0b7530d730db310b31613165321f32c532c732fb32fd335f33913393353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTest r.q 1 4 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_5_us r 1 h18)
    (cut1_10_5_us r 4 h16)
    (cut1_7_5_10s r h5)
    (cut1_5_z_7s r 5 h15)
    (cut4_1_z_5s r 1 h17)
    (cut4_10_z_us r 1 4 h20)
    (cut4_7_z_10s r 1 h10)
    (cut4_5_z_7s r 1 h12)
    (cut10_1_z_up r 4 5)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut7_1_10_us r 5 h13)
    (cut7_4_10_us r 1 h9)
    (cut7_10_z_us r 10 4 h19)
    (cut7_5_10_us r 7 h6)
    (cut5_1_7_us r 5 h14)
    (cut5_4_7_us r 1 h11)
    (cut5_10_7_us r 4 h8)
    (cut5_7_z_10s r 7 h7)

theorem seed25756 (r : Model) : Yes (asgn r) (seeds 25756) :=
  moveClause r 25756 (sparseMask 0x1e506ed07c709b509cd0a0d0b753119311d314b3169316d321f32c932cb32fb32fd33e7340734093649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTest r.q 1 4 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_6_us r 1 h18)
    (cut1_10_6_us r 4 h16)
    (cut1_7_6_10s r h5)
    (cut1_6_z_7s r 6 h15)
    (cut4_1_z_6s r 1 h17)
    (cut4_10_z_us r 1 4 h20)
    (cut4_7_z_10s r 1 h10)
    (cut4_6_z_7s r 1 h12)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut7_1_10_us r 6 h13)
    (cut7_4_10_us r 1 h9)
    (cut7_10_z_us r 10 4 h19)
    (cut7_6_10_us r 7 h6)
    (cut6_1_7_us r 6 h14)
    (cut6_4_7_us r 1 h11)
    (cut6_10_7_us r 4 h8)
    (cut6_7_z_10s r 7 h7)

theorem seed25757 (r : Model) : Yes (asgn r) (seeds 25757) :=
  moveClause r 25757 (sparseMask 0x1f102ac02c305db07c70848086d08ec09b509cd09d00a0d0b7531753197319b31c332cd32fb32fd382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_8_us r 1 h11)
    (cut1_10_8_us r 4 h9)
    (cut1_7_8_10s r h5)
    (cut1_8_z_7s r 8 h12)
    (cut4_1_z_8s r 1 h10)
    (cut4_10_z_us r 1 4 h14)
    (cut4_7_z_10s r 1 h7)
    (cut4_8_z_7s r 1 h8)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut7_1_10_8p r h17)
    (cut7_4_10_us r 1 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_1_z_us r 7 8 h16)
    (cut8_4_z_us r 7 1 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed25758 (r : Model) : Yes (asgn r) (seeds 25758) :=
  moveClause r 25758 (sparseMask 0x1f702aa02d405ec07c70905096609b509cd0a0d0b75317f31cf31d331f732cf32fb32fd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 4 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_10_9_us r 4 h9)
    (cut1_7_9_10s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut4_1_z_9s r 1 h10)
    (cut4_10_z_us r 1 4 h14)
    (cut4_7_z_10s r 1 h7)
    (cut4_9_z_7s r 1 h8)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_1_10_9p r h15)
    (cut7_4_10_us r 1 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_1_z_up r 7 9 h16)
    (cut9_4_z_up r 7 1 h17)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed25759 (r : Model) : Yes (asgn r) (seeds 25759) :=
  moveClause r 25759 (sparseMask 0x26702c0041304d6054705d80879099109b509d00a0d0ac30b75318f31933223326b326d327d32ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 4 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_4_z_us r 3 1 h15)
    (cut1_10_z_us r 3 4 h14)
    (cut1_8_z_10s r 3 h10)
    (cut1_3_z_8s r 3 h12)
    (cut4_1_z_us r 1 3 h16)
    (cut4_10_z_us r 1 4 h13)
    (cut4_8_z_10s r 1 h5)
    (cut4_3_z_8s r 1 h8)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut10_3_z_up r 4 8)
    (cut8_1_10_up r 3 h17)
    (cut8_4_10_up r 1 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_1_8_us r 3 h11)
    (cut3_4_8_us r 1 h9)
    (cut3_10_8_us r 4 h7)
    (cut3_8_z_10s r 8 h6)

end ElevenFiveSAT
