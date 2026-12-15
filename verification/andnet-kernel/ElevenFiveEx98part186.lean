import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29760 (r : Model) : Yes (asgn r) (seeds 29760) :=
  moveClause r 29760 (sparseMask 0x4100dd018f01ab02af02c3042304c504d906f3079107b5084b087d08b308e308ef0a4f0ac10b0b3087308d312b312d3133313b31513155317532493273327533eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq531 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 0 3 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_3_7_us r 0 h15)
    (cut1_8_7_us r 3 h13)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_3_z_us r 1 0 h30)
    (cut0_8_z_us r 1 3 h25)
    (cut0_6_z_8s r 1 h17)
    (cut0_7_z_6s r 1 h19)
    (cut3_1_z_7s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_8_z_us r 0 3 h24)
    (cut3_6_z_8s r 0 h11)
    (cut3_7_z_6s r 0 h12)
    (cut8_1_z_us r 3 7 h31)
    (cut8_0_z_us r 3 1 h33)
    (cut8_3_z_us r 3 0 h28)
    (cut8_6_z_us r 3 8 h27)
    (cut8_7_z_us r 3 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_0_8_us r 1 h16)
    (cut6_3_8_us r 0 h10)
    (cut6_8_z_us r 8 3 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h32)
    (cut7_0_z_us r 6 1 h34)
    (cut7_3_z_us r 6 0 h29)
    (cut7_8_z_us r 6 3 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29761 (r : Model) : Yes (asgn r) (seeds 29761) :=
  moveClause r 29761 (sparseMask 0x4b00dd01ab01c002c302d4042304d904ea061b06c006d0086508f60913093d0957096e0a4f0ac10b113093309930f530f730fd3105318f319331bb3237328732893383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6574 r) rfl
  let h16 := neg h (eq6570 r) rfl
  let h17 := neg h (eq6567 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 3 9 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h19)
    (cut1_3_8_us r 0 h14)
    (cut1_9_8_us r 3 h12)
    (cut1_5_8_9s r h7)
    (cut1_8_z_5s r 8 h17)
    (cut0_1_z_8s r 1 h20)
    (cut0_3_z_us r 1 0 h25)
    (cut0_9_z_us r 1 3 h23)
    (cut0_5_z_9s r 1 h16)
    (cut0_8_z_5s r 1 h18)
    (cut3_1_z_8s r 0 h13)
    (cut3_0_z_us r 0 1 h28)
    (cut3_9_z_us r 0 3 h22)
    (cut3_5_z_9s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut9_1_z_up r 3 8 h30)
    (cut9_0_z_up r 3 1 h29)
    (cut9_3_z_up r 3 0 h31)
    (cut9_5_z_up r 3 9 h33)
    (cut9_8_z_up r 3 5 h34)
    (cut5_1_9_8s r h6)
    (cut5_0_9_us r 1 h15)
    (cut5_3_9_us r 0 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_8_9_us r 5 h8)
    (cut8_1_z_us r 5 8 h26)
    (cut8_0_z_us r 5 1 h27)
    (cut8_3_z_us r 5 0 h24)
    (cut8_9_z_up r 5 3 h35)
    (cut8_5_z_9p r 5 h32)

theorem seed29762 (r : Model) : Yes (asgn r) (seeds 29762) :=
  moveClause r 29762 (sparseMask 0x5f00dd01c0042304ea061b06d00913093d095709710a4f0ac10b1130ab30b130fd31053109310b31fb31ff3227323b32873289338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7554 r) rfl
  let h7 := neg h (eq7553 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6574 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 0 3 9 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h19)
    (cut1_3_10_us r 0 h14)
    (cut1_9_10_us r 3 h12)
    (cut1_5_10_9s r h7)
    (cut1_10_z_5s r 10 h15)
    (cut0_1_z_10s r 1 h20)
    (cut0_3_z_us r 1 0 h24)
    (cut0_9_z_us r 1 3 h23)
    (cut0_5_z_9s r 1 h18)
    (cut0_10_z_5s r 1 h16)
    (cut3_1_z_10s r 0 h13)
    (cut3_0_z_us r 0 1 h25)
    (cut3_9_z_us r 0 3 h22)
    (cut3_5_z_9s r 0 h10)
    (cut3_10_z_5s r 0 h11)
    (cut9_1_z_10p r 3)
    (cut9_0_z_up r 3 1 h26)
    (cut9_3_z_up r 3 0 h27)
    (cut9_5_z_up r 3 9 h28)
    (cut9_10_z_up r 3 5)
    (cut5_1_9_10s r h6)
    (cut5_0_9_us r 1 h17)
    (cut5_3_9_us r 0 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_1_z_up r 5 10)
    (cut10_0_z_up r 5 1)
    (cut10_3_z_up r 5 0)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed29763 (r : Model) : Yes (asgn r) (seeds 29763) :=
  moveClause r 29763 (sparseMask 0x4b00dd01ab01c002ae02c302d4042304d904ea07c1084a0856086d08ee08f60913093d0969096e0a4f0ac10b113093309931733175317b3183318f319331bb3261328f32913813) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6520 r) rfl
  let h18 := neg h (eq6517 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq355 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq112 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 3 9 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h17)
    (cut1_3_8_us r 0 h12)
    (cut1_9_8_us r 3 h10)
    (cut1_7_8_9s r h6)
    (cut1_8_z_7s r 8 h15)
    (cut0_1_z_8s r 1 h18)
    (cut0_3_z_us r 1 0 h23)
    (cut0_9_z_us r 1 3 h21)
    (cut0_7_z_9s r 1 h14)
    (cut0_8_z_7s r 1 h16)
    (cut3_1_z_8s r 0 h11)
    (cut3_0_z_us r 0 1 h26)
    (cut3_9_z_us r 0 3 h20)
    (cut3_7_z_9s r 0 h8)
    (cut3_8_z_7s r 0 h9)
    (cut9_1_z_up r 3 8 h29)
    (cut9_0_z_up r 3 1 h27)
    (cut9_3_z_up r 3 0 h30)
    (cut9_7_z_up r 3 9 h32)
    (cut9_8_z_up r 3 7 h34)
    (cut7_1_9_8p r h28)
    (cut7_0_9_us r 1 h13)
    (cut7_3_9_us r 0 h7)
    (cut7_9_z_us r 9 3 h19)
    (cut7_8_9_up r 7 h33)
    (cut8_1_z_us r 7 8 h24)
    (cut8_0_z_us r 7 1 h25)
    (cut8_3_z_us r 7 0 h22)
    (cut8_9_z_up r 7 3 h35)
    (cut8_7_z_9p r 7 h31)

theorem seed29764 (r : Model) : Yes (asgn r) (seeds 29764) :=
  moveClause r 29764 (sparseMask 0x5f00dd01aa01c0042304d804ea087308f60913093d096e097d0a4f0ac10b1130ab30b131b731c131c331fb31ff3227327d329338b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6532 r) rfl
  let h16 := neg h (eq6529 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 3 9 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h15)
    (cut1_3_10_us r 0 h11)
    (cut1_9_10_us r 3 h9)
    (cut1_8_10_9s r h6)
    (cut1_10_z_8s r 10 h12)
    (cut0_1_z_10s r 1 h16)
    (cut0_3_z_us r 1 0 h19)
    (cut0_9_z_us r 1 3 h18)
    (cut0_8_z_9s r 1 h14)
    (cut0_10_z_8s r 1 h13)
    (cut3_1_z_10s r 0 h10)
    (cut3_0_z_us r 0 1 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_8_z_9s r 0 h7)
    (cut3_10_z_8s r 0 h8)
    (cut9_1_z_10p r 3)
    (cut9_0_z_up r 3 1 h22)
    (cut9_3_z_up r 3 0 h24)
    (cut9_8_z_up r 3 9 h25)
    (cut9_10_z_up r 3 8)
    (cut8_1_9_10p r )
    (cut8_0_9_up r 1 h21)
    (cut8_3_9_up r 0 h23)
    (cut8_9_z_up r 9 3 h26)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_3_z_up r 8 0)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed29765 (r : Model) : Yes (asgn r) (seeds 29765) :=
  moveClause r 29765 (sparseMask 0x4b00dd01ab02c3042304d9062106be0865098509a909bf09d00a4f0ac10b153093309930f530f73107310f318f319331c33237329f32a1339738233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6567 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 0 3 10 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h19)
    (cut1_3_8_us r 0 h14)
    (cut1_10_8_us r 3 h12)
    (cut1_5_8_10s r h7)
    (cut1_8_z_5s r 8 h17)
    (cut0_1_z_8s r 1 h20)
    (cut0_3_z_us r 1 0 h25)
    (cut0_10_z_us r 1 3 h23)
    (cut0_5_z_10s r 1 h16)
    (cut0_8_z_5s r 1 h18)
    (cut3_1_z_8s r 0 h13)
    (cut3_0_z_us r 0 1 h28)
    (cut3_10_z_us r 0 3 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut10_1_z_up r 3 8)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_1_10_8s r h6)
    (cut5_0_10_us r 1 h15)
    (cut5_3_10_us r 0 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_1_z_us r 5 8 h26)
    (cut8_0_z_us r 5 1 h27)
    (cut8_3_z_us r 5 0 h24)
    (cut8_10_z_up r 5 3 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29766 (r : Model) : Yes (asgn r) (seeds 29766) :=
  moveClause r 29766 (sparseMask 0x5500dd01c002d4042304ea062108fd098509a909bf0a4f0ac10b15309f30a530ff31013107310f31c731cb31f73239329f32a1339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7554 r) rfl
  let h7 := neg h (eq7553 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6572 r) rfl
  let h18 := neg h (eq6571 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 1 0 3 10 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_3_9_us r 0 h14)
    (cut1_10_9_us r 3 h12)
    (cut1_5_9_10s r h7)
    (cut1_9_z_5s r 9 h17)
    (cut0_1_z_9s r 1 h20)
    (cut0_3_z_us r 1 0 h24)
    (cut0_10_z_us r 1 3 h23)
    (cut0_5_z_10s r 1 h16)
    (cut0_9_z_5s r 1 h18)
    (cut3_1_z_9s r 0 h13)
    (cut3_0_z_us r 0 1 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_9_z_5s r 0 h11)
    (cut10_1_z_up r 3 9)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_1_10_9s r h6)
    (cut5_0_10_us r 1 h15)
    (cut5_3_10_us r 0 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_1_z_up r 5 9 h27)
    (cut9_0_z_up r 5 1 h26)
    (cut9_3_z_up r 5 0 h28)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed29767 (r : Model) : Yes (asgn r) (seeds 29767) :=
  moveClause r 29767 (sparseMask 0x5500dd01c002d4042304ea06ff0901098509a909c70a4f0ac10b15309f30a5313f31413147314f31c731cb31f7324d32a332a5341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7556 r) rfl
  let h7 := neg h (eq7555 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6607 r) rfl
  let h17 := neg h (eq6604 r) rfl
  let h18 := neg h (eq6603 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 1 0 3 10 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_3_9_us r 0 h14)
    (cut1_10_9_us r 3 h12)
    (cut1_6_9_10s r h7)
    (cut1_9_z_6s r 9 h17)
    (cut0_1_z_9s r 1 h20)
    (cut0_3_z_us r 1 0 h24)
    (cut0_10_z_us r 1 3 h23)
    (cut0_6_z_10s r 1 h16)
    (cut0_9_z_6s r 1 h18)
    (cut3_1_z_9s r 0 h13)
    (cut3_0_z_us r 0 1 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_6_z_10s r 0 h10)
    (cut3_9_z_6s r 0 h11)
    (cut10_1_z_up r 3 9)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_1_10_9s r h6)
    (cut6_0_10_us r 1 h15)
    (cut6_3_10_us r 0 h9)
    (cut6_10_z_us r 10 3 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_1_z_up r 6 9 h27)
    (cut9_0_z_up r 6 1 h26)
    (cut9_3_z_up r 6 0 h28)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed29768 (r : Model) : Yes (asgn r) (seeds 29768) :=
  moveClause r 29768 (sparseMask 0x5500dd01c002aa02d4042304ea07c709050966098509a909cd0a4f0ac10b15309f30a5317d317f3185318d31c731cb31f7326332a732a938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6634 r) rfl
  let h17 := neg h (eq6526 r) rfl
  let h18 := neg h (eq6523 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq342 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 1 0 3 10 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h17)
    (cut1_3_9_us r 0 h12)
    (cut1_10_9_us r 3 h10)
    (cut1_7_9_10s r h6)
    (cut1_9_z_7s r 9 h15)
    (cut0_1_z_9s r 1 h18)
    (cut0_3_z_us r 1 0 h22)
    (cut0_10_z_us r 1 3 h21)
    (cut0_7_z_10s r 1 h14)
    (cut0_9_z_7s r 1 h16)
    (cut3_1_z_9s r 0 h11)
    (cut3_0_z_us r 0 1 h23)
    (cut3_10_z_us r 0 3 h20)
    (cut3_7_z_10s r 0 h8)
    (cut3_9_z_7s r 0 h9)
    (cut10_1_z_up r 3 9)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut7_1_10_9p r h25)
    (cut7_0_10_us r 1 h13)
    (cut7_3_10_us r 0 h7)
    (cut7_10_z_us r 10 3 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_1_z_up r 7 9 h26)
    (cut9_0_z_up r 7 1 h24)
    (cut9_3_z_up r 7 0 h27)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)

theorem seed29769 (r : Model) : Yes (asgn r) (seeds 29769) :=
  moveClause r 29769 (sparseMask 0x4b0117018f01ab02c3052b05c705db060f06af06c107cb081b082d084b086508ef0a4f0b230b633093309930e930f130f530f73197319b31af31b332b332c532c73357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6649 r) rfl
  let h15 := neg h (eq6647 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6564 r) rfl
  let h19 := neg h (eq6560 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq751 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq663 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 0 4 7 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h20)
    (cut1_4_8_us r 0 h15)
    (cut1_7_8_us r 4 h13)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h16)
    (cut0_1_z_8s r 1 h21)
    (cut0_4_z_us r 1 0 h31)
    (cut0_7_z_us r 1 4 h26)
    (cut0_5_z_7s r 1 h19)
    (cut0_8_z_5s r 1 h17)
    (cut4_1_z_8s r 0 h14)
    (cut4_0_z_us r 0 1 h35)
    (cut4_7_z_us r 0 4 h25)
    (cut4_5_z_7s r 0 h10)
    (cut4_8_z_5s r 0 h11)
    (cut7_1_z_8s r 4 h12)
    (cut7_0_z_us r 4 1 h34)
    (cut7_4_z_us r 4 0 h30)
    (cut7_5_z_us r 4 7 h28)
    (cut7_8_z_us r 4 5 h22)
    (cut5_1_7_8s r h6)
    (cut5_0_7_us r 1 h18)
    (cut5_4_7_us r 0 h9)
    (cut5_7_z_us r 7 4 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_1_z_us r 5 8 h32)
    (cut8_0_z_us r 5 1 h33)
    (cut8_4_z_us r 5 0 h29)
    (cut8_7_z_us r 5 4 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29770 (r : Model) : Yes (asgn r) (seeds 29770) :=
  moveClause r 29770 (sparseMask 0x410117018f01ab02af02c3052b05c705db061506c107b1084b087d08c508d508ef0a4f0b230b6b3087308d30eb30ed30f330fb3159315d317532b132d332d53369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6562 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 0 4 8 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_4_7_us r 0 h15)
    (cut1_8_7_us r 4 h13)
    (cut1_5_7_8s r h7)
    (cut1_7_z_5s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_4_z_us r 1 0 h30)
    (cut0_8_z_us r 1 4 h25)
    (cut0_5_z_8s r 1 h17)
    (cut0_7_z_5s r 1 h19)
    (cut4_1_z_7s r 0 h14)
    (cut4_0_z_us r 0 1 h35)
    (cut4_8_z_us r 0 4 h24)
    (cut4_5_z_8s r 0 h11)
    (cut4_7_z_5s r 0 h12)
    (cut8_1_z_us r 4 7 h31)
    (cut8_0_z_us r 4 1 h33)
    (cut8_4_z_us r 4 0 h28)
    (cut8_5_z_us r 4 8 h27)
    (cut8_7_z_us r 4 5 h26)
    (cut5_1_8_7s r h6)
    (cut5_0_8_us r 1 h16)
    (cut5_4_8_us r 0 h10)
    (cut5_8_z_us r 8 4 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_1_z_us r 5 7 h32)
    (cut7_0_z_us r 5 1 h34)
    (cut7_4_z_us r 5 0 h29)
    (cut7_8_z_us r 5 4 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29771 (r : Model) : Yes (asgn r) (seeds 29771) :=
  moveClause r 29771 (sparseMask 0x55011701ab01c002c202d4052b05db05ec061506c106d0087d08c508d508f608fd096e0a4f0b230b6b309f30a530f330fb30ff310131cf31d331ef32b532d332d5336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6677 r) rfl
  let h14 := neg h (eq6675 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6569 r) rfl
  let h18 := neg h (eq6565 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1088 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq663 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 4 8 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_4_9_us r 0 h14)
    (cut1_8_9_us r 4 h12)
    (cut1_5_9_8s r h7)
    (cut1_9_z_5s r 9 h15)
    (cut0_1_z_9s r 1 h20)
    (cut0_4_z_us r 1 0 h26)
    (cut0_8_z_us r 1 4 h23)
    (cut0_5_z_8s r 1 h18)
    (cut0_9_z_5s r 1 h16)
    (cut4_1_z_9s r 0 h13)
    (cut4_0_z_us r 0 1 h28)
    (cut4_8_z_us r 0 4 h22)
    (cut4_5_z_8s r 0 h10)
    (cut4_9_z_5s r 0 h11)
    (cut8_1_z_9p r 4 h30)
    (cut8_0_z_us r 4 1 h27)
    (cut8_4_z_us r 4 0 h25)
    (cut8_5_z_us r 4 8 h24)
    (cut8_9_z_up r 4 5 h35)
    (cut5_1_8_9s r h6)
    (cut5_0_8_us r 1 h17)
    (cut5_4_8_us r 0 h9)
    (cut5_8_z_us r 8 4 h21)
    (cut5_9_8_us r 5 h8)
    (cut9_1_z_up r 5 9 h31)
    (cut9_0_z_up r 5 1 h29)
    (cut9_4_z_up r 5 0 h32)
    (cut9_8_z_up r 5 4 h34)
    (cut9_5_z_up r 5 8 h33)

theorem seed29772 (r : Model) : Yes (asgn r) (seeds 29772) :=
  moveClause r 29772 (sparseMask 0x410117018f01ab02af02c3052b05c705db06f3079107b5084b087d08c508e308ef0a4f0b230b6b3087308d312b312d3133313b3159315d317532bd32d732d933eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 0 4 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_4_7_us r 0 h15)
    (cut1_8_7_us r 4 h13)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_4_z_us r 1 0 h30)
    (cut0_8_z_us r 1 4 h25)
    (cut0_6_z_8s r 1 h17)
    (cut0_7_z_6s r 1 h19)
    (cut4_1_z_7s r 0 h14)
    (cut4_0_z_us r 0 1 h35)
    (cut4_8_z_us r 0 4 h24)
    (cut4_6_z_8s r 0 h11)
    (cut4_7_z_6s r 0 h12)
    (cut8_1_z_us r 4 7 h31)
    (cut8_0_z_us r 4 1 h33)
    (cut8_4_z_us r 4 0 h28)
    (cut8_6_z_us r 4 8 h27)
    (cut8_7_z_us r 4 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_0_8_us r 1 h16)
    (cut6_4_8_us r 0 h10)
    (cut6_8_z_us r 8 4 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h32)
    (cut7_0_z_us r 6 1 h34)
    (cut7_4_z_us r 6 0 h29)
    (cut7_8_z_us r 6 4 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29773 (r : Model) : Yes (asgn r) (seeds 29773) :=
  moveClause r 29773 (sparseMask 0x4b011701ab01c002ae02c302d4052b05db05ec07c1084a0856086d08ee08f60913094b0969096e0a4f0b230b713093309931733175317b31833197319b31bb32cd32eb32ed3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6520 r) rfl
  let h18 := neg h (eq6517 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq355 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 4 9 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h17)
    (cut1_4_8_us r 0 h12)
    (cut1_9_8_us r 4 h10)
    (cut1_7_8_9s r h6)
    (cut1_8_z_7s r 8 h15)
    (cut0_1_z_8s r 1 h18)
    (cut0_4_z_us r 1 0 h23)
    (cut0_9_z_us r 1 4 h21)
    (cut0_7_z_9s r 1 h14)
    (cut0_8_z_7s r 1 h16)
    (cut4_1_z_8s r 0 h11)
    (cut4_0_z_us r 0 1 h26)
    (cut4_9_z_us r 0 4 h20)
    (cut4_7_z_9s r 0 h8)
    (cut4_8_z_7s r 0 h9)
    (cut9_1_z_up r 4 8 h29)
    (cut9_0_z_up r 4 1 h27)
    (cut9_4_z_up r 4 0 h30)
    (cut9_7_z_up r 4 9 h32)
    (cut9_8_z_up r 4 7 h34)
    (cut7_1_9_8p r h28)
    (cut7_0_9_us r 1 h13)
    (cut7_4_9_us r 0 h7)
    (cut7_9_z_us r 9 4 h19)
    (cut7_8_9_up r 7 h33)
    (cut8_1_z_us r 7 8 h24)
    (cut8_0_z_us r 7 1 h25)
    (cut8_4_z_us r 7 0 h22)
    (cut8_9_z_up r 7 4 h35)
    (cut8_7_z_9p r 7 h31)

theorem seed29774 (r : Model) : Yes (asgn r) (seeds 29774) :=
  moveClause r 29774 (sparseMask 0x5f011701aa01c0052b05da05ec087308f60913094b096e097d0a4f0b230b7130ab30b131b731c131c332033207322732e132ef38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6532 r) rfl
  let h16 := neg h (eq6529 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 4 9 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h15)
    (cut1_4_10_us r 0 h11)
    (cut1_9_10_us r 4 h9)
    (cut1_8_10_9s r h6)
    (cut1_10_z_8s r 10 h12)
    (cut0_1_z_10s r 1 h16)
    (cut0_4_z_us r 1 0 h19)
    (cut0_9_z_us r 1 4 h18)
    (cut0_8_z_9s r 1 h14)
    (cut0_10_z_8s r 1 h13)
    (cut4_1_z_10s r 0 h10)
    (cut4_0_z_us r 0 1 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_8_z_9s r 0 h7)
    (cut4_10_z_8s r 0 h8)
    (cut9_1_z_10p r 4)
    (cut9_0_z_up r 4 1 h22)
    (cut9_4_z_up r 4 0 h24)
    (cut9_8_z_up r 4 9 h25)
    (cut9_10_z_up r 4 8)
    (cut8_1_9_10p r )
    (cut8_0_9_up r 1 h21)
    (cut8_4_9_up r 0 h23)
    (cut8_9_z_up r 9 4 h26)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_4_z_up r 8 0)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed29775 (r : Model) : Yes (asgn r) (seeds 29775) :=
  moveClause r 29775 (sparseMask 0x55011701c002d4052b05ec062108fd098509b509bf0a4f0b230b75309f30a530ff31013107310f31cf31d331f732b532f332f5339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7554 r) rfl
  let h7 := neg h (eq7553 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6677 r) rfl
  let h14 := neg h (eq6675 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6572 r) rfl
  let h18 := neg h (eq6571 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq663 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 1 0 4 10 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_4_9_us r 0 h14)
    (cut1_10_9_us r 4 h12)
    (cut1_5_9_10s r h7)
    (cut1_9_z_5s r 9 h17)
    (cut0_1_z_9s r 1 h20)
    (cut0_4_z_us r 1 0 h24)
    (cut0_10_z_us r 1 4 h23)
    (cut0_5_z_10s r 1 h16)
    (cut0_9_z_5s r 1 h18)
    (cut4_1_z_9s r 0 h13)
    (cut4_0_z_us r 0 1 h25)
    (cut4_10_z_us r 0 4 h22)
    (cut4_5_z_10s r 0 h10)
    (cut4_9_z_5s r 0 h11)
    (cut10_1_z_up r 4 9)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_1_10_9s r h6)
    (cut5_0_10_us r 1 h15)
    (cut5_4_10_us r 0 h9)
    (cut5_10_z_us r 10 4 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_1_z_up r 5 9 h27)
    (cut9_0_z_up r 5 1 h26)
    (cut9_4_z_up r 5 0 h28)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed29776 (r : Model) : Yes (asgn r) (seeds 29776) :=
  moveClause r 29776 (sparseMask 0x55011701a601c002d4052b05d805ec08790909098509b509d00a4f0b230b75309f30a531b931bb31bf31cf31d331f732df32ff38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6526 r) rfl
  let h16 := neg h (eq6523 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 0 4 10 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h15)
    (cut1_4_9_us r 0 h11)
    (cut1_10_9_us r 4 h9)
    (cut1_8_9_10s r h6)
    (cut1_9_z_8s r 9 h13)
    (cut0_1_z_9s r 1 h16)
    (cut0_4_z_us r 1 0 h19)
    (cut0_10_z_us r 1 4 h18)
    (cut0_8_z_10s r 1 h12)
    (cut0_9_z_8s r 1 h14)
    (cut4_1_z_9s r 0 h10)
    (cut4_0_z_us r 0 1 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_8_z_10s r 0 h7)
    (cut4_9_z_8s r 0 h8)
    (cut10_1_z_up r 4 9)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_1_10_9p r )
    (cut8_0_10_up r 1 h21)
    (cut8_4_10_up r 0 h24)
    (cut8_10_z_up r 10 4 h26)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h23)
    (cut9_0_z_up r 8 1 h22)
    (cut9_4_z_up r 8 0 h25)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed29777 (r : Model) : Yes (asgn r) (seeds 29777) :=
  moveClause r 29777 (sparseMask 0x410145016d018f02af0509059905b105c706250685069b06af0703076f078107b5083d0a4f0b590b813087308d30b730b9312b312d316131653169316d32af334134fb34fd35cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7187 r) rfl
  let h7 := neg h (eq7082 r) rfl
  let h8 := neg h (eq7081 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6787 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq6514 r) rfl
  let h20 := neg h (eq6511 r) rfl
  let h21 := neg h (eq1056 r) rfl
  let h22 := neg h (eq962 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq899 r) rfl
  let h25 := neg h (eq857 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq836 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq730 r) rfl
  let h31 := neg h (eq718 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq164 r) rfl
  sixTest r.q 1 0 5 4 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h19)
    (cut1_5_7_us r 0 h14)
    (cut1_4_7_5s r h8)
    (cut1_6_7_us r 4 h12)
    (cut1_7_z_6s r 7 h15)
    (cut0_1_z_7s r 1 h20)
    (cut0_5_z_us r 1 0 h28)
    (cut0_4_z_5s r 1 h18)
    (cut0_6_z_us r 1 4 h24)
    (cut0_7_z_6s r 1 h16)
    (cut5_1_z_7s r 0 h13)
    (cut5_0_z_us r 0 1 h35)
    (cut5_4_z_us r 0 5 h31)
    (cut5_6_z_us r 0 4 h23)
    (cut5_7_z_6s r 0 h9)
    (cut4_1_5_7s r h7)
    (cut4_0_5_us r 1 h17)
    (cut4_5_z_us r 5 0 h27)
    (cut4_6_5_us r 4 h10)
    (cut4_7_5_6s r h6)
    (cut6_1_z_7s r 4 h11)
    (cut6_0_z_us r 4 1 h34)
    (cut6_5_z_us r 4 0 h26)
    (cut6_4_z_us r 4 5 h30)
    (cut6_7_z_us r 4 6 h21)
    (cut7_1_z_us r 6 7 h32)
    (cut7_0_z_us r 6 1 h33)
    (cut7_5_z_us r 6 0 h25)
    (cut7_4_z_us r 6 5 h29)
    (cut7_6_z_us r 6 4 h22)

theorem seed29778 (r : Model) : Yes (asgn r) (seeds 29778) :=
  moveClause r 29778 (sparseMask 0x4b0145016d01ab02c30509059905b105db06250685069b06c10703076f0791086908e30a4f0b590b813093309930b730b931353137319f31a331a731ab32af3345350f351135d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7188 r) rfl
  let h7 := neg h (eq7092 r) rfl
  let h8 := neg h (eq7091 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6787 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq899 r) rfl
  let h25 := neg h (eq866 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq836 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq751 r) rfl
  let h30 := neg h (eq730 r) rfl
  let h31 := neg h (eq718 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq164 r) rfl
  sixTest r.q 1 0 5 4 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h19)
    (cut1_5_8_us r 0 h14)
    (cut1_4_8_5s r h8)
    (cut1_6_8_us r 4 h12)
    (cut1_8_z_6s r 8 h15)
    (cut0_1_z_8s r 1 h20)
    (cut0_5_z_us r 1 0 h28)
    (cut0_4_z_5s r 1 h18)
    (cut0_6_z_us r 1 4 h24)
    (cut0_8_z_6s r 1 h16)
    (cut5_1_z_8s r 0 h13)
    (cut5_0_z_us r 0 1 h35)
    (cut5_4_z_us r 0 5 h31)
    (cut5_6_z_us r 0 4 h23)
    (cut5_8_z_6s r 0 h9)
    (cut4_1_5_8s r h7)
    (cut4_0_5_us r 1 h17)
    (cut4_5_z_us r 5 0 h27)
    (cut4_6_5_us r 4 h10)
    (cut4_8_5_6s r h6)
    (cut6_1_z_8s r 4 h11)
    (cut6_0_z_us r 4 1 h34)
    (cut6_5_z_us r 4 0 h26)
    (cut6_4_z_us r 4 5 h30)
    (cut6_8_z_us r 4 6 h21)
    (cut8_1_z_us r 6 8 h32)
    (cut8_0_z_us r 6 1 h33)
    (cut8_5_z_us r 6 0 h25)
    (cut8_4_z_us r 6 5 h29)
    (cut8_6_z_us r 6 4 h22)

theorem seed29779 (r : Model) : Yes (asgn r) (seeds 29779) :=
  moveClause r 29779 (sparseMask 0x5f01ab01c002c0051b05db05ec087d08c508f60913096e09810a4f0b710c4d30ab30b130c330c531f531f73223322732df381f38213881) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq7484 r) rfl
  let h8 := neg h (eq7483 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6529 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq353 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 8 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h16)
    (cut1_8_10_us r 0 h11)
    (cut1_4_10_8s r h8)
    (cut1_9_10_us r 4 h10)
    (cut1_10_z_9s r 10 h12)
    (cut0_1_z_10s r 1 h17)
    (cut0_8_z_us r 1 0 h20)
    (cut0_4_z_8s r 1 h15)
    (cut0_9_z_us r 1 4 h18)
    (cut0_10_z_9s r 1 h13)
    (cut8_1_z_10p r 0 h24)
    (cut8_0_z_us r 0 1 h22)
    (cut8_4_z_us r 0 8 h21)
    (cut8_9_z_up r 0 4 h27)
    (cut8_10_z_9p r 0)
    (cut4_1_8_10s r h7)
    (cut4_0_8_us r 1 h14)
    (cut4_8_z_us r 8 0 h19)
    (cut4_9_8_us r 4 h9)
    (cut4_10_8_9s r h6)
    (cut9_1_z_10p r 4)
    (cut9_0_z_up r 4 1 h23)
    (cut9_8_z_up r 4 0 h26)
    (cut9_4_z_up r 4 8 h25)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_0_z_up r 9 1)
    (cut10_8_z_up r 9 0)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed29780 (r : Model) : Yes (asgn r) (seeds 29780) :=
  moveClause r 29780 (sparseMask 0x5f018f01c0052105ec07cb08560913094b0969097909cd0a4f0b630c8d30ab30b130c730c931873189321b321f322732eb32ed37d938a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7552 r) rfl
  let h7 := neg h (eq7551 r) rfl
  let h8 := neg h (eq7448 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6544 r) rfl
  let h17 := neg h (eq6543 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq999 r) rfl
  let h25 := neg h (eq201 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 1 0 9 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h18)
    (cut1_9_10_us r 0 h11)
    (cut1_4_10_9s r h7)
    (cut1_7_10_us r 4 h13)
    (cut1_10_z_7s r 10 h14)
    (cut0_1_z_10s r 1 h19)
    (cut0_9_z_us r 1 0 h23)
    (cut0_4_z_9s r 1 h17)
    (cut0_7_z_us r 1 4 h24)
    (cut0_10_z_7s r 1 h15)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h26)
    (cut9_4_z_up r 0 9 h27)
    (cut9_7_z_up r 0 4 h28)
    (cut9_10_z_up r 0 7)
    (cut4_1_9_10s r h6)
    (cut4_0_9_us r 1 h16)
    (cut4_9_z_us r 9 0 h22)
    (cut4_7_9_us r 4 h10)
    (cut4_10_9_7s r h8)
    (cut7_1_z_10s r 4 h12)
    (cut7_0_z_us r 4 1 h25)
    (cut7_9_z_us r 4 0 h21)
    (cut7_4_z_9s r 4 h9)
    (cut7_10_z_us r 4 7 h20)
    (cut10_1_z_up r 7 10)
    (cut10_0_z_up r 7 1)
    (cut10_9_z_up r 7 0)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed29781 (r : Model) : Yes (asgn r) (seeds 29781) :=
  moveClause r 29781 (sparseMask 0x5f01ab01c002c0052105da05ec087d08f60913094b096e097d09d00a4f0b6b0c8d30ab30b130c730c931c131c33223322732ef388138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7552 r) rfl
  let h7 := neg h (eq7551 r) rfl
  let h8 := neg h (eq7532 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6544 r) rfl
  let h15 := neg h (eq6543 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6529 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq1163 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 1 0 9 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h16)
    (cut1_9_10_us r 0 h10)
    (cut1_4_10_9s r h7)
    (cut1_8_10_us r 4 h11)
    (cut1_10_z_8s r 10 h12)
    (cut0_1_z_10s r 1 h17)
    (cut0_9_z_us r 1 0 h19)
    (cut0_4_z_9s r 1 h15)
    (cut0_8_z_us r 1 4 h20)
    (cut0_10_z_8s r 1 h13)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h22)
    (cut9_4_z_up r 0 9 h25)
    (cut9_8_z_up r 0 4 h26)
    (cut9_10_z_up r 0 8)
    (cut4_1_9_10s r h6)
    (cut4_0_9_us r 1 h14)
    (cut4_9_z_us r 9 0 h18)
    (cut4_8_9_us r 4 h9)
    (cut4_10_9_8s r h8)
    (cut8_1_z_10p r 4 h23)
    (cut8_0_z_us r 4 1 h21)
    (cut8_9_z_up r 4 0 h27)
    (cut8_4_z_9p r 4 h24)
    (cut8_10_z_up r 4 8 h28)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_9_z_up r 8 0)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed29782 (r : Model) : Yes (asgn r) (seeds 29782) :=
  moveClause r 29782 (sparseMask 0x5f00a3016d031503a70609069b0703072f076f097109c709d109e30bc730ab30b130df30e73109310b310d312331273213321732973299334d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7247 r) rfl
  let h7 := neg h (eq7246 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6776 r) rfl
  let h10 := neg h (eq6775 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6576 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6532 r) rfl
  let h21 := neg h (eq6529 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq921 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 1 2 0 6 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_10_us r 1 h10)
    (cut1_0_10_us r 2 h20)
    (cut1_6_10_us r 0 h12)
    (cut1_5_10_6s r h7)
    (cut1_10_z_5s r 10 h16)
    (cut2_1_z_10s r 1 h9)
    (cut2_0_z_us r 1 2 h30)
    (cut2_6_z_us r 1 0 h24)
    (cut2_5_z_6s r 1 h14)
    (cut2_10_z_5s r 1 h15)
    (cut0_1_z_10s r 2 h21)
    (cut0_2_z_us r 2 1 h28)
    (cut0_6_z_us r 2 0 h25)
    (cut0_5_z_6s r 2 h19)
    (cut0_10_z_5s r 2 h17)
    (cut6_1_z_10s r 0 h11)
    (cut6_2_z_us r 0 1 h27)
    (cut6_0_z_us r 0 2 h29)
    (cut6_5_z_us r 0 6 h26)
    (cut6_10_z_us r 0 5 h22)
    (cut5_1_6_10s r h6)
    (cut5_2_6_us r 1 h13)
    (cut5_0_6_us r 2 h18)
    (cut5_6_z_us r 6 0 h23)
    (cut5_10_6_us r 5 h8)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_0_z_up r 5 2)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)

theorem seed29783 (r : Model) : Yes (asgn r) (seeds 29783) :=
  moveClause r 29783 (sparseMask 0x4100a3018f01ab02af02c3031503bd03d106f3079107b5084b087d08a108e308ef09d109e30c4d3087308d312b312d312f3133313b317531a931ad3251325333eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6601 r) rfl
  let h16 := neg h (eq6597 r) rfl
  let h17 := neg h (eq6595 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1106 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq396 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 1 2 0 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_7_us r 1 h11)
    (cut1_0_7_us r 2 h20)
    (cut1_8_7_us r 0 h14)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h18)
    (cut2_1_z_7s r 1 h10)
    (cut2_0_z_us r 1 2 h35)
    (cut2_8_z_us r 1 0 h24)
    (cut2_6_z_8s r 1 h13)
    (cut2_7_z_6s r 1 h17)
    (cut0_1_z_7s r 2 h21)
    (cut0_2_z_us r 2 1 h30)
    (cut0_8_z_us r 2 0 h25)
    (cut0_6_z_8s r 2 h16)
    (cut0_7_z_6s r 2 h19)
    (cut8_1_z_us r 0 7 h31)
    (cut8_2_z_us r 0 1 h28)
    (cut8_0_z_us r 0 2 h33)
    (cut8_6_z_us r 0 8 h27)
    (cut8_7_z_us r 0 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_2_8_us r 1 h12)
    (cut6_0_8_us r 2 h15)
    (cut6_8_z_us r 8 0 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h32)
    (cut7_2_z_us r 6 1 h29)
    (cut7_0_z_us r 6 2 h34)
    (cut7_8_z_us r 6 0 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29784 (r : Model) : Yes (asgn r) (seeds 29784) :=
  moveClause r 29784 (sparseMask 0x5500a301ab01c002ae02c202d4031503d103e207bb084b0856087d08a108ef08f609050968096e09d109e30c4d309f30a531713179317d317f318131b131b531ef327f32813813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq6634 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6628 r) rfl
  let h17 := neg h (eq6526 r) rfl
  let h18 := neg h (eq6523 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq1063 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq396 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq83 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 0 8 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h8)
    (cut1_0_9_us r 2 h17)
    (cut1_8_9_us r 0 h9)
    (cut1_7_9_8s r h6)
    (cut1_9_z_7s r 9 h13)
    (cut2_1_z_9s r 1 h7)
    (cut2_0_z_us r 1 2 h26)
    (cut2_8_z_us r 1 0 h20)
    (cut2_7_z_8s r 1 h11)
    (cut2_9_z_7s r 1 h12)
    (cut0_1_z_9s r 2 h18)
    (cut0_2_z_us r 2 1 h24)
    (cut0_8_z_us r 2 0 h21)
    (cut0_7_z_8s r 2 h16)
    (cut0_9_z_7s r 2 h14)
    (cut8_1_z_9p r 0 h29)
    (cut8_2_z_us r 0 1 h23)
    (cut8_0_z_us r 0 2 h25)
    (cut8_7_z_us r 0 8 h22)
    (cut8_9_z_up r 0 7 h35)
    (cut7_1_8_9p r h28)
    (cut7_2_8_us r 1 h10)
    (cut7_0_8_us r 2 h15)
    (cut7_8_z_us r 8 0 h19)
    (cut7_9_8_up r 7 h34)
    (cut9_1_z_up r 7 9 h30)
    (cut9_2_z_up r 7 1 h31)
    (cut9_0_z_up r 7 2 h27)
    (cut9_8_z_up r 7 0 h33)
    (cut9_7_z_up r 7 8 h32)

theorem seed29785 (r : Model) : Yes (asgn r) (seeds 29785) :=
  moveClause r 29785 (sparseMask 0x4b00a301ab01c002c302d4031503d103e2061b06c006d0086508f60913092f0957096e09d109e30c8d3093309930f530f730f930fd310531bb31d931dd326732693383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6574 r) rfl
  let h15 := neg h (eq6570 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq6567 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq396 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq83 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 0 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_8_us r 1 h10)
    (cut1_0_8_us r 2 h19)
    (cut1_9_8_us r 0 h13)
    (cut1_5_8_9s r h7)
    (cut1_8_z_5s r 8 h17)
    (cut2_1_z_8s r 1 h9)
    (cut2_0_z_us r 1 2 h28)
    (cut2_9_z_us r 1 0 h22)
    (cut2_5_z_9s r 1 h12)
    (cut2_8_z_5s r 1 h16)
    (cut0_1_z_8s r 2 h20)
    (cut0_2_z_us r 2 1 h25)
    (cut0_9_z_us r 2 0 h23)
    (cut0_5_z_9s r 2 h15)
    (cut0_8_z_5s r 2 h18)
    (cut9_1_z_up r 0 8 h30)
    (cut9_2_z_up r 0 1 h31)
    (cut9_0_z_up r 0 2 h29)
    (cut9_5_z_up r 0 9 h33)
    (cut9_8_z_up r 0 5 h34)
    (cut5_1_9_8s r h6)
    (cut5_2_9_us r 1 h11)
    (cut5_0_9_us r 2 h14)
    (cut5_9_z_us r 9 0 h21)
    (cut5_8_9_us r 5 h8)
    (cut8_1_z_us r 5 8 h26)
    (cut8_2_z_us r 5 1 h24)
    (cut8_0_z_us r 5 2 h27)
    (cut8_9_z_up r 5 0 h35)
    (cut8_5_z_9p r 5 h32)

theorem seed29786 (r : Model) : Yes (asgn r) (seeds 29786) :=
  moveClause r 29786 (sparseMask 0x4b00a301ab01c002c302d4031503d103e206f90790079e086908f60913092f0961096e09d109e30c8d30933099313531373139313d314531bb31e131e53267326933ff380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7476 r) rfl
  let h7 := neg h (eq7475 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6602 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6599 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq396 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq83 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 0 9 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_8_us r 1 h10)
    (cut1_0_8_us r 2 h19)
    (cut1_9_8_us r 0 h13)
    (cut1_6_8_9s r h7)
    (cut1_8_z_6s r 8 h17)
    (cut2_1_z_8s r 1 h9)
    (cut2_0_z_us r 1 2 h28)
    (cut2_9_z_us r 1 0 h22)
    (cut2_6_z_9s r 1 h12)
    (cut2_8_z_6s r 1 h16)
    (cut0_1_z_8s r 2 h20)
    (cut0_2_z_us r 2 1 h25)
    (cut0_9_z_us r 2 0 h23)
    (cut0_6_z_9s r 2 h15)
    (cut0_8_z_6s r 2 h18)
    (cut9_1_z_up r 0 8 h30)
    (cut9_2_z_up r 0 1 h31)
    (cut9_0_z_up r 0 2 h29)
    (cut9_6_z_up r 0 9 h33)
    (cut9_8_z_up r 0 6 h34)
    (cut6_1_9_8s r h6)
    (cut6_2_9_us r 1 h11)
    (cut6_0_9_us r 2 h14)
    (cut6_9_z_us r 9 0 h21)
    (cut6_8_9_us r 6 h8)
    (cut8_1_z_us r 6 8 h26)
    (cut8_2_z_us r 6 1 h24)
    (cut8_0_z_us r 6 2 h27)
    (cut8_9_z_up r 6 0 h35)
    (cut8_6_z_9p r 6 h32)

theorem seed29787 (r : Model) : Yes (asgn r) (seeds 29787) :=
  moveClause r 29787 (sparseMask 0x5f00a301c0031503e206f9079e0913092f0961097509d109e30c8d30ab30b1313d31453149314b314d31e131e5322732973299340338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7556 r) rfl
  let h7 := neg h (eq7555 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6776 r) rfl
  let h10 := neg h (eq6775 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6606 r) rfl
  let h18 := neg h (eq6602 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq396 r) rfl
  let h25 := neg h (eq83 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 1 2 0 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_10_us r 1 h10)
    (cut1_0_10_us r 2 h19)
    (cut1_9_10_us r 0 h11)
    (cut1_6_10_9s r h7)
    (cut1_10_z_6s r 10 h15)
    (cut2_1_z_10s r 1 h9)
    (cut2_0_z_us r 1 2 h25)
    (cut2_9_z_us r 1 0 h22)
    (cut2_6_z_9s r 1 h13)
    (cut2_10_z_6s r 1 h14)
    (cut0_1_z_10s r 2 h20)
    (cut0_2_z_us r 2 1 h24)
    (cut0_9_z_us r 2 0 h23)
    (cut0_6_z_9s r 2 h18)
    (cut0_10_z_6s r 2 h16)
    (cut9_1_z_10p r 0)
    (cut9_2_z_up r 0 1 h27)
    (cut9_0_z_up r 0 2 h26)
    (cut9_6_z_up r 0 9 h28)
    (cut9_10_z_up r 0 6)
    (cut6_1_9_10s r h6)
    (cut6_2_9_us r 1 h12)
    (cut6_0_9_us r 2 h17)
    (cut6_9_z_us r 9 0 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut10_0_z_up r 6 2)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)

theorem seed29788 (r : Model) : Yes (asgn r) (seeds 29788) :=
  moveClause r 29788 (sparseMask 0x4b00a301ab02c3031503d1062106be08650985099d09bf09d009d109e30ccb3093309930f530f730f93107310f31c3320d321132673269339738233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6579 r) rfl
  let h15 := neg h (eq6575 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq6567 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq396 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq83 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 0 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_8_us r 1 h10)
    (cut1_0_8_us r 2 h19)
    (cut1_10_8_us r 0 h13)
    (cut1_5_8_10s r h7)
    (cut1_8_z_5s r 8 h17)
    (cut2_1_z_8s r 1 h9)
    (cut2_0_z_us r 1 2 h28)
    (cut2_10_z_us r 1 0 h22)
    (cut2_5_z_10s r 1 h12)
    (cut2_8_z_5s r 1 h16)
    (cut0_1_z_8s r 2 h20)
    (cut0_2_z_us r 2 1 h25)
    (cut0_10_z_us r 2 0 h23)
    (cut0_5_z_10s r 2 h15)
    (cut0_8_z_5s r 2 h18)
    (cut10_1_z_up r 0 8)
    (cut10_2_z_up r 0 1)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_8_z_up r 0 5)
    (cut5_1_10_8s r h6)
    (cut5_2_10_us r 1 h11)
    (cut5_0_10_us r 2 h14)
    (cut5_10_z_us r 10 0 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_1_z_us r 5 8 h26)
    (cut8_2_z_us r 5 1 h24)
    (cut8_0_z_us r 5 2 h27)
    (cut8_10_z_up r 5 0 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29789 (r : Model) : Yes (asgn r) (seeds 29789) :=
  moveClause r 29789 (sparseMask 0x5500a301c002d4031503e2062108fd0985099d09bf09d109e30ccb309f30a530ff310131033107310f31f7320d3211327f3281339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7554 r) rfl
  let h7 := neg h (eq7553 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6579 r) rfl
  let h15 := neg h (eq6575 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq6572 r) rfl
  let h18 := neg h (eq6571 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq396 r) rfl
  let h25 := neg h (eq83 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq498 r) rfl
  sixTest r.q 1 2 0 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_0_9_us r 2 h19)
    (cut1_10_9_us r 0 h13)
    (cut1_5_9_10s r h7)
    (cut1_9_z_5s r 9 h17)
    (cut2_1_z_9s r 1 h9)
    (cut2_0_z_us r 1 2 h25)
    (cut2_10_z_us r 1 0 h22)
    (cut2_5_z_10s r 1 h12)
    (cut2_9_z_5s r 1 h16)
    (cut0_1_z_9s r 2 h20)
    (cut0_2_z_us r 2 1 h24)
    (cut0_10_z_us r 2 0 h23)
    (cut0_5_z_10s r 2 h15)
    (cut0_9_z_5s r 2 h18)
    (cut10_1_z_up r 0 9)
    (cut10_2_z_up r 0 1)
    (cut10_0_z_up r 0 2)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut5_1_10_9s r h6)
    (cut5_2_10_us r 1 h11)
    (cut5_0_10_us r 2 h14)
    (cut5_10_z_us r 10 0 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_1_z_up r 5 9 h27)
    (cut9_2_z_up r 5 1 h28)
    (cut9_0_z_up r 5 2 h26)
    (cut9_10_z_up r 5 0)
    (cut9_5_z_10p r 5)

theorem seed29790 (r : Model) : Yes (asgn r) (seeds 29790) :=
  moveClause r 29790 (sparseMask 0x5500a301c002d4031503e206ff09010985099d09c709d109e30ccb309f30a5313f314131433147314f31f732153219327f3281341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7556 r) rfl
  let h7 := neg h (eq7555 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6611 r) rfl
  let h15 := neg h (eq6607 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq6604 r) rfl
  let h18 := neg h (eq6603 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq396 r) rfl
  let h25 := neg h (eq83 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq498 r) rfl
  sixTest r.q 1 2 0 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_0_9_us r 2 h19)
    (cut1_10_9_us r 0 h13)
    (cut1_6_9_10s r h7)
    (cut1_9_z_6s r 9 h17)
    (cut2_1_z_9s r 1 h9)
    (cut2_0_z_us r 1 2 h25)
    (cut2_10_z_us r 1 0 h22)
    (cut2_6_z_10s r 1 h12)
    (cut2_9_z_6s r 1 h16)
    (cut0_1_z_9s r 2 h20)
    (cut0_2_z_us r 2 1 h24)
    (cut0_10_z_us r 2 0 h23)
    (cut0_6_z_10s r 2 h15)
    (cut0_9_z_6s r 2 h18)
    (cut10_1_z_up r 0 9)
    (cut10_2_z_up r 0 1)
    (cut10_0_z_up r 0 2)
    (cut10_6_z_up r 0 10)
    (cut10_9_z_up r 0 6)
    (cut6_1_10_9s r h6)
    (cut6_2_10_us r 1 h11)
    (cut6_0_10_us r 2 h14)
    (cut6_10_z_us r 10 0 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_1_z_up r 6 9 h27)
    (cut9_2_z_up r 6 1 h28)
    (cut9_0_z_up r 6 2 h26)
    (cut9_10_z_up r 6 0)
    (cut9_6_z_10p r 6)

theorem seed29791 (r : Model) : Yes (asgn r) (seeds 29791) :=
  moveClause r 29791 (sparseMask 0x5502c202d4035303d103e2045b04d904ea061506c106d008a108b308d508f608fd096e09e30a6d0b0b3101310331a131a531c731cb31ef3239326f3271327f3281336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6673 r) rfl
  let h16 := neg h (eq6671 r) rfl
  let h17 := neg h (eq6654 r) rfl
  let h18 := neg h (eq6652 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6572 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq559 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq427 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 3 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_3_9_us r 2 h16)
    (cut1_8_9_us r 3 h14)
    (cut1_5_9_8s r h7)
    (cut1_9_z_5s r 9 h20)
    (cut2_1_z_9s r 1 h9)
    (cut2_3_z_us r 1 2 h26)
    (cut2_8_z_us r 1 3 h23)
    (cut2_5_z_8s r 1 h18)
    (cut2_9_z_5s r 1 h19)
    (cut3_1_z_9s r 2 h15)
    (cut3_2_z_us r 2 1 h28)
    (cut3_8_z_us r 2 3 h22)
    (cut3_5_z_8s r 2 h12)
    (cut3_9_z_5s r 2 h13)
    (cut8_1_z_9p r 3 h29)
    (cut8_2_z_us r 3 1 h27)
    (cut8_3_z_us r 3 2 h25)
    (cut8_5_z_us r 3 8 h24)
    (cut8_9_z_up r 3 5 h35)
    (cut5_1_8_9s r h6)
    (cut5_2_8_us r 1 h17)
    (cut5_3_8_us r 2 h11)
    (cut5_8_z_us r 8 3 h21)
    (cut5_9_8_us r 5 h8)
    (cut9_1_z_up r 5 9 h30)
    (cut9_2_z_up r 5 1 h31)
    (cut9_3_z_up r 5 2 h32)
    (cut9_8_z_up r 5 3 h34)
    (cut9_5_z_up r 5 8 h33)

theorem seed29792 (r : Model) : Yes (asgn r) (seeds 29792) :=
  moveClause r 29792 (sparseMask 0x4102af02c3035303bd03d1045b04c504d906f3079107b5084b08a108b308e308ef09e30a6d0b0b312d312f31513155317531a931ad3249325132533273327533eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6658 r) rfl
  let h16 := neg h (eq6656 r) rfl
  let h17 := neg h (eq6630 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6594 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq559 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq427 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq345 r) rfl
  sixTest r.q 1 2 3 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_7_us r 1 h13)
    (cut1_3_7_us r 2 h19)
    (cut1_8_7_us r 3 h17)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h21)
    (cut2_1_z_7s r 1 h12)
    (cut2_3_z_us r 1 2 h30)
    (cut2_8_z_us r 1 3 h25)
    (cut2_6_z_8s r 1 h16)
    (cut2_7_z_6s r 1 h20)
    (cut3_1_z_7s r 2 h18)
    (cut3_2_z_us r 2 1 h33)
    (cut3_8_z_us r 2 3 h24)
    (cut3_6_z_8s r 2 h11)
    (cut3_7_z_6s r 2 h14)
    (cut8_1_z_us r 3 7 h34)
    (cut8_2_z_us r 3 1 h31)
    (cut8_3_z_us r 3 2 h28)
    (cut8_6_z_us r 3 8 h27)
    (cut8_7_z_us r 3 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_2_8_us r 1 h15)
    (cut6_3_8_us r 2 h10)
    (cut6_8_z_us r 8 3 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h35)
    (cut7_2_z_us r 6 1 h32)
    (cut7_3_z_us r 6 2 h29)
    (cut7_8_z_us r 6 3 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29793 (r : Model) : Yes (asgn r) (seeds 29793) :=
  moveClause r 29793 (sparseMask 0x5502c2035303d1045b04d908a108b3090f097d09d009e30a6d0b0b31c531c731cb31ef32273229327d327f328132ad3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6691 r) rfl
  let h14 := neg h (eq6673 r) rfl
  let h15 := neg h (eq6671 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq427 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 3 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_9_us r 1 h9)
    (cut1_3_9_us r 2 h15)
    (cut1_8_9_us r 3 h13)
    (cut1_10_9_8s r h6)
    (cut1_9_z_10s r 9 h12)
    (cut2_1_z_9s r 1 h8)
    (cut2_3_z_us r 1 2 h20)
    (cut2_8_z_us r 1 3 h18)
    (cut2_10_z_8s r 1 h16)
    (cut2_9_z_10s r 1 h11)
    (cut3_1_z_9s r 2 h14)
    (cut3_2_z_us r 2 1 h22)
    (cut3_8_z_us r 2 3 h17)
    (cut3_10_z_8s r 2 h10)
    (cut3_9_z_10s r 2 h7)
    (cut8_1_z_9p r 3 h23)
    (cut8_2_z_us r 3 1 h21)
    (cut8_3_z_us r 3 2 h19)
    (cut8_10_z_up r 3 8 h24)
    (cut8_9_z_10p r 3)
    (cut10_1_z_up r 8 9)
    (cut10_2_z_up r 8 1)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_3_10_up r 2)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed29794 (r : Model) : Yes (asgn r) (seeds 29794) :=
  moveClause r 29794 (sparseMask 0x4b02c302d4035303d103e2045b04d904ea061b06c006d0086508f6092f093d0957096e09e30a6d0b1130f730f9318f319331bb31d931dd323732673269328732893383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6752 r) rfl
  let h12 := neg h (eq6751 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6682 r) rfl
  let h15 := neg h (eq6680 r) rfl
  let h16 := neg h (eq6665 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6567 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq559 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq427 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 3 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_8_us r 1 h12)
    (cut1_3_8_us r 2 h18)
    (cut1_9_8_us r 3 h16)
    (cut1_5_8_9s r h7)
    (cut1_8_z_5s r 8 h20)
    (cut2_1_z_8s r 1 h11)
    (cut2_3_z_us r 1 2 h25)
    (cut2_9_z_us r 1 3 h23)
    (cut2_5_z_9s r 1 h15)
    (cut2_8_z_5s r 1 h19)
    (cut3_1_z_8s r 2 h17)
    (cut3_2_z_us r 2 1 h27)
    (cut3_9_z_us r 2 3 h22)
    (cut3_5_z_9s r 2 h10)
    (cut3_8_z_5s r 2 h13)
    (cut9_1_z_up r 3 8 h29)
    (cut9_2_z_up r 3 1 h30)
    (cut9_3_z_up r 3 2 h31)
    (cut9_5_z_up r 3 9 h33)
    (cut9_8_z_up r 3 5 h34)
    (cut5_1_9_8s r h6)
    (cut5_2_9_us r 1 h14)
    (cut5_3_9_us r 2 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_8_9_us r 5 h8)
    (cut8_1_z_us r 5 8 h28)
    (cut8_2_z_us r 5 1 h26)
    (cut8_3_z_us r 5 2 h24)
    (cut8_9_z_up r 5 3 h35)
    (cut8_5_z_9p r 5 h32)

theorem seed29795 (r : Model) : Yes (asgn r) (seeds 29795) :=
  moveClause r 29795 (sparseMask 0x4b02c002d4035303ce03e2045b04d604ea0879092f093d098109e30a6d0b11318f319331bb31f93223322532673269329532ab3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq630 r) rfl
  sixTest r.q 1 2 3 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_8_us r 1 h10)
    (cut1_3_8_us r 2 h16)
    (cut1_9_8_us r 3 h14)
    (cut1_10_8_9s r h6)
    (cut1_8_z_10s r 8 h12)
    (cut2_1_z_8s r 1 h9)
    (cut2_3_z_us r 1 2 h19)
    (cut2_9_z_us r 1 3 h18)
    (cut2_10_z_9s r 1 h13)
    (cut2_8_z_10s r 1 h11)
    (cut3_1_z_8s r 2 h15)
    (cut3_2_z_us r 2 1 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_10_z_9s r 2 h8)
    (cut3_8_z_10s r 2 h7)
    (cut9_1_z_up r 3 8 h22)
    (cut9_2_z_up r 3 1 h24)
    (cut9_3_z_up r 3 2 h26)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_1_z_up r 9 8)
    (cut10_2_z_up r 9 1)
    (cut10_3_z_up r 9 2)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h21)
    (cut8_2_10_up r 1 h23)
    (cut8_3_10_up r 2 h25)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed29796 (r : Model) : Yes (asgn r) (seeds 29796) :=
  moveClause r 29796 (sparseMask 0x5502d4035303e2045b04ea06ff0901099d09a909c709e30a6d0b153141314331c731cb31f732153219324d327f328132a332a5341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7556 r) rfl
  let h7 := neg h (eq7555 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6764 r) rfl
  let h12 := neg h (eq6763 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6712 r) rfl
  let h15 := neg h (eq6710 r) rfl
  let h16 := neg h (eq6695 r) rfl
  let h17 := neg h (eq6673 r) rfl
  let h18 := neg h (eq6671 r) rfl
  let h19 := neg h (eq6605 r) rfl
  let h20 := neg h (eq6604 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 1 2 3 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h12)
    (cut1_3_9_us r 2 h18)
    (cut1_10_9_us r 3 h16)
    (cut1_6_9_10s r h7)
    (cut1_9_z_6s r 9 h20)
    (cut2_1_z_9s r 1 h11)
    (cut2_3_z_us r 1 2 h24)
    (cut2_10_z_us r 1 3 h23)
    (cut2_6_z_10s r 1 h15)
    (cut2_9_z_6s r 1 h19)
    (cut3_1_z_9s r 2 h17)
    (cut3_2_z_us r 2 1 h25)
    (cut3_10_z_us r 2 3 h22)
    (cut3_6_z_10s r 2 h10)
    (cut3_9_z_6s r 2 h13)
    (cut10_1_z_up r 3 9)
    (cut10_2_z_up r 3 1)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_1_10_9s r h6)
    (cut6_2_10_us r 1 h14)
    (cut6_3_10_us r 2 h9)
    (cut6_10_z_us r 10 3 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_1_z_up r 6 9 h26)
    (cut9_2_z_up r 6 1 h27)
    (cut9_3_z_up r 6 2 h28)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed29797 (r : Model) : Yes (asgn r) (seeds 29797) :=
  moveClause r 29797 (sparseMask 0x550375038f0563059906550685090f097109bf09e30a7d0b4d310d31cf31d331d731db32273229327f328132b73301339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7106 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq6719 r) rfl
  let h14 := neg h (eq6681 r) rfl
  let h15 := neg h (eq6679 r) rfl
  let h16 := neg h (eq6677 r) rfl
  let h17 := neg h (eq6675 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq1249 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq691 r) rfl
  let h24 := neg h (eq457 r) rfl
  let h25 := neg h (eq444 r) rfl
  sixTest r.q 1 2 4 5 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_9_us r 1 h11)
    (cut1_4_9_us r 2 h17)
    (cut1_5_9_us r 4 h15)
    (cut1_10_9_5s r h6)
    (cut1_9_z_10s r 9 h13)
    (cut2_1_z_9s r 1 h10)
    (cut2_4_z_us r 1 2 h23)
    (cut2_5_z_us r 1 4 h21)
    (cut2_10_z_5s r 1 h18)
    (cut2_9_z_10s r 1 h12)
    (cut4_1_z_9s r 2 h16)
    (cut4_2_z_us r 2 1 h25)
    (cut4_5_z_us r 2 4 h20)
    (cut4_10_z_5s r 2 h9)
    (cut4_9_z_10s r 2 h8)
    (cut5_1_z_9s r 4 h14)
    (cut5_2_z_us r 4 1 h24)
    (cut5_4_z_us r 4 2 h22)
    (cut5_10_z_us r 4 5 h19)
    (cut5_9_z_10s r 4 h7)
    (cut10_1_z_up r 5 9)
    (cut10_2_z_up r 5 1)
    (cut10_4_z_up r 5 2)
    (cut10_5_z_up r 5 4)
    (cut10_9_z_up r 5 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_4_10_up r 2)
    (cut9_5_10_up r 4)
    (cut9_10_z_up r 10 5)

theorem seed29798 (r : Model) : Yes (asgn r) (seeds 29798) :=
  moveClause r 29798 (sparseMask 0x4b02c0037503bd03ce056305c705d807f3081b0848087908ec097909cd09d009e30a7d0b63318b3197319b31af31b3322332253267326932d132ff3725) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7358 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6649 r) rfl
  let h16 := neg h (eq6647 r) rfl
  let h17 := neg h (eq6641 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq444 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 4 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_8_us r 1 h10)
    (cut1_4_8_us r 2 h16)
    (cut1_7_8_us r 4 h14)
    (cut1_10_8_7s r h6)
    (cut1_8_z_10s r 8 h12)
    (cut2_1_z_8s r 1 h9)
    (cut2_4_z_us r 1 2 h22)
    (cut2_7_z_us r 1 4 h20)
    (cut2_10_z_7s r 1 h17)
    (cut2_8_z_10s r 1 h11)
    (cut4_1_z_8s r 2 h15)
    (cut4_2_z_us r 2 1 h24)
    (cut4_7_z_us r 2 4 h19)
    (cut4_10_z_7s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut7_1_z_8s r 4 h13)
    (cut7_2_z_us r 4 1 h23)
    (cut7_4_z_us r 4 2 h21)
    (cut7_10_z_us r 4 7 h18)
    (cut7_8_z_10p r 4 h29)
    (cut10_1_z_up r 7 8)
    (cut10_2_z_up r 7 1)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h25)
    (cut8_2_10_up r 1 h26)
    (cut8_4_10_up r 2 h27)
    (cut8_7_10_up r 4 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed29799 (r : Model) : Yes (asgn r) (seeds 29799) :=
  moveClause r 29799 (sparseMask 0x55037503bd056305c707f3081b090f0966097909cd09e30a7d0b63318b31cf31d331e731eb32273229327f328132d13301373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6689 r) rfl
  let h14 := neg h (eq6687 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6641 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq444 r) rfl
  let h25 := pos h (eq1204 r) rfl
  sixTest r.q 1 2 4 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_4_9_us r 2 h16)
    (cut1_7_9_us r 4 h14)
    (cut1_10_9_7s r h6)
    (cut1_9_z_10s r 9 h12)
    (cut2_1_z_9s r 1 h9)
    (cut2_4_z_us r 1 2 h22)
    (cut2_7_z_us r 1 4 h20)
    (cut2_10_z_7s r 1 h17)
    (cut2_9_z_10s r 1 h11)
    (cut4_1_z_9s r 2 h15)
    (cut4_2_z_us r 2 1 h24)
    (cut4_7_z_us r 2 4 h19)
    (cut4_10_z_7s r 2 h8)
    (cut4_9_z_10s r 2 h7)
    (cut7_1_z_9s r 4 h13)
    (cut7_2_z_us r 4 1 h23)
    (cut7_4_z_us r 4 2 h21)
    (cut7_10_z_us r 4 7 h18)
    (cut7_9_z_10p r 4 h25)
    (cut10_1_z_up r 7 9)
    (cut10_2_z_up r 7 1)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_4_10_up r 2)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed29800 (r : Model) : Yes (asgn r) (seeds 29800) :=
  moveClause r 29800 (sparseMask 0x5502c2037503d1056305db08a108c5090f097d09d009e30a7d0b6b31c531cf31d331ef32273229327f328132e133013815) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6691 r) rfl
  let h14 := neg h (eq6677 r) rfl
  let h15 := neg h (eq6675 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq751 r) rfl
  let h20 := neg h (eq691 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 4 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_4_9_us r 2 h15)
    (cut1_8_9_us r 4 h13)
    (cut1_10_9_8s r h6)
    (cut1_9_z_10s r 9 h12)
    (cut2_1_z_9s r 1 h9)
    (cut2_4_z_us r 1 2 h20)
    (cut2_8_z_us r 1 4 h18)
    (cut2_10_z_8s r 1 h16)
    (cut2_9_z_10s r 1 h11)
    (cut4_1_z_9s r 2 h14)
    (cut4_2_z_us r 2 1 h22)
    (cut4_8_z_us r 2 4 h17)
    (cut4_10_z_8s r 2 h8)
    (cut4_9_z_10s r 2 h7)
    (cut8_1_z_9p r 4 h23)
    (cut8_2_z_us r 4 1 h21)
    (cut8_4_z_us r 4 2 h19)
    (cut8_10_z_up r 4 8 h24)
    (cut8_9_z_10p r 4)
    (cut10_1_z_up r 8 9)
    (cut10_2_z_up r 8 1)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_4_10_up r 2)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed29801 (r : Model) : Yes (asgn r) (seeds 29801) :=
  moveClause r 29801 (sparseMask 0x5f02aa037503e2056305ec07c10856092f094b0969097909ca09e30a7d0b713189318b31e931ed3203320732273297329932d132eb32ed38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6776 r) rfl
  let h11 := neg h (eq6775 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6690 r) rfl
  let h16 := neg h (eq6688 r) rfl
  let h17 := neg h (eq6641 r) rfl
  let h18 := neg h (eq6640 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 1 2 4 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_10_us r 1 h11)
    (cut1_4_10_us r 2 h14)
    (cut1_9_10_us r 4 h12)
    (cut1_7_10_9s r h6)
    (cut1_10_z_7s r 10 h18)
    (cut2_1_z_10s r 1 h10)
    (cut2_4_z_us r 1 2 h22)
    (cut2_9_z_us r 1 4 h21)
    (cut2_7_z_9s r 1 h16)
    (cut2_10_z_7s r 1 h17)
    (cut4_1_z_10s r 2 h13)
    (cut4_2_z_us r 2 1 h23)
    (cut4_9_z_us r 2 4 h20)
    (cut4_7_z_9s r 2 h8)
    (cut4_10_z_7s r 2 h9)
    (cut9_1_z_10p r 4)
    (cut9_2_z_up r 4 1 h25)
    (cut9_4_z_up r 4 2 h26)
    (cut9_7_z_up r 4 9 h27)
    (cut9_10_z_up r 4 7)
    (cut7_1_9_10p r h24)
    (cut7_2_9_us r 1 h15)
    (cut7_4_9_us r 2 h7)
    (cut7_9_z_us r 9 4 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_4_z_up r 7 2)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed29802 (r : Model) : Yes (asgn r) (seeds 29802) :=
  moveClause r 29802 (sparseMask 0x4102af037503bd056305c706ff07b5099d09b509c709cd09e30a7d0b75312d312f3159315d3189321532193251325332bd32f732f934073409374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7380 r) rfl
  let h7 := neg h (eq7379 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6741 r) rfl
  let h14 := neg h (eq6740 r) rfl
  let h15 := neg h (eq6712 r) rfl
  let h16 := neg h (eq6710 r) rfl
  let h17 := neg h (eq6640 r) rfl
  let h18 := neg h (eq6618 r) rfl
  let h19 := neg h (eq6616 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6594 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1232 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq691 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq444 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 1 2 4 10 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_7_us r 1 h14)
    (cut1_4_7_us r 2 h19)
    (cut1_10_7_us r 4 h17)
    (cut1_6_7_10s r h7)
    (cut1_7_z_6s r 7 h21)
    (cut2_1_z_7s r 1 h13)
    (cut2_4_z_us r 1 2 h27)
    (cut2_10_z_us r 1 4 h25)
    (cut2_6_z_10s r 1 h16)
    (cut2_7_z_6s r 1 h20)
    (cut4_1_z_7s r 2 h18)
    (cut4_2_z_us r 2 1 h29)
    (cut4_10_z_us r 2 4 h24)
    (cut4_6_z_10s r 2 h11)
    (cut4_7_z_6s r 2 h12)
    (cut10_1_z_up r 4 7)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut6_1_10_7s r h6)
    (cut6_2_10_us r 1 h15)
    (cut6_4_10_us r 2 h10)
    (cut6_10_z_us r 10 4 h23)
    (cut6_7_10_us r 6 h9)
    (cut7_1_z_us r 6 7 h30)
    (cut7_2_z_us r 6 1 h28)
    (cut7_4_z_us r 6 2 h26)
    (cut7_10_z_us r 6 4 h22)
    (cut7_6_z_10s r 6 h8)

theorem seed29803 (r : Model) : Yes (asgn r) (seeds 29803) :=
  moveClause r 29803 (sparseMask 0x5502aa02d4037503e2056305ec07c709050966099d09b509cd09e30a7d0b75317f318131cf31d331f7321d3221327f328132cf32fb32fd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6635 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 1 2 4 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h11)
    (cut1_4_9_us r 2 h16)
    (cut1_10_9_us r 4 h14)
    (cut1_7_9_10s r h6)
    (cut1_9_z_7s r 9 h18)
    (cut2_1_z_9s r 1 h10)
    (cut2_4_z_us r 1 2 h22)
    (cut2_10_z_us r 1 4 h21)
    (cut2_7_z_10s r 1 h13)
    (cut2_9_z_7s r 1 h17)
    (cut4_1_z_9s r 2 h15)
    (cut4_2_z_us r 2 1 h23)
    (cut4_10_z_us r 2 4 h20)
    (cut4_7_z_10s r 2 h8)
    (cut4_9_z_7s r 2 h9)
    (cut10_1_z_up r 4 9)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_1_10_9p r h24)
    (cut7_2_10_us r 1 h12)
    (cut7_4_10_us r 2 h7)
    (cut7_10_z_us r 10 4 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_1_z_up r 7 9 h25)
    (cut9_2_z_up r 7 1 h26)
    (cut9_4_z_up r 7 2 h27)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed29804 (r : Model) : Yes (asgn r) (seeds 29804) :=
  moveClause r 29804 (sparseMask 0x5502d4037503ce03e2056305d805ec08790909099d09b509d009e30a7d0b7531bb31bd31cf31d331f73225327f328132df32ff38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6677 r) rfl
  let h14 := neg h (eq6675 r) rfl
  let h15 := neg h (eq6666 r) rfl
  let h16 := neg h (eq6665 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 4 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h10)
    (cut1_4_9_us r 2 h14)
    (cut1_10_9_us r 4 h12)
    (cut1_8_9_10s r h6)
    (cut1_9_z_8s r 9 h16)
    (cut2_1_z_9s r 1 h9)
    (cut2_4_z_us r 1 2 h19)
    (cut2_10_z_us r 1 4 h18)
    (cut2_8_z_10s r 1 h11)
    (cut2_9_z_8s r 1 h15)
    (cut4_1_z_9s r 2 h13)
    (cut4_2_z_us r 2 1 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_8_z_10s r 2 h7)
    (cut4_9_z_8s r 2 h8)
    (cut10_1_z_up r 4 9)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_1_10_9p r )
    (cut8_2_10_up r 1 h22)
    (cut8_4_10_up r 2 h24)
    (cut8_10_z_up r 10 4 h26)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h21)
    (cut9_2_z_up r 8 1 h23)
    (cut9_4_z_up r 8 2 h25)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed29805 (r : Model) : Yes (asgn r) (seeds 29805) :=
  moveClause r 29805 (sparseMask 0x5502c203d1051b05db08a108c5090f099d09d009e30aa90b753199319d31ef31f732273229327f328132e138073809388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7538 r) rfl
  let h7 := neg h (eq7472 r) rfl
  let h8 := neg h (eq7471 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq6719 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6650 r) rfl
  let h17 := neg h (eq6648 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 8 4 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_9_us r 1 h11)
    (cut1_8_9_us r 2 h15)
    (cut1_4_9_8s r h8)
    (cut1_10_9_us r 4 h14)
    (cut1_9_z_10s r 9 h13)
    (cut2_1_z_9s r 1 h10)
    (cut2_8_z_us r 1 2 h20)
    (cut2_4_z_8s r 1 h17)
    (cut2_10_z_us r 1 4 h18)
    (cut2_9_z_10s r 1 h12)
    (cut8_1_z_9p r 2 h23)
    (cut8_2_z_us r 2 1 h22)
    (cut8_4_z_us r 2 8 h21)
    (cut8_10_z_up r 2 4 h24)
    (cut8_9_z_10p r 2)
    (cut4_1_8_9s r h7)
    (cut4_2_8_us r 1 h16)
    (cut4_8_z_us r 8 2 h19)
    (cut4_10_8_us r 4 h9)
    (cut4_9_8_10s r h6)
    (cut10_1_z_up r 4 9)
    (cut10_2_z_up r 4 1)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_8_10_up r 2)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed29806 (r : Model) : Yes (asgn r) (seeds 29806) :=
  moveClause r 29806 (sparseMask 0x4b02c002d403ce03e2052105ec0879092f094b099d09d009e30aaf0b7531bb31c331d131d5322332253267326932f13807380938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7472 r) rfl
  let h8 := neg h (eq7471 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6718 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6678 r) rfl
  let h15 := neg h (eq6676 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq1191 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 2 9 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_8_us r 1 h11)
    (cut1_9_8_us r 2 h17)
    (cut1_4_8_9s r h8)
    (cut1_10_8_us r 4 h16)
    (cut1_8_z_10s r 8 h13)
    (cut2_1_z_8s r 1 h10)
    (cut2_9_z_us r 1 2 h20)
    (cut2_4_z_9s r 1 h15)
    (cut2_10_z_us r 1 4 h18)
    (cut2_8_z_10s r 1 h12)
    (cut9_1_z_up r 2 8 h22)
    (cut9_2_z_up r 2 1 h24)
    (cut9_4_z_up r 2 9 h25)
    (cut9_10_z_up r 2 4)
    (cut9_8_z_10p r 2)
    (cut4_1_9_8s r h7)
    (cut4_2_9_us r 1 h14)
    (cut4_9_z_us r 9 2 h19)
    (cut4_10_9_us r 4 h9)
    (cut4_8_9_10s r h6)
    (cut10_1_z_up r 4 8)
    (cut10_2_z_up r 4 1)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h21)
    (cut8_2_10_up r 1 h23)
    (cut8_9_10_up r 2)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h26)

theorem seed29807 (r : Model) : Yes (asgn r) (seeds 29807) :=
  moveClause r 29807 (sparseMask 0x5502d4038f03e2041f065506d008fd0957099d09a909bf09e30ab30aed3101310331d731db31f731fd3201327f3281329f32a135cd38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7550 r) rfl
  let h7 := neg h (eq7549 r) rfl
  let h8 := neg h (eq7186 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6764 r) rfl
  let h12 := neg h (eq6763 r) rfl
  let h13 := neg h (eq6700 r) rfl
  let h14 := neg h (eq6698 r) rfl
  let h15 := neg h (eq6695 r) rfl
  let h16 := neg h (eq6681 r) rfl
  let h17 := neg h (eq6679 r) rfl
  let h18 := neg h (eq6573 r) rfl
  let h19 := neg h (eq6572 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1197 r) rfl
  let h24 := neg h (eq812 r) rfl
  let h25 := neg h (eq457 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 2 10 3 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_2_9_us r 1 h12)
    (cut1_10_9_us r 2 h15)
    (cut1_3_9_10s r h7)
    (cut1_5_9_us r 3 h17)
    (cut1_9_z_5s r 9 h19)
    (cut2_1_z_9s r 1 h11)
    (cut2_10_z_us r 1 2 h22)
    (cut2_3_z_10s r 1 h14)
    (cut2_5_z_us r 1 3 h24)
    (cut2_9_z_5s r 1 h18)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut10_9_z_up r 2 5)
    (cut3_1_10_9s r h6)
    (cut3_2_10_us r 1 h13)
    (cut3_10_z_us r 10 2 h21)
    (cut3_5_10_us r 3 h10)
    (cut3_9_10_5s r h8)
    (cut5_1_z_9s r 3 h16)
    (cut5_2_z_us r 3 1 h25)
    (cut5_10_z_us r 3 2 h20)
    (cut5_3_z_10s r 3 h9)
    (cut5_9_z_us r 3 5 h23)
    (cut9_1_z_up r 5 9 h26)
    (cut9_2_z_up r 5 1 h27)
    (cut9_10_z_up r 5 2)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h28)

theorem seed29808 (r : Model) : Yes (asgn r) (seeds 29808) :=
  moveClause r 29808 (sparseMask 0x4b02c202d403d003e2041f087308f6092f096e099d09a909e30ab30b1131bb31c331ef31f131fd32013267326932ad381b381d38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7482 r) rfl
  let h8 := neg h (eq7481 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1232 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 10 3 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_8_us r 1 h11)
    (cut1_10_8_us r 2 h16)
    (cut1_3_8_10s r h8)
    (cut1_9_8_us r 3 h17)
    (cut1_8_z_9s r 8 h15)
    (cut2_1_z_8s r 1 h10)
    (cut2_10_z_us r 1 2 h19)
    (cut2_3_z_10s r 1 h13)
    (cut2_9_z_us r 1 3 h20)
    (cut2_8_z_9s r 1 h14)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_8_z_up r 2 9)
    (cut3_1_10_8s r h7)
    (cut3_2_10_us r 1 h12)
    (cut3_10_z_us r 10 2 h18)
    (cut3_9_10_us r 3 h9)
    (cut3_8_10_9s r h6)
    (cut9_1_z_up r 3 8 h22)
    (cut9_2_z_up r 3 1 h24)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h25)
    (cut8_1_9_up r 8 h21)
    (cut8_2_9_up r 1 h23)
    (cut8_10_9_up r 2)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h26)

theorem seed29809 (r : Model) : Yes (asgn r) (seeds 29809) :=
  moveClause r 29809 (sparseMask 0x4b02c202d403d003e20527087308f6092f096e099d09b509e30ab30b7131bb31c331ef31f132053209326732693301381f382138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7484 r) rfl
  let h8 := neg h (eq7483 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1232 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 2 10 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_2_8_us r 1 h11)
    (cut1_10_8_us r 2 h16)
    (cut1_4_8_10s r h8)
    (cut1_9_8_us r 4 h17)
    (cut1_8_z_9s r 8 h15)
    (cut2_1_z_8s r 1 h10)
    (cut2_10_z_us r 1 2 h19)
    (cut2_4_z_10s r 1 h13)
    (cut2_9_z_us r 1 4 h20)
    (cut2_8_z_9s r 1 h14)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_8_z_up r 2 9)
    (cut4_1_10_8s r h7)
    (cut4_2_10_us r 1 h12)
    (cut4_10_z_us r 10 2 h18)
    (cut4_9_10_us r 4 h9)
    (cut4_8_10_9s r h6)
    (cut9_1_z_up r 4 8 h22)
    (cut9_2_z_up r 4 1 h24)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h25)
    (cut8_1_9_up r 8 h21)
    (cut8_2_9_up r 1 h23)
    (cut8_10_9_up r 2)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h26)

theorem seed29810 (r : Model) : Yes (asgn r) (seeds 29810) :=
  moveClause r 29810 (sparseMask 0x5f00dd014501c00423049704ea0625066d06d008fd0957098109e909f90b8130ab30b130ff31f531f731fb31ff320b320f3239329533873541) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7116 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6694 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq164 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 3 0 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_0_10_us r 3 h17)
    (cut1_5_10_us r 0 h11)
    (cut1_9_10_5s r h6)
    (cut1_10_z_9s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_0_z_us r 1 3 h25)
    (cut3_5_z_us r 1 0 h20)
    (cut3_9_z_5s r 1 h9)
    (cut3_10_z_9s r 1 h8)
    (cut0_1_z_10s r 3 h18)
    (cut0_3_z_us r 3 1 h23)
    (cut0_5_z_us r 3 0 h21)
    (cut0_9_z_5s r 3 h16)
    (cut0_10_z_9s r 3 h15)
    (cut5_1_z_10s r 0 h10)
    (cut5_3_z_us r 0 1 h22)
    (cut5_0_z_us r 0 3 h24)
    (cut5_9_z_us r 0 5 h19)
    (cut5_10_z_9s r 0 h7)
    (cut9_1_z_10p r 5)
    (cut9_3_z_up r 5 1 h27)
    (cut9_0_z_up r 5 3 h26)
    (cut9_5_z_up r 5 0 h28)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_0_z_up r 9 3)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)

theorem seed29811 (r : Model) : Yes (asgn r) (seeds 29811) :=
  moveClause r 29811 (sparseMask 0x5f00dd016d01c0042304af04ea07030745079e09010961098109e909f90bc730ab30b1313f31f531f731fb31ff32133217324d32953403364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7250 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6694 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq932 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq184 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 1 3 0 6 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_0_10_us r 3 h17)
    (cut1_6_10_us r 0 h11)
    (cut1_9_10_6s r h6)
    (cut1_10_z_9s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_0_z_us r 1 3 h25)
    (cut3_6_z_us r 1 0 h20)
    (cut3_9_z_6s r 1 h9)
    (cut3_10_z_9s r 1 h8)
    (cut0_1_z_10s r 3 h18)
    (cut0_3_z_us r 3 1 h23)
    (cut0_6_z_us r 3 0 h21)
    (cut0_9_z_6s r 3 h16)
    (cut0_10_z_9s r 3 h15)
    (cut6_1_z_10s r 0 h10)
    (cut6_3_z_us r 0 1 h22)
    (cut6_0_z_us r 0 3 h24)
    (cut6_9_z_us r 0 6 h19)
    (cut6_10_z_9s r 0 h7)
    (cut9_1_z_10p r 6)
    (cut9_3_z_up r 6 1 h27)
    (cut9_0_z_up r 6 3 h26)
    (cut9_6_z_up r 6 0 h28)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_0_z_up r 9 3)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)

theorem seed29812 (r : Model) : Yes (asgn r) (seeds 29812) :=
  moveClause r 29812 (sparseMask 0x3700dd016d018f029902af042304af04c5060f06af06e7078107cb0807082d083d09e909f90c0b307b308130e130e330e930f131113115312d32333259325b3351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6725 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6564 r) rfl
  let h17 := neg h (eq6560 r) rfl
  let h18 := neg h (eq6557 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6508 r) rfl
  let h21 := neg h (eq6505 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq531 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq334 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 3 0 7 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_6_us r 1 h15)
    (cut1_0_6_us r 3 h20)
    (cut1_7_6_us r 0 h13)
    (cut1_5_6_7s r h7)
    (cut1_6_z_5s r 6 h18)
    (cut3_1_z_6s r 1 h14)
    (cut3_0_z_us r 1 3 h35)
    (cut3_7_z_us r 1 0 h24)
    (cut3_5_z_7s r 1 h11)
    (cut3_6_z_5s r 1 h12)
    (cut0_1_z_6s r 3 h21)
    (cut0_3_z_us r 3 1 h30)
    (cut0_7_z_us r 3 0 h25)
    (cut0_5_z_7s r 3 h17)
    (cut0_6_z_5s r 3 h19)
    (cut7_1_z_us r 0 6 h31)
    (cut7_3_z_us r 0 1 h28)
    (cut7_0_z_us r 0 3 h33)
    (cut7_5_z_us r 0 7 h27)
    (cut7_6_z_us r 0 5 h26)
    (cut5_1_7_6s r h6)
    (cut5_3_7_us r 1 h10)
    (cut5_0_7_us r 3 h16)
    (cut5_7_z_us r 7 0 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_1_z_us r 5 6 h32)
    (cut6_3_z_us r 5 1 h29)
    (cut6_0_z_us r 5 3 h34)
    (cut6_7_z_us r 5 0 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed29813 (r : Model) : Yes (asgn r) (seeds 29813) :=
  moveClause r 29813 (sparseMask 0x4b00dd018f01ab02c3042304c504d9060f06af06c107cb0807082d084b086508ef09e909f90c0b3093309930e930f130f530f7318f319331af31b332373259325b3357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6645 r) rfl
  let h15 := neg h (eq6643 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6564 r) rfl
  let h19 := neg h (eq6560 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq612 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 3 0 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h15)
    (cut1_0_8_us r 3 h20)
    (cut1_7_8_us r 0 h13)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h16)
    (cut3_1_z_8s r 1 h14)
    (cut3_0_z_us r 1 3 h35)
    (cut3_7_z_us r 1 0 h25)
    (cut3_5_z_7s r 1 h10)
    (cut3_8_z_5s r 1 h11)
    (cut0_1_z_8s r 3 h21)
    (cut0_3_z_us r 3 1 h31)
    (cut0_7_z_us r 3 0 h26)
    (cut0_5_z_7s r 3 h19)
    (cut0_8_z_5s r 3 h17)
    (cut7_1_z_8s r 0 h12)
    (cut7_3_z_us r 0 1 h30)
    (cut7_0_z_us r 0 3 h34)
    (cut7_5_z_us r 0 7 h28)
    (cut7_8_z_us r 0 5 h22)
    (cut5_1_7_8s r h6)
    (cut5_3_7_us r 1 h9)
    (cut5_0_7_us r 3 h18)
    (cut5_7_z_us r 7 0 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_1_z_us r 5 8 h32)
    (cut8_3_z_us r 5 1 h29)
    (cut8_0_z_us r 5 3 h33)
    (cut8_7_z_us r 5 0 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29814 (r : Model) : Yes (asgn r) (seeds 29814) :=
  moveClause r 29814 (sparseMask 0x4b00dd018f01ab02c3042304c504d906ed0781079107cb0807083d084b086908ef09e909f90c0b309330993129313131353137318f319331af31b3324b325d325f33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6645 r) rfl
  let h15 := neg h (eq6643 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq6598 r) rfl
  let h18 := neg h (eq6596 r) rfl
  let h19 := neg h (eq6592 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq612 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 3 0 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h15)
    (cut1_0_8_us r 3 h20)
    (cut1_7_8_us r 0 h13)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h16)
    (cut3_1_z_8s r 1 h14)
    (cut3_0_z_us r 1 3 h35)
    (cut3_7_z_us r 1 0 h25)
    (cut3_6_z_7s r 1 h10)
    (cut3_8_z_6s r 1 h11)
    (cut0_1_z_8s r 3 h21)
    (cut0_3_z_us r 3 1 h31)
    (cut0_7_z_us r 3 0 h26)
    (cut0_6_z_7s r 3 h19)
    (cut0_8_z_6s r 3 h17)
    (cut7_1_z_8s r 0 h12)
    (cut7_3_z_us r 0 1 h30)
    (cut7_0_z_us r 0 3 h34)
    (cut7_6_z_us r 0 7 h28)
    (cut7_8_z_us r 0 6 h22)
    (cut6_1_7_8s r h6)
    (cut6_3_7_us r 1 h9)
    (cut6_0_7_us r 3 h18)
    (cut6_7_z_us r 7 0 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h32)
    (cut8_3_z_us r 6 1 h29)
    (cut8_0_z_us r 6 3 h33)
    (cut8_7_z_us r 6 0 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29815 (r : Model) : Yes (asgn r) (seeds 29815) :=
  moveClause r 29815 (sparseMask 0x5500dd01ab01c002ae02c202d4042304d904ea07bb084b0856087d08b308ef08f609050968096e09e909f90c4d309f30a531713179317d317f31c731cb31ef3263327732793813) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq6634 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6628 r) rfl
  let h17 := neg h (eq6526 r) rfl
  let h18 := neg h (eq6523 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq1063 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq112 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 0 8 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_0_9_us r 3 h17)
    (cut1_8_9_us r 0 h10)
    (cut1_7_9_8s r h6)
    (cut1_9_z_7s r 9 h13)
    (cut3_1_z_9s r 1 h11)
    (cut3_0_z_us r 1 3 h26)
    (cut3_8_z_us r 1 0 h20)
    (cut3_7_z_8s r 1 h8)
    (cut3_9_z_7s r 1 h9)
    (cut0_1_z_9s r 3 h18)
    (cut0_3_z_us r 3 1 h24)
    (cut0_8_z_us r 3 0 h21)
    (cut0_7_z_8s r 3 h16)
    (cut0_9_z_7s r 3 h14)
    (cut8_1_z_9p r 0 h29)
    (cut8_3_z_us r 0 1 h23)
    (cut8_0_z_us r 0 3 h25)
    (cut8_7_z_us r 0 8 h22)
    (cut8_9_z_up r 0 7 h35)
    (cut7_1_8_9p r h28)
    (cut7_3_8_us r 1 h7)
    (cut7_0_8_us r 3 h15)
    (cut7_8_z_us r 8 0 h19)
    (cut7_9_8_up r 7 h34)
    (cut9_1_z_up r 7 9 h30)
    (cut9_3_z_up r 7 1 h31)
    (cut9_0_z_up r 7 3 h27)
    (cut9_8_z_up r 7 0 h33)
    (cut9_7_z_up r 7 8 h32)

theorem seed29816 (r : Model) : Yes (asgn r) (seeds 29816) :=
  moveClause r 29816 (sparseMask 0x4b00dd01ab01c002c302d4042304d904ea061b06c006d0086508f60913093d0957096e09e909f90c8d3093309930f530f730fd3105318f319331bb3237328732893383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6574 r) rfl
  let h16 := neg h (eq6570 r) rfl
  let h17 := neg h (eq6567 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6520 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 0 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h14)
    (cut1_0_8_us r 3 h19)
    (cut1_9_8_us r 0 h12)
    (cut1_5_8_9s r h7)
    (cut1_8_z_5s r 8 h17)
    (cut3_1_z_8s r 1 h13)
    (cut3_0_z_us r 1 3 h28)
    (cut3_9_z_us r 1 0 h22)
    (cut3_5_z_9s r 1 h10)
    (cut3_8_z_5s r 1 h11)
    (cut0_1_z_8s r 3 h20)
    (cut0_3_z_us r 3 1 h25)
    (cut0_9_z_us r 3 0 h23)
    (cut0_5_z_9s r 3 h16)
    (cut0_8_z_5s r 3 h18)
    (cut9_1_z_up r 0 8 h30)
    (cut9_3_z_up r 0 1 h31)
    (cut9_0_z_up r 0 3 h29)
    (cut9_5_z_up r 0 9 h33)
    (cut9_8_z_up r 0 5 h34)
    (cut5_1_9_8s r h6)
    (cut5_3_9_us r 1 h9)
    (cut5_0_9_us r 3 h15)
    (cut5_9_z_us r 9 0 h21)
    (cut5_8_9_us r 5 h8)
    (cut8_1_z_us r 5 8 h26)
    (cut8_3_z_us r 5 1 h24)
    (cut8_0_z_us r 5 3 h27)
    (cut8_9_z_up r 5 0 h35)
    (cut8_5_z_9p r 5 h32)

theorem seed29817 (r : Model) : Yes (asgn r) (seeds 29817) :=
  moveClause r 29817 (sparseMask 0x4b00dd01ab01c002ae02c302d4042304d904ea07c1084a0856086d08ee08f60913093d0969096e09e909f90c8d3093309931733175317b3183318f319331bb3261328f32913813) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6520 r) rfl
  let h18 := neg h (eq6517 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq355 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq112 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 0 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_0_8_us r 3 h17)
    (cut1_9_8_us r 0 h10)
    (cut1_7_8_9s r h6)
    (cut1_8_z_7s r 8 h15)
    (cut3_1_z_8s r 1 h11)
    (cut3_0_z_us r 1 3 h26)
    (cut3_9_z_us r 1 0 h20)
    (cut3_7_z_9s r 1 h8)
    (cut3_8_z_7s r 1 h9)
    (cut0_1_z_8s r 3 h18)
    (cut0_3_z_us r 3 1 h23)
    (cut0_9_z_us r 3 0 h21)
    (cut0_7_z_9s r 3 h14)
    (cut0_8_z_7s r 3 h16)
    (cut9_1_z_up r 0 8 h29)
    (cut9_3_z_up r 0 1 h30)
    (cut9_0_z_up r 0 3 h27)
    (cut9_7_z_up r 0 9 h32)
    (cut9_8_z_up r 0 7 h34)
    (cut7_1_9_8p r h28)
    (cut7_3_9_us r 1 h7)
    (cut7_0_9_us r 3 h13)
    (cut7_9_z_us r 9 0 h19)
    (cut7_8_9_up r 7 h33)
    (cut8_1_z_us r 7 8 h24)
    (cut8_3_z_us r 7 1 h22)
    (cut8_0_z_us r 7 3 h25)
    (cut8_9_z_up r 7 0 h35)
    (cut8_7_z_9p r 7 h31)

theorem seed29818 (r : Model) : Yes (asgn r) (seeds 29818) :=
  moveClause r 29818 (sparseMask 0x5500dd01a601c002d4042304d604ea08790909098509a909d009e909f90ccb309f30a531b931bb31bf31c731cb31f7327b32ab38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6526 r) rfl
  let h16 := neg h (eq6523 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq620 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 0 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h11)
    (cut1_0_9_us r 3 h15)
    (cut1_10_9_us r 0 h9)
    (cut1_8_9_10s r h6)
    (cut1_9_z_8s r 9 h13)
    (cut3_1_z_9s r 1 h10)
    (cut3_0_z_us r 1 3 h20)
    (cut3_10_z_us r 1 0 h17)
    (cut3_8_z_10s r 1 h7)
    (cut3_9_z_8s r 1 h8)
    (cut0_1_z_9s r 3 h16)
    (cut0_3_z_us r 3 1 h19)
    (cut0_10_z_us r 3 0 h18)
    (cut0_8_z_10s r 3 h12)
    (cut0_9_z_8s r 3 h14)
    (cut10_1_z_up r 0 9)
    (cut10_3_z_up r 0 1)
    (cut10_0_z_up r 0 3)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut8_1_10_9p r )
    (cut8_3_10_up r 1 h24)
    (cut8_0_10_up r 3 h21)
    (cut8_10_z_up r 10 0 h26)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h23)
    (cut9_3_z_up r 8 1 h25)
    (cut9_0_z_up r 8 3 h22)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)

theorem seed29819 (r : Model) : Yes (asgn r) (seeds 29819) :=
  moveClause r 29819 (sparseMask 0x5502d4035303a703e2045b04af04ea0609069b06d0072f0745076f079e08fd096109f90a970ad1310131033123312731c731cb31df31e3323932453247327f32813349362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7236 r) rfl
  let h7 := neg h (eq7235 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6685 r) rfl
  let h15 := neg h (eq6683 r) rfl
  let h16 := neg h (eq6673 r) rfl
  let h17 := neg h (eq6671 r) rfl
  let h18 := neg h (eq6591 r) rfl
  let h19 := neg h (eq6589 r) rfl
  let h20 := neg h (eq6573 r) rfl
  let h21 := neg h (eq6572 r) rfl
  let h22 := neg h (eq1202 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq559 r) rfl
  let h29 := neg h (eq469 r) rfl
  let h30 := neg h (eq427 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 1 3 2 6 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h17)
    (cut1_2_9_us r 3 h10)
    (cut1_6_9_us r 2 h15)
    (cut1_5_9_6s r h7)
    (cut1_9_z_5s r 9 h21)
    (cut3_1_z_9s r 1 h16)
    (cut3_2_z_us r 1 3 h30)
    (cut3_6_z_us r 1 2 h24)
    (cut3_5_z_6s r 1 h12)
    (cut3_9_z_5s r 1 h13)
    (cut2_1_z_9s r 3 h9)
    (cut2_3_z_us r 3 1 h28)
    (cut2_6_z_us r 3 2 h25)
    (cut2_5_z_6s r 3 h19)
    (cut2_9_z_5s r 3 h20)
    (cut6_1_z_9s r 2 h14)
    (cut6_3_z_us r 2 1 h27)
    (cut6_2_z_us r 2 3 h29)
    (cut6_5_z_us r 2 6 h26)
    (cut6_9_z_us r 2 5 h22)
    (cut5_1_6_9s r h6)
    (cut5_3_6_us r 1 h11)
    (cut5_2_6_us r 3 h18)
    (cut5_6_z_us r 6 2 h23)
    (cut5_9_6_us r 5 h8)
    (cut9_1_z_up r 5 9 h31)
    (cut9_3_z_up r 5 1 h33)
    (cut9_2_z_up r 5 3 h32)
    (cut9_6_z_up r 5 2 h35)
    (cut9_5_z_up r 5 6 h34)

theorem seed29820 (r : Model) : Yes (asgn r) (seeds 29820) :=
  moveClause r 29820 (sparseMask 0x4b02c3035303bd03d1045b04c504d9060f06af06c107f30807082d084b086508ef09f90aa10ad130f730f931633167318f319331af31b332373259325b326732693357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq6645 r) rfl
  let h17 := neg h (eq6643 r) rfl
  let h18 := neg h (eq6623 r) rfl
  let h19 := neg h (eq6621 r) rfl
  let h20 := neg h (eq6568 r) rfl
  let h21 := neg h (eq6567 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq1019 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq612 r) rfl
  let h31 := neg h (eq559 r) rfl
  let h32 := neg h (eq490 r) rfl
  let h33 := neg h (eq480 r) rfl
  let h34 := neg h (eq427 r) rfl
  let h35 := neg h (eq355 r) rfl
  sixTest r.q 1 3 2 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h17)
    (cut1_2_8_us r 3 h10)
    (cut1_7_8_us r 2 h15)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h21)
    (cut3_1_z_8s r 1 h16)
    (cut3_2_z_us r 1 3 h34)
    (cut3_7_z_us r 1 2 h25)
    (cut3_5_z_7s r 1 h12)
    (cut3_8_z_5s r 1 h13)
    (cut2_1_z_8s r 3 h9)
    (cut2_3_z_us r 3 1 h31)
    (cut2_7_z_us r 3 2 h26)
    (cut2_5_z_7s r 3 h19)
    (cut2_8_z_5s r 3 h20)
    (cut7_1_z_8s r 2 h14)
    (cut7_3_z_us r 2 1 h30)
    (cut7_2_z_us r 2 3 h33)
    (cut7_5_z_us r 2 7 h28)
    (cut7_8_z_us r 2 5 h22)
    (cut5_1_7_8s r h6)
    (cut5_3_7_us r 1 h11)
    (cut5_2_7_us r 3 h18)
    (cut5_7_z_us r 7 2 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_1_z_us r 5 8 h35)
    (cut8_3_z_us r 5 1 h29)
    (cut8_2_z_us r 5 3 h32)
    (cut8_7_z_us r 5 2 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29821 (r : Model) : Yes (asgn r) (seeds 29821) :=
  moveClause r 29821 (sparseMask 0x4b02c3035303bd03d1045b04c504d906ed0781079107f30807083d084b086908ef09f90aa10ad131373139316b316f318f319331af31b3324b325d325f3267326933df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq6645 r) rfl
  let h17 := neg h (eq6643 r) rfl
  let h18 := neg h (eq6627 r) rfl
  let h19 := neg h (eq6625 r) rfl
  let h20 := neg h (eq6600 r) rfl
  let h21 := neg h (eq6599 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq1019 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq612 r) rfl
  let h31 := neg h (eq559 r) rfl
  let h32 := neg h (eq490 r) rfl
  let h33 := neg h (eq480 r) rfl
  let h34 := neg h (eq427 r) rfl
  let h35 := neg h (eq355 r) rfl
  sixTest r.q 1 3 2 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h17)
    (cut1_2_8_us r 3 h10)
    (cut1_7_8_us r 2 h15)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h21)
    (cut3_1_z_8s r 1 h16)
    (cut3_2_z_us r 1 3 h34)
    (cut3_7_z_us r 1 2 h25)
    (cut3_6_z_7s r 1 h12)
    (cut3_8_z_6s r 1 h13)
    (cut2_1_z_8s r 3 h9)
    (cut2_3_z_us r 3 1 h31)
    (cut2_7_z_us r 3 2 h26)
    (cut2_6_z_7s r 3 h19)
    (cut2_8_z_6s r 3 h20)
    (cut7_1_z_8s r 2 h14)
    (cut7_3_z_us r 2 1 h30)
    (cut7_2_z_us r 2 3 h33)
    (cut7_6_z_us r 2 7 h28)
    (cut7_8_z_us r 2 6 h22)
    (cut6_1_7_8s r h6)
    (cut6_3_7_us r 1 h11)
    (cut6_2_7_us r 3 h18)
    (cut6_7_z_us r 7 2 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h35)
    (cut8_3_z_us r 6 1 h29)
    (cut8_2_z_us r 6 3 h32)
    (cut8_7_z_us r 6 2 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29822 (r : Model) : Yes (asgn r) (seeds 29822) :=
  moveClause r 29822 (sparseMask 0x4102af02c3035303bd03d1045b04c504d9061506c107b1084b08a108b308d508ef09f90aa90ad130ed30ef31513155317531a131a5323532513253326f32713369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6654 r) rfl
  let h16 := neg h (eq6652 r) rfl
  let h17 := neg h (eq6630 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6562 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq559 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq427 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq345 r) rfl
  sixTest r.q 1 3 2 8 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_2_7_us r 3 h13)
    (cut1_8_7_us r 2 h17)
    (cut1_5_7_8s r h7)
    (cut1_7_z_5s r 7 h21)
    (cut3_1_z_7s r 1 h18)
    (cut3_2_z_us r 1 3 h33)
    (cut3_8_z_us r 1 2 h24)
    (cut3_5_z_8s r 1 h11)
    (cut3_7_z_5s r 1 h14)
    (cut2_1_z_7s r 3 h12)
    (cut2_3_z_us r 3 1 h30)
    (cut2_8_z_us r 3 2 h25)
    (cut2_5_z_8s r 3 h16)
    (cut2_7_z_5s r 3 h20)
    (cut8_1_z_us r 2 7 h34)
    (cut8_3_z_us r 2 1 h28)
    (cut8_2_z_us r 2 3 h31)
    (cut8_5_z_us r 2 8 h27)
    (cut8_7_z_us r 2 5 h26)
    (cut5_1_8_7s r h6)
    (cut5_3_8_us r 1 h10)
    (cut5_2_8_us r 3 h15)
    (cut5_8_z_us r 8 2 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_1_z_us r 5 7 h35)
    (cut7_3_z_us r 5 1 h29)
    (cut7_2_z_us r 5 3 h32)
    (cut7_8_z_us r 5 2 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29823 (r : Model) : Yes (asgn r) (seeds 29823) :=
  moveClause r 29823 (sparseMask 0x5502c202d4035303d103e2045b04d904ea061506c106d008a108b308d508f608fd096e09f90aa90ad13101310331a131a531c731cb31ef3239326f3271327f3281336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6673 r) rfl
  let h16 := neg h (eq6671 r) rfl
  let h17 := neg h (eq6654 r) rfl
  let h18 := neg h (eq6652 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6572 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq559 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq427 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 2 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h16)
    (cut1_2_9_us r 3 h10)
    (cut1_8_9_us r 2 h14)
    (cut1_5_9_8s r h7)
    (cut1_9_z_5s r 9 h20)
    (cut3_1_z_9s r 1 h15)
    (cut3_2_z_us r 1 3 h28)
    (cut3_8_z_us r 1 2 h22)
    (cut3_5_z_8s r 1 h12)
    (cut3_9_z_5s r 1 h13)
    (cut2_1_z_9s r 3 h9)
    (cut2_3_z_us r 3 1 h26)
    (cut2_8_z_us r 3 2 h23)
    (cut2_5_z_8s r 3 h18)
    (cut2_9_z_5s r 3 h19)
    (cut8_1_z_9p r 2 h29)
    (cut8_3_z_us r 2 1 h25)
    (cut8_2_z_us r 2 3 h27)
    (cut8_5_z_us r 2 8 h24)
    (cut8_9_z_up r 2 5 h35)
    (cut5_1_8_9s r h6)
    (cut5_3_8_us r 1 h11)
    (cut5_2_8_us r 3 h17)
    (cut5_8_z_us r 8 2 h21)
    (cut5_9_8_us r 5 h8)
    (cut9_1_z_up r 5 9 h30)
    (cut9_3_z_up r 5 1 h32)
    (cut9_2_z_up r 5 3 h31)
    (cut9_8_z_up r 5 2 h34)
    (cut9_5_z_up r 5 8 h33)

theorem seed29824 (r : Model) : Yes (asgn r) (seeds 29824) :=
  moveClause r 29824 (sparseMask 0x4102af02c3035303bd03d1045b04c504d906f3079107b5084b08a108b308e308ef09f90aa90ad1312d312f31513155317531a931ad3249325132533273327533eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6658 r) rfl
  let h16 := neg h (eq6656 r) rfl
  let h17 := neg h (eq6630 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6594 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq559 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq427 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq345 r) rfl
  sixTest r.q 1 3 2 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_2_7_us r 3 h13)
    (cut1_8_7_us r 2 h17)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h21)
    (cut3_1_z_7s r 1 h18)
    (cut3_2_z_us r 1 3 h33)
    (cut3_8_z_us r 1 2 h24)
    (cut3_6_z_8s r 1 h11)
    (cut3_7_z_6s r 1 h14)
    (cut2_1_z_7s r 3 h12)
    (cut2_3_z_us r 3 1 h30)
    (cut2_8_z_us r 3 2 h25)
    (cut2_6_z_8s r 3 h16)
    (cut2_7_z_6s r 3 h20)
    (cut8_1_z_us r 2 7 h34)
    (cut8_3_z_us r 2 1 h28)
    (cut8_2_z_us r 2 3 h31)
    (cut8_6_z_us r 2 8 h27)
    (cut8_7_z_us r 2 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_3_8_us r 1 h10)
    (cut6_2_8_us r 3 h15)
    (cut6_8_z_us r 8 2 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h35)
    (cut7_3_z_us r 6 1 h29)
    (cut7_2_z_us r 6 3 h32)
    (cut7_8_z_us r 6 2 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29825 (r : Model) : Yes (asgn r) (seeds 29825) :=
  moveClause r 29825 (sparseMask 0x4102d4035303e2045b04ea07c7092f093d0966098109ca09f90aaf0ad131513155317f31f9321b321d321f322132513253329532a732a9373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6696 r) rfl
  let h17 := neg h (eq6635 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq559 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 1 3 2 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_2_7_us r 3 h11)
    (cut1_9_7_us r 2 h17)
    (cut1_10_7_9s r h6)
    (cut1_7_z_10s r 7 h15)
    (cut3_1_z_7s r 1 h18)
    (cut3_2_z_us r 1 3 h23)
    (cut3_9_z_us r 1 2 h20)
    (cut3_10_z_9s r 1 h9)
    (cut3_7_z_10s r 1 h8)
    (cut2_1_z_7s r 3 h10)
    (cut2_3_z_us r 3 1 h22)
    (cut2_9_z_us r 3 2 h21)
    (cut2_10_z_9s r 3 h16)
    (cut2_7_z_10s r 3 h14)
    (cut9_1_z_up r 2 7 h24)
    (cut9_3_z_up r 2 1 h26)
    (cut9_2_z_up r 2 3 h25)
    (cut9_10_z_up r 2 9)
    (cut9_7_z_10p r 2)
    (cut10_1_z_up r 9 7)
    (cut10_3_z_up r 9 1)
    (cut10_2_z_up r 9 3)
    (cut10_9_z_up r 9 2)
    (cut10_7_z_up r 9 10)
    (cut7_1_10_us r 7 h13)
    (cut7_3_10_us r 1 h7)
    (cut7_2_10_us r 3 h12)
    (cut7_9_10_up r 2 h27)
    (cut7_10_z_9p r 10 h28)

theorem seed29826 (r : Model) : Yes (asgn r) (seeds 29826) :=
  moveClause r 29826 (sparseMask 0x37047d0497057f0599066d068506ff097109bf09c709f90adf0b4d311131153119311d3121312532133217323b32a332a532b732f732f9338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7076 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6711 r) rfl
  let h16 := neg h (eq6709 r) rfl
  let h17 := neg h (eq6590 r) rfl
  let h18 := neg h (eq6588 r) rfl
  let h19 := neg h (eq6586 r) rfl
  let h20 := neg h (eq6584 r) rfl
  let h21 := neg h (eq6582 r) rfl
  let h22 := neg h (eq6580 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq824 r) rfl
  let h27 := neg h (eq718 r) rfl
  let h28 := neg h (eq705 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq576 r) rfl
  sixTest r.q 1 3 4 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_6_us r 1 h22)
    (cut1_4_6_us r 3 h20)
    (cut1_5_6_us r 4 h18)
    (cut1_10_6_5s r h6)
    (cut1_6_z_10s r 6 h16)
    (cut3_1_z_6s r 1 h21)
    (cut3_4_z_us r 1 3 h28)
    (cut3_5_z_us r 1 4 h26)
    (cut3_10_z_5s r 1 h14)
    (cut3_6_z_10s r 1 h13)
    (cut4_1_z_6s r 3 h19)
    (cut4_3_z_us r 3 1 h30)
    (cut4_5_z_us r 3 4 h25)
    (cut4_10_z_5s r 3 h11)
    (cut4_6_z_10s r 3 h10)
    (cut5_1_z_6s r 4 h17)
    (cut5_3_z_us r 4 1 h29)
    (cut5_4_z_us r 4 3 h27)
    (cut5_10_z_us r 4 5 h24)
    (cut5_6_z_10s r 4 h8)
    (cut10_1_z_up r 5 6)
    (cut10_3_z_up r 5 1)
    (cut10_4_z_up r 5 3)
    (cut10_5_z_up r 5 4)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_us r 6 h15)
    (cut6_3_10_us r 1 h12)
    (cut6_4_10_us r 3 h9)
    (cut6_5_10_us r 4 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed29827 (r : Model) : Yes (asgn r) (seeds 29827) :=
  moveClause r 29827 (sparseMask 0x4b02c002d4047d04d604ea057f05d805ec0879093d094b098109f90adf0b71318f31933197319b31bb3223329532ab32f132ff3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6649 r) rfl
  let h14 := neg h (eq6647 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq759 r) rfl
  sixTest r.q 1 3 4 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h16)
    (cut1_4_8_us r 3 h14)
    (cut1_9_8_us r 4 h12)
    (cut1_10_8_9s r h6)
    (cut1_8_z_10s r 8 h11)
    (cut3_1_z_8s r 1 h15)
    (cut3_4_z_us r 1 3 h19)
    (cut3_9_z_us r 1 4 h18)
    (cut3_10_z_9s r 1 h10)
    (cut3_8_z_10s r 1 h9)
    (cut4_1_z_8s r 3 h13)
    (cut4_3_z_us r 3 1 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_10_z_9s r 3 h8)
    (cut4_8_z_10s r 3 h7)
    (cut9_1_z_up r 4 8 h22)
    (cut9_3_z_up r 4 1 h24)
    (cut9_4_z_up r 4 3 h26)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_1_z_up r 9 8)
    (cut10_3_z_up r 9 1)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h21)
    (cut8_3_10_up r 1 h23)
    (cut8_4_10_up r 3 h25)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed29828 (r : Model) : Yes (asgn r) (seeds 29828) :=
  moveClause r 29828 (sparseMask 0x33005f014501ab02c0049704d90625066d06c108b308d5097d09d009f90aed0c4d3073307930f531c331fb31ff320b320f3223327d3373339534b334b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7046 r) rfl
  let h7 := neg h (eq7045 r) rfl
  let h8 := neg h (eq6902 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6699 r) rfl
  let h15 := neg h (eq6697 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6504 r) rfl
  let h19 := neg h (eq6501 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1115 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq824 r) rfl
  let h24 := neg h (eq788 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq589 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq164 r) rfl
  let h29 := pos h (eq353 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 5 0 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_10_us r 1 h15)
    (cut1_5_10_us r 3 h13)
    (cut1_0_10_5s r h6)
    (cut1_8_10_us r 0 h11)
    (cut1_10_z_8s r 10 h16)
    (cut3_1_z_10s r 1 h14)
    (cut3_5_z_us r 1 3 h23)
    (cut3_0_z_5s r 1 h18)
    (cut3_8_z_us r 1 0 h21)
    (cut3_10_z_8s r 1 h10)
    (cut5_1_z_10s r 3 h12)
    (cut5_3_z_us r 3 1 h26)
    (cut5_0_z_us r 3 5 h28)
    (cut5_8_z_us r 3 0 h20)
    (cut5_10_z_8s r 3 h9)
    (cut0_1_5_10s r h7)
    (cut0_3_5_us r 1 h19)
    (cut0_5_z_us r 5 3 h24)
    (cut0_8_5_us r 0 h17)
    (cut0_10_5_8s r h8)
    (cut8_1_z_10p r 0 h29)
    (cut8_3_z_us r 0 1 h25)
    (cut8_5_z_us r 0 3 h22)
    (cut8_0_z_us r 0 5 h27)
    (cut8_10_z_up r 0 8 h30)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_5_z_up r 8 3)
    (cut10_0_z_up r 8 5)
    (cut10_8_z_up r 8 0)

theorem seed29829 (r : Model) : Yes (asgn r) (seeds 29829) :=
  moveClause r 29829 (sparseMask 0x4102f3038f04970655066d07c709a909bf09cd09f90ab30aed30d130d5310d31513155316131653189321b321f322132a732a93391339334f334f5358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7154 r) rfl
  let h7 := neg h (eq7078 r) rfl
  let h8 := neg h (eq7077 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6783 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6640 r) rfl
  let h17 := neg h (eq6622 r) rfl
  let h18 := neg h (eq6620 r) rfl
  let h19 := neg h (eq6614 r) rfl
  let h20 := neg h (eq6612 r) rfl
  let h21 := neg h (eq6578 r) rfl
  let h22 := neg h (eq6550 r) rfl
  let h23 := neg h (eq6548 r) rfl
  let h24 := neg h (eq1256 r) rfl
  let h25 := neg h (eq1249 r) rfl
  let h26 := neg h (eq1238 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq812 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq457 r) rfl
  sixTest r.q 1 3 5 2 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_7_us r 1 h20)
    (cut1_5_7_us r 3 h18)
    (cut1_2_7_5s r h8)
    (cut1_10_7_us r 2 h16)
    (cut1_7_z_10s r 7 h15)
    (cut3_1_z_7s r 1 h19)
    (cut3_5_z_us r 1 3 h27)
    (cut3_2_z_5s r 1 h22)
    (cut3_10_z_us r 1 2 h26)
    (cut3_7_z_10s r 1 h12)
    (cut5_1_z_7s r 3 h17)
    (cut5_3_z_us r 3 1 h29)
    (cut5_2_z_us r 3 5 h30)
    (cut5_10_z_us r 3 2 h25)
    (cut5_7_z_10s r 3 h10)
    (cut2_1_5_7s r h7)
    (cut2_3_5_us r 1 h23)
    (cut2_5_z_us r 5 3 h28)
    (cut2_10_5_us r 2 h21)
    (cut2_7_5_10s r h6)
    (cut10_1_z_up r 2 7)
    (cut10_3_z_up r 2 1)
    (cut10_5_z_up r 2 3)
    (cut10_2_z_up r 2 5)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_us r 7 h14)
    (cut7_3_10_us r 1 h11)
    (cut7_5_10_us r 3 h9)
    (cut7_2_10_us r 5 h13)
    (cut7_10_z_us r 10 2 h24)

theorem seed29830 (r : Model) : Yes (asgn r) (seeds 29830) :=
  moveClause r 29830 (sparseMask 0x4b02c002f3038f03ce049704d60655066d06be087909a909bf09d009f90ab30aed30d130d5310d318f3193319f31a331c3322332ab339735073509358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq7088 r) rfl
  let h8 := neg h (eq7087 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq6578 r) rfl
  let h18 := neg h (eq6550 r) rfl
  let h19 := neg h (eq6548 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq824 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq457 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 5 2 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h16)
    (cut1_5_8_us r 3 h14)
    (cut1_2_8_5s r h8)
    (cut1_10_8_us r 2 h12)
    (cut1_8_z_10s r 8 h11)
    (cut3_1_z_8s r 1 h15)
    (cut3_5_z_us r 1 3 h22)
    (cut3_2_z_5s r 1 h18)
    (cut3_10_z_us r 1 2 h21)
    (cut3_8_z_10s r 1 h10)
    (cut5_1_z_8s r 3 h13)
    (cut5_3_z_us r 3 1 h24)
    (cut5_2_z_us r 3 5 h25)
    (cut5_10_z_us r 3 2 h20)
    (cut5_8_z_10s r 3 h9)
    (cut2_1_5_8s r h7)
    (cut2_3_5_us r 1 h19)
    (cut2_5_z_us r 5 3 h23)
    (cut2_10_5_us r 2 h17)
    (cut2_8_5_10s r h6)
    (cut10_1_z_up r 2 8)
    (cut10_3_z_up r 2 1)
    (cut10_5_z_up r 2 3)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h26)
    (cut8_3_10_up r 1 h28)
    (cut8_5_10_up r 3 h29)
    (cut8_2_10_up r 5 h27)
    (cut8_10_z_up r 10 2 h30)

theorem seed29831 (r : Model) : Yes (asgn r) (seeds 29831) :=
  moveClause r 29831 (sparseMask 0x5502f3038f04970655066d090f09a909bf09f90ab30aed30d130d5310d31c731cb31d731db31f7322732ad339b351b351d3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7098 r) rfl
  let h8 := neg h (eq7097 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6673 r) rfl
  let h16 := neg h (eq6671 r) rfl
  let h17 := neg h (eq6578 r) rfl
  let h18 := neg h (eq6550 r) rfl
  let h19 := neg h (eq6548 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq824 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq457 r) rfl
  sixTest r.q 1 3 5 2 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_9_us r 1 h16)
    (cut1_5_9_us r 3 h14)
    (cut1_2_9_5s r h8)
    (cut1_10_9_us r 2 h12)
    (cut1_9_z_10s r 9 h11)
    (cut3_1_z_9s r 1 h15)
    (cut3_5_z_us r 1 3 h22)
    (cut3_2_z_5s r 1 h18)
    (cut3_10_z_us r 1 2 h21)
    (cut3_9_z_10s r 1 h10)
    (cut5_1_z_9s r 3 h13)
    (cut5_3_z_us r 3 1 h24)
    (cut5_2_z_us r 3 5 h25)
    (cut5_10_z_us r 3 2 h20)
    (cut5_9_z_10s r 3 h9)
    (cut2_1_5_9s r h7)
    (cut2_3_5_us r 1 h19)
    (cut2_5_z_us r 5 3 h23)
    (cut2_10_5_us r 2 h17)
    (cut2_9_5_10s r h6)
    (cut10_1_z_up r 2 9)
    (cut10_3_z_up r 2 1)
    (cut10_5_z_up r 2 3)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_5_10_up r 3)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)

theorem seed29832 (r : Model) : Yes (asgn r) (seeds 29832) :=
  moveClause r 29832 (sparseMask 0x4b02c002f903a703ce04af04d6072f0745078e087909a909c709d009f90ab30af931133117314d318f319331a731ab31c3322332ab340d360d360f3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7285 r) rfl
  let h7 := neg h (eq7219 r) rfl
  let h8 := neg h (eq7218 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq6610 r) rfl
  let h18 := neg h (eq6583 r) rfl
  let h19 := neg h (eq6581 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq932 r) rfl
  let h23 := neg h (eq921 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq469 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 6 2 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h16)
    (cut1_6_8_us r 3 h14)
    (cut1_2_8_6s r h8)
    (cut1_10_8_us r 2 h12)
    (cut1_8_z_10s r 8 h11)
    (cut3_1_z_8s r 1 h15)
    (cut3_6_z_us r 1 3 h22)
    (cut3_2_z_6s r 1 h18)
    (cut3_10_z_us r 1 2 h21)
    (cut3_8_z_10s r 1 h10)
    (cut6_1_z_8s r 3 h13)
    (cut6_3_z_us r 3 1 h24)
    (cut6_2_z_us r 3 6 h25)
    (cut6_10_z_us r 3 2 h20)
    (cut6_8_z_10s r 3 h9)
    (cut2_1_6_8s r h7)
    (cut2_3_6_us r 1 h19)
    (cut2_6_z_us r 6 3 h23)
    (cut2_10_6_us r 2 h17)
    (cut2_8_6_10s r h6)
    (cut10_1_z_up r 2 8)
    (cut10_3_z_up r 2 1)
    (cut10_6_z_up r 2 3)
    (cut10_2_z_up r 2 6)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h26)
    (cut8_3_10_up r 1 h28)
    (cut8_6_10_up r 3 h29)
    (cut8_2_10_up r 6 h27)
    (cut8_10_z_up r 10 2 h30)

theorem seed29833 (r : Model) : Yes (asgn r) (seeds 29833) :=
  moveClause r 29833 (sparseMask 0x5502f903a704af072f0745090f09a909c709f90ab30af931133117314d31c731cb31df31e331f7322732ad3411362336253695) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7286 r) rfl
  let h7 := neg h (eq7230 r) rfl
  let h8 := neg h (eq7229 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6673 r) rfl
  let h16 := neg h (eq6671 r) rfl
  let h17 := neg h (eq6610 r) rfl
  let h18 := neg h (eq6583 r) rfl
  let h19 := neg h (eq6581 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq932 r) rfl
  let h23 := neg h (eq921 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq469 r) rfl
  sixTest r.q 1 3 6 2 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_9_us r 1 h16)
    (cut1_6_9_us r 3 h14)
    (cut1_2_9_6s r h8)
    (cut1_10_9_us r 2 h12)
    (cut1_9_z_10s r 9 h11)
    (cut3_1_z_9s r 1 h15)
    (cut3_6_z_us r 1 3 h22)
    (cut3_2_z_6s r 1 h18)
    (cut3_10_z_us r 1 2 h21)
    (cut3_9_z_10s r 1 h10)
    (cut6_1_z_9s r 3 h13)
    (cut6_3_z_us r 3 1 h24)
    (cut6_2_z_us r 3 6 h25)
    (cut6_10_z_us r 3 2 h20)
    (cut6_9_z_10s r 3 h9)
    (cut2_1_6_9s r h7)
    (cut2_3_6_us r 1 h19)
    (cut2_6_z_us r 6 3 h23)
    (cut2_10_6_us r 2 h17)
    (cut2_9_6_10s r h6)
    (cut10_1_z_up r 2 9)
    (cut10_3_z_up r 2 1)
    (cut10_6_z_up r 2 3)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_6_10_up r 3)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)

theorem seed29834 (r : Model) : Yes (asgn r) (seeds 29834) :=
  moveClause r 29834 (sparseMask 0x4b02c004af04d6050f05b105d80745075b078e087909a909c709d009f90af90b75318f319331a731ab31c332233241324332ab32c3340d3615361736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7333 r) rfl
  let h7 := neg h (eq7223 r) rfl
  let h8 := neg h (eq7222 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6669 r) rfl
  let h16 := neg h (eq6657 r) rfl
  let h17 := neg h (eq6655 r) rfl
  let h18 := neg h (eq6645 r) rfl
  let h19 := neg h (eq6643 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq943 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq601 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 6 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h19)
    (cut1_6_8_us r 3 h17)
    (cut1_4_8_6s r h8)
    (cut1_10_8_us r 4 h15)
    (cut1_8_z_10s r 8 h14)
    (cut3_1_z_8s r 1 h18)
    (cut3_6_z_us r 1 3 h23)
    (cut3_4_z_6s r 1 h13)
    (cut3_10_z_us r 1 4 h21)
    (cut3_8_z_10s r 1 h11)
    (cut6_1_z_8s r 3 h16)
    (cut6_3_z_us r 3 1 h25)
    (cut6_4_z_us r 3 6 h24)
    (cut6_10_z_us r 3 4 h20)
    (cut6_8_z_10s r 3 h9)
    (cut4_1_6_8s r h7)
    (cut4_3_6_us r 1 h12)
    (cut4_6_z_us r 6 3 h22)
    (cut4_10_6_us r 4 h10)
    (cut4_8_6_10s r h6)
    (cut10_1_z_up r 4 8)
    (cut10_3_z_up r 4 1)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h26)
    (cut8_3_10_up r 1 h27)
    (cut8_6_10_up r 3 h29)
    (cut8_4_10_up r 6 h28)
    (cut8_10_z_up r 10 4 h30)

theorem seed29835 (r : Model) : Yes (asgn r) (seeds 29835) :=
  moveClause r 29835 (sparseMask 0x37029902af049704af04c5051505c7066d069b06af06e7076f07810807081b082d083d09f90b030b4d30e33111311531213125312d32333255325732c532c732cb35d735ff3601) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7212 r) rfl
  let h7 := neg h (eq7211 r) rfl
  let h8 := neg h (eq7191 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq6590 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6582 r) rfl
  let h19 := neg h (eq6580 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1056 r) rfl
  let h22 := neg h (eq1048 r) rfl
  let h23 := neg h (eq1039 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq824 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq612 r) rfl
  let h32 := neg h (eq601 r) rfl
  let h33 := neg h (eq589 r) rfl
  let h34 := neg h (eq345 r) rfl
  let h35 := neg h (eq334 r) rfl
  sixTest r.q 1 3 7 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_6_us r 1 h19)
    (cut1_7_6_us r 3 h15)
    (cut1_4_6_7s r h7)
    (cut1_5_6_us r 4 h17)
    (cut1_6_z_5s r 6 h20)
    (cut3_1_z_6s r 1 h18)
    (cut3_7_z_us r 1 3 h24)
    (cut3_4_z_7s r 1 h13)
    (cut3_5_z_us r 1 4 h29)
    (cut3_6_z_5s r 1 h14)
    (cut7_1_z_us r 3 6 h34)
    (cut7_3_z_us r 3 1 h31)
    (cut7_4_z_us r 3 7 h30)
    (cut7_5_z_us r 3 4 h27)
    (cut7_6_z_us r 3 5 h25)
    (cut4_1_7_6s r h6)
    (cut4_3_7_us r 1 h12)
    (cut4_7_z_us r 7 3 h23)
    (cut4_5_7_us r 4 h11)
    (cut4_6_7_5s r h8)
    (cut5_1_z_6s r 4 h16)
    (cut5_3_z_us r 4 1 h33)
    (cut5_7_z_us r 4 3 h22)
    (cut5_4_z_7s r 4 h10)
    (cut5_6_z_us r 4 5 h26)
    (cut6_1_z_us r 5 6 h35)
    (cut6_3_z_us r 5 1 h32)
    (cut6_7_z_us r 5 3 h21)
    (cut6_4_z_7s r 5 h9)
    (cut6_5_z_us r 5 4 h28)

theorem seed29836 (r : Model) : Yes (asgn r) (seeds 29836) :=
  moveClause r 29836 (sparseMask 0x4b02c004c504d6051505c705d80807081b0848087908ec09a909cd09d009f90b030b75318f319331af31b331c332233255325732ab32d13717371937e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7453 r) rfl
  let h7 := neg h (eq7352 r) rfl
  let h8 := neg h (eq7351 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1029 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq612 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 7 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h18)
    (cut1_7_8_us r 3 h16)
    (cut1_4_8_7s r h8)
    (cut1_10_8_us r 4 h14)
    (cut1_8_z_10s r 8 h13)
    (cut3_1_z_8s r 1 h17)
    (cut3_7_z_us r 1 3 h22)
    (cut3_4_z_7s r 1 h12)
    (cut3_10_z_us r 1 4 h20)
    (cut3_8_z_10s r 1 h10)
    (cut7_1_z_8s r 3 h15)
    (cut7_3_z_us r 3 1 h24)
    (cut7_4_z_us r 3 7 h23)
    (cut7_10_z_us r 3 4 h19)
    (cut7_8_z_10p r 3 h29)
    (cut4_1_7_8s r h7)
    (cut4_3_7_us r 1 h11)
    (cut4_7_z_us r 7 3 h21)
    (cut4_10_7_us r 4 h9)
    (cut4_8_7_10s r h6)
    (cut10_1_z_up r 4 8)
    (cut10_3_z_up r 4 1)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h25)
    (cut8_3_10_up r 1 h26)
    (cut8_7_10_up r 3 h28)
    (cut8_4_10_up r 7 h27)
    (cut8_10_z_up r 10 4 h30)

theorem seed29837 (r : Model) : Yes (asgn r) (seeds 29837) :=
  moveClause r 29837 (sparseMask 0x51005501ab01c002c202d4049704d904ea066d06c106d0087d08b308d508f608fd0957096e09f90b0b0b813097309d30f330fb310131c731cb31d731db31ef3239338134d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7062 r) rfl
  let h7 := neg h (eq7061 r) rfl
  let h8 := neg h (eq6892 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6522 r) rfl
  let h19 := neg h (eq6519 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1088 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq589 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 8 0 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h14)
    (cut1_8_9_us r 3 h10)
    (cut1_0_9_8s r h6)
    (cut1_5_9_us r 0 h12)
    (cut1_9_z_5s r 9 h15)
    (cut3_1_z_9s r 1 h13)
    (cut3_8_z_us r 1 3 h22)
    (cut3_0_z_8s r 1 h18)
    (cut3_5_z_us r 1 0 h25)
    (cut3_9_z_5s r 1 h9)
    (cut8_1_z_9p r 3 h30)
    (cut8_3_z_us r 3 1 h26)
    (cut8_0_z_us r 3 8 h28)
    (cut8_5_z_us r 3 0 h24)
    (cut8_9_z_up r 3 5 h35)
    (cut0_1_8_9s r h7)
    (cut0_3_8_us r 1 h19)
    (cut0_8_z_us r 8 3 h23)
    (cut0_5_8_us r 0 h17)
    (cut0_9_8_5s r h8)
    (cut5_1_z_9s r 0 h11)
    (cut5_3_z_us r 0 1 h27)
    (cut5_8_z_us r 0 3 h21)
    (cut5_0_z_8s r 0 h16)
    (cut5_9_z_us r 0 5 h20)
    (cut9_1_z_up r 5 9 h31)
    (cut9_3_z_up r 5 1 h32)
    (cut9_8_z_up r 5 3 h34)
    (cut9_0_z_up r 5 8 h29)
    (cut9_5_z_up r 5 0 h33)

theorem seed29838 (r : Model) : Yes (asgn r) (seeds 29838) :=
  moveClause r 29838 (sparseMask 0x5502c2030503d104d908a108b3090f09a909d009f90ab30b0b3191319531c531c731cb31ef31f7322732ad37ff38013855) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7510 r) rfl
  let h7 := neg h (eq7468 r) rfl
  let h8 := neg h (eq7467 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6670 r) rfl
  let h16 := neg h (eq6646 r) rfl
  let h17 := neg h (eq6644 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1115 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 8 2 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_9_us r 1 h14)
    (cut1_8_9_us r 3 h12)
    (cut1_2_9_8s r h8)
    (cut1_10_9_us r 2 h11)
    (cut1_9_z_10s r 9 h10)
    (cut3_1_z_9s r 1 h13)
    (cut3_8_z_us r 1 3 h19)
    (cut3_2_z_8s r 1 h16)
    (cut3_10_z_us r 1 2 h18)
    (cut3_9_z_10s r 1 h9)
    (cut8_1_z_9p r 3 h23)
    (cut8_3_z_us r 3 1 h21)
    (cut8_2_z_us r 3 8 h22)
    (cut8_10_z_up r 3 2 h24)
    (cut8_9_z_10p r 3)
    (cut2_1_8_9s r h7)
    (cut2_3_8_us r 1 h17)
    (cut2_8_z_us r 8 3 h20)
    (cut2_10_8_us r 2 h15)
    (cut2_9_8_10s r h6)
    (cut10_1_z_up r 2 9)
    (cut10_3_z_up r 2 1)
    (cut10_8_z_up r 2 3)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_8_10_up r 3)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed29839 (r : Model) : Yes (asgn r) (seeds 29839) :=
  moveClause r 29839 (sparseMask 0x37029902c3049704af04d9051b05db066d069b06c106e7076f079108b308c508d508e309f90b0b0b4d30e3311131153121312531373233326b326d32d332d532d935df36153617) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7223 r) rfl
  let h7 := neg h (eq7222 r) rfl
  let h8 := neg h (eq7195 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq6590 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6582 r) rfl
  let h19 := neg h (eq6580 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq1132 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq970 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq824 r) rfl
  let h30 := neg h (eq751 r) rfl
  let h31 := neg h (eq622 r) rfl
  let h32 := neg h (eq601 r) rfl
  let h33 := neg h (eq589 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq334 r) rfl
  sixTest r.q 1 3 8 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_6_us r 1 h19)
    (cut1_8_6_us r 3 h15)
    (cut1_4_6_8s r h7)
    (cut1_5_6_us r 4 h17)
    (cut1_6_z_5s r 6 h20)
    (cut3_1_z_6s r 1 h18)
    (cut3_8_z_us r 1 3 h24)
    (cut3_4_z_8s r 1 h13)
    (cut3_5_z_us r 1 4 h29)
    (cut3_6_z_5s r 1 h14)
    (cut8_1_z_us r 3 6 h34)
    (cut8_3_z_us r 3 1 h31)
    (cut8_4_z_us r 3 8 h30)
    (cut8_5_z_us r 3 4 h27)
    (cut8_6_z_us r 3 5 h25)
    (cut4_1_8_6s r h6)
    (cut4_3_8_us r 1 h12)
    (cut4_8_z_us r 8 3 h23)
    (cut4_5_8_us r 4 h11)
    (cut4_6_8_5s r h8)
    (cut5_1_z_6s r 4 h16)
    (cut5_3_z_us r 4 1 h33)
    (cut5_8_z_us r 4 3 h22)
    (cut5_4_z_8s r 4 h10)
    (cut5_6_z_us r 4 5 h26)
    (cut6_1_z_us r 5 6 h35)
    (cut6_3_z_us r 5 1 h32)
    (cut6_8_z_us r 5 3 h21)
    (cut6_4_z_8s r 5 h9)
    (cut6_5_z_us r 5 4 h28)

theorem seed29840 (r : Model) : Yes (asgn r) (seeds 29840) :=
  moveClause r 29840 (sparseMask 0x4102af02c3049704c504d9051b05db066d06af06c107b1082d084b08b308c508d508ef09f90b0b0b4d30ed315131553161316531753235326b326d32d332d532dd35e137173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq7196 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6622 r) rfl
  let h17 := neg h (eq6620 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6562 r) rfl
  let h21 := neg h (eq1145 r) rfl
  let h22 := neg h (eq1132 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1063 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq824 r) rfl
  let h30 := neg h (eq751 r) rfl
  let h31 := neg h (eq622 r) rfl
  let h32 := neg h (eq612 r) rfl
  let h33 := neg h (eq589 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq345 r) rfl
  sixTest r.q 1 3 8 4 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_8_7_us r 3 h15)
    (cut1_4_7_8s r h7)
    (cut1_5_7_us r 4 h17)
    (cut1_7_z_5s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_8_z_us r 1 3 h24)
    (cut3_4_z_8s r 1 h13)
    (cut3_5_z_us r 1 4 h29)
    (cut3_7_z_5s r 1 h14)
    (cut8_1_z_us r 3 7 h34)
    (cut8_3_z_us r 3 1 h31)
    (cut8_4_z_us r 3 8 h30)
    (cut8_5_z_us r 3 4 h27)
    (cut8_7_z_us r 3 5 h25)
    (cut4_1_8_7s r h6)
    (cut4_3_8_us r 1 h12)
    (cut4_8_z_us r 8 3 h23)
    (cut4_5_8_us r 4 h11)
    (cut4_7_8_5s r h8)
    (cut5_1_z_7s r 4 h16)
    (cut5_3_z_us r 4 1 h33)
    (cut5_8_z_us r 4 3 h22)
    (cut5_4_z_8s r 4 h10)
    (cut5_7_z_us r 4 5 h26)
    (cut7_1_z_us r 5 7 h35)
    (cut7_3_z_us r 5 1 h32)
    (cut7_8_z_us r 5 3 h21)
    (cut7_4_z_8s r 5 h9)
    (cut7_5_z_us r 5 4 h28)

theorem seed29841 (r : Model) : Yes (asgn r) (seeds 29841) :=
  moveClause r 29841 (sparseMask 0x5502c202d4049704d904ea051b05db05ec066d06c106d008b308c508d508f608fd0957096e09f90b0b0b4d310131c731cb31d731db31ef3239326b326d32d332d535e338073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq7197 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6681 r) rfl
  let h16 := neg h (eq6679 r) rfl
  let h17 := neg h (eq6673 r) rfl
  let h18 := neg h (eq6671 r) rfl
  let h19 := neg h (eq6572 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq589 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 8 4 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h18)
    (cut1_8_9_us r 3 h14)
    (cut1_4_9_8s r h7)
    (cut1_5_9_us r 4 h16)
    (cut1_9_z_5s r 9 h19)
    (cut3_1_z_9s r 1 h17)
    (cut3_8_z_us r 1 3 h23)
    (cut3_4_z_8s r 1 h12)
    (cut3_5_z_us r 1 4 h25)
    (cut3_9_z_5s r 1 h13)
    (cut8_1_z_9p r 3 h29)
    (cut8_3_z_us r 3 1 h27)
    (cut8_4_z_us r 3 8 h26)
    (cut8_5_z_us r 3 4 h24)
    (cut8_9_z_up r 3 5 h35)
    (cut4_1_8_9s r h6)
    (cut4_3_8_us r 1 h11)
    (cut4_8_z_us r 8 3 h22)
    (cut4_5_8_us r 4 h10)
    (cut4_9_8_5s r h8)
    (cut5_1_z_9s r 4 h15)
    (cut5_3_z_us r 4 1 h28)
    (cut5_8_z_us r 4 3 h21)
    (cut5_4_z_8s r 4 h9)
    (cut5_9_z_us r 4 5 h20)
    (cut9_1_z_up r 5 9 h30)
    (cut9_3_z_up r 5 1 h31)
    (cut9_8_z_up r 5 3 h34)
    (cut9_4_z_up r 5 8 h32)
    (cut9_5_z_up r 5 4 h33)

theorem seed29842 (r : Model) : Yes (asgn r) (seeds 29842) :=
  moveClause r 29842 (sparseMask 0x4102af02c304af04c504d9051b05db07450781079107b5083d084b08b308c508e308ef09f90b0b0b59312d315131553169316d31753249326b326d32d732d932dd36dd37173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq7322 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6594 r) rfl
  let h21 := neg h (eq1145 r) rfl
  let h22 := neg h (eq1139 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1063 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq932 r) rfl
  let h30 := neg h (eq751 r) rfl
  let h31 := neg h (eq622 r) rfl
  let h32 := neg h (eq612 r) rfl
  let h33 := neg h (eq601 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq345 r) rfl
  sixTest r.q 1 3 8 4 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_8_7_us r 3 h15)
    (cut1_4_7_8s r h7)
    (cut1_6_7_us r 4 h17)
    (cut1_7_z_6s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_8_z_us r 1 3 h24)
    (cut3_4_z_8s r 1 h13)
    (cut3_6_z_us r 1 4 h29)
    (cut3_7_z_6s r 1 h14)
    (cut8_1_z_us r 3 7 h34)
    (cut8_3_z_us r 3 1 h31)
    (cut8_4_z_us r 3 8 h30)
    (cut8_6_z_us r 3 4 h27)
    (cut8_7_z_us r 3 6 h25)
    (cut4_1_8_7s r h6)
    (cut4_3_8_us r 1 h12)
    (cut4_8_z_us r 8 3 h23)
    (cut4_6_8_us r 4 h11)
    (cut4_7_8_6s r h8)
    (cut6_1_z_7s r 4 h16)
    (cut6_3_z_us r 4 1 h33)
    (cut6_8_z_us r 4 3 h22)
    (cut6_4_z_8s r 4 h10)
    (cut6_7_z_us r 4 6 h26)
    (cut7_1_z_us r 6 7 h35)
    (cut7_3_z_us r 6 1 h32)
    (cut7_8_z_us r 6 3 h21)
    (cut7_4_z_8s r 6 h9)
    (cut7_6_z_us r 6 4 h28)

theorem seed29843 (r : Model) : Yes (asgn r) (seeds 29843) :=
  moveClause r 29843 (sparseMask 0x5502c204d9051b05db08b308c5090f09a909d009f90b0b0b7531c731cb31ef31f73227326b326d32ad32e138073809388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7538 r) rfl
  let h7 := neg h (eq7472 r) rfl
  let h8 := neg h (eq7471 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6719 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6673 r) rfl
  let h17 := neg h (eq6671 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 8 4 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_9_us r 1 h17)
    (cut1_8_9_us r 3 h15)
    (cut1_4_9_8s r h8)
    (cut1_10_9_us r 4 h14)
    (cut1_9_z_10s r 9 h13)
    (cut3_1_z_9s r 1 h16)
    (cut3_8_z_us r 1 3 h20)
    (cut3_4_z_8s r 1 h12)
    (cut3_10_z_us r 1 4 h18)
    (cut3_9_z_10s r 1 h10)
    (cut8_1_z_9p r 3 h23)
    (cut8_3_z_us r 3 1 h22)
    (cut8_4_z_us r 3 8 h21)
    (cut8_10_z_up r 3 4 h24)
    (cut8_9_z_10p r 3)
    (cut4_1_8_9s r h7)
    (cut4_3_8_us r 1 h11)
    (cut4_8_z_us r 8 3 h19)
    (cut4_10_8_us r 4 h9)
    (cut4_9_8_10s r h6)
    (cut10_1_z_up r 4 9)
    (cut10_3_z_up r 4 1)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_8_10_up r 3)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed29844 (r : Model) : Yes (asgn r) (seeds 29844) :=
  moveClause r 29844 (sparseMask 0x5b005f01aa01c002c004d904ea08b308f60913093d096e097d09d009f90b110c4d30a330a931b731c331fb31ff32233227327d348934db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq7024 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6528 r) rfl
  let h17 := neg h (eq6525 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq1163 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := pos h (eq214 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq353 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 9 0 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_9_10_us r 3 h10)
    (cut1_0_10_9s r h6)
    (cut1_8_10_us r 0 h11)
    (cut1_10_z_8s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_9_z_us r 1 3 h18)
    (cut3_0_z_9s r 1 h16)
    (cut3_8_z_us r 1 0 h20)
    (cut3_10_z_8s r 1 h9)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h25)
    (cut9_0_z_up r 3 9 h23)
    (cut9_8_z_up r 3 0 h26)
    (cut9_10_z_up r 3 8)
    (cut0_1_9_10s r h7)
    (cut0_3_9_us r 1 h17)
    (cut0_9_z_us r 9 3 h19)
    (cut0_8_9_us r 0 h15)
    (cut0_10_9_8s r h8)
    (cut8_1_z_10p r 0 h24)
    (cut8_3_z_us r 0 1 h21)
    (cut8_9_z_up r 0 3 h27)
    (cut8_0_z_9p r 0 h22)
    (cut8_10_z_up r 0 8 h28)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_9_z_up r 8 3)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)

theorem seed29845 (r : Model) : Yes (asgn r) (seeds 29845) :=
  moveClause r 29845 (sparseMask 0x37029902d4049704af04ea052105ec066d069b06d006e7076f079e093d094b0957096109f90b110b4d30e33111311531213125314132333283328532e332e532e935e7362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7234 r) rfl
  let h7 := neg h (eq7233 r) rfl
  let h8 := neg h (eq7199 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6590 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6582 r) rfl
  let h19 := neg h (eq6580 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq953 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq601 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq334 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 1 3 9 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_6_us r 1 h19)
    (cut1_9_6_us r 3 h15)
    (cut1_4_6_9s r h7)
    (cut1_5_6_us r 4 h17)
    (cut1_6_z_5s r 6 h20)
    (cut3_1_z_6s r 1 h18)
    (cut3_9_z_us r 1 3 h24)
    (cut3_4_z_9s r 1 h13)
    (cut3_5_z_us r 1 4 h27)
    (cut3_6_z_5s r 1 h14)
    (cut9_1_z_up r 3 6 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_4_z_up r 3 9 h33)
    (cut9_5_z_up r 3 4 h34)
    (cut9_6_z_up r 3 5 h35)
    (cut4_1_9_6s r h6)
    (cut4_3_9_us r 1 h12)
    (cut4_9_z_us r 9 3 h23)
    (cut4_5_9_us r 4 h11)
    (cut4_6_9_5s r h8)
    (cut5_1_z_6s r 4 h16)
    (cut5_3_z_us r 4 1 h29)
    (cut5_9_z_us r 4 3 h22)
    (cut5_4_z_9s r 4 h10)
    (cut5_6_z_us r 4 5 h25)
    (cut6_1_z_us r 5 6 h30)
    (cut6_3_z_us r 5 1 h28)
    (cut6_9_z_us r 5 3 h21)
    (cut6_4_z_9s r 5 h9)
    (cut6_5_z_us r 5 4 h26)

theorem seed29846 (r : Model) : Yes (asgn r) (seeds 29846) :=
  moveClause r 29846 (sparseMask 0x4102af02d4049704c504ea052105ec066d06af06d007b1082d0856093d094b0957096909f90b110b4d30ed3151315531613165317f32353283328532e332e532ed35e9372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq7200 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6622 r) rfl
  let h17 := neg h (eq6620 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6562 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1048 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 1 3 9 4 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_9_7_us r 3 h15)
    (cut1_4_7_9s r h7)
    (cut1_5_7_us r 4 h17)
    (cut1_7_z_5s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_9_z_us r 1 3 h24)
    (cut3_4_z_9s r 1 h13)
    (cut3_5_z_us r 1 4 h27)
    (cut3_7_z_5s r 1 h14)
    (cut9_1_z_up r 3 7 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_4_z_up r 3 9 h33)
    (cut9_5_z_up r 3 4 h34)
    (cut9_7_z_up r 3 5 h35)
    (cut4_1_9_7s r h6)
    (cut4_3_9_us r 1 h12)
    (cut4_9_z_us r 9 3 h23)
    (cut4_5_9_us r 4 h11)
    (cut4_7_9_5s r h8)
    (cut5_1_z_7s r 4 h16)
    (cut5_3_z_us r 4 1 h29)
    (cut5_9_z_us r 4 3 h22)
    (cut5_4_z_9s r 4 h10)
    (cut5_7_z_us r 4 5 h25)
    (cut7_1_z_us r 5 7 h30)
    (cut7_3_z_us r 5 1 h28)
    (cut7_9_z_us r 5 3 h21)
    (cut7_4_z_9s r 5 h9)
    (cut7_5_z_us r 5 4 h26)

theorem seed29847 (r : Model) : Yes (asgn r) (seeds 29847) :=
  moveClause r 29847 (sparseMask 0x5f049704ea052105ec066d06d0093d094b0957097109bf09f90b110b4d310b31fb31ff320b320f3227323b3283328532e332e535ed38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7552 r) rfl
  let h7 := neg h (eq7551 r) rfl
  let h8 := neg h (eq7202 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq6707 r) rfl
  let h16 := neg h (eq6705 r) rfl
  let h17 := neg h (eq6699 r) rfl
  let h18 := neg h (eq6697 r) rfl
  let h19 := neg h (eq6577 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq824 r) rfl
  let h25 := neg h (eq589 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 3 9 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_10_us r 1 h18)
    (cut1_9_10_us r 3 h14)
    (cut1_4_10_9s r h7)
    (cut1_5_10_us r 4 h16)
    (cut1_10_z_5s r 10 h19)
    (cut3_1_z_10s r 1 h17)
    (cut3_9_z_us r 1 3 h23)
    (cut3_4_z_9s r 1 h12)
    (cut3_5_z_us r 1 4 h24)
    (cut3_10_z_5s r 1 h13)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h26)
    (cut9_4_z_up r 3 9 h27)
    (cut9_5_z_up r 3 4 h28)
    (cut9_10_z_up r 3 5)
    (cut4_1_9_10s r h6)
    (cut4_3_9_us r 1 h11)
    (cut4_9_z_us r 9 3 h22)
    (cut4_5_9_us r 4 h10)
    (cut4_10_9_5s r h8)
    (cut5_1_z_10s r 4 h15)
    (cut5_3_z_us r 4 1 h25)
    (cut5_9_z_us r 4 3 h21)
    (cut5_4_z_9s r 4 h9)
    (cut5_10_z_us r 4 5 h20)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_9_z_up r 5 3)
    (cut10_4_z_up r 5 9)
    (cut10_5_z_up r 5 4)

theorem seed29848 (r : Model) : Yes (asgn r) (seeds 29848) :=
  moveClause r 29848 (sparseMask 0x4102af02d404af04c504ea052105ec07450781079e07b5083d0856093d094b0961096909f90b110b59312d315131553169316d317f32493283328532e732e932ed36e7372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq7327 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6594 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1202 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1056 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq932 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 1 3 9 4 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_9_7_us r 3 h15)
    (cut1_4_7_9s r h7)
    (cut1_6_7_us r 4 h17)
    (cut1_7_z_6s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_9_z_us r 1 3 h24)
    (cut3_4_z_9s r 1 h13)
    (cut3_6_z_us r 1 4 h27)
    (cut3_7_z_6s r 1 h14)
    (cut9_1_z_up r 3 7 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_4_z_up r 3 9 h33)
    (cut9_6_z_up r 3 4 h34)
    (cut9_7_z_up r 3 6 h35)
    (cut4_1_9_7s r h6)
    (cut4_3_9_us r 1 h12)
    (cut4_9_z_us r 9 3 h23)
    (cut4_6_9_us r 4 h11)
    (cut4_7_9_6s r h8)
    (cut6_1_z_7s r 4 h16)
    (cut6_3_z_us r 4 1 h29)
    (cut6_9_z_us r 4 3 h22)
    (cut6_4_z_9s r 4 h10)
    (cut6_7_z_us r 4 6 h25)
    (cut7_1_z_us r 6 7 h30)
    (cut7_3_z_us r 6 1 h28)
    (cut7_9_z_us r 6 3 h21)
    (cut7_4_z_9s r 6 h9)
    (cut7_6_z_us r 6 4 h26)

theorem seed29849 (r : Model) : Yes (asgn r) (seeds 29849) :=
  moveClause r 29849 (sparseMask 0x4b02c302d404af04d904ea052105da05ec07450791079e086908e308f6093d094b0961096e09f90b110b593137318f319331a731ab31bb324b3283328532e732e936e938073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq7328 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6657 r) rfl
  let h16 := neg h (eq6655 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq6599 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq1191 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 9 4 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h18)
    (cut1_9_8_us r 3 h14)
    (cut1_4_8_9s r h7)
    (cut1_6_8_us r 4 h16)
    (cut1_8_z_6s r 8 h19)
    (cut3_1_z_8s r 1 h17)
    (cut3_9_z_us r 1 3 h22)
    (cut3_4_z_9s r 1 h12)
    (cut3_6_z_us r 1 4 h25)
    (cut3_8_z_6s r 1 h13)
    (cut9_1_z_up r 3 8 h29)
    (cut9_3_z_up r 3 1 h30)
    (cut9_4_z_up r 3 9 h32)
    (cut9_6_z_up r 3 4 h33)
    (cut9_8_z_up r 3 6 h34)
    (cut4_1_9_8s r h6)
    (cut4_3_9_us r 1 h11)
    (cut4_9_z_us r 9 3 h21)
    (cut4_6_9_us r 4 h10)
    (cut4_8_9_6s r h8)
    (cut6_1_z_8s r 4 h15)
    (cut6_3_z_us r 4 1 h27)
    (cut6_9_z_us r 4 3 h20)
    (cut6_4_z_9s r 4 h9)
    (cut6_8_z_us r 4 6 h23)
    (cut8_1_z_us r 6 8 h28)
    (cut8_3_z_us r 6 1 h26)
    (cut8_9_z_up r 6 3 h35)
    (cut8_4_z_9p r 6 h31)
    (cut8_6_z_us r 6 4 h24)

theorem seed29850 (r : Model) : Yes (asgn r) (seeds 29850) :=
  moveClause r 29850 (sparseMask 0x4b02c302d404c504d904ea052105da05ec0807084b0856086d08ef08f6093d094b0969096e09f90b110b633175318f319331af31b331bb32613283328532eb32ed37d738073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq7447 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq6630 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := neg h (eq1191 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 9 4 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h18)
    (cut1_9_8_us r 3 h14)
    (cut1_4_8_9s r h7)
    (cut1_7_8_us r 4 h16)
    (cut1_8_z_7s r 8 h19)
    (cut3_1_z_8s r 1 h17)
    (cut3_9_z_us r 1 3 h22)
    (cut3_4_z_9s r 1 h12)
    (cut3_7_z_us r 1 4 h25)
    (cut3_8_z_7s r 1 h13)
    (cut9_1_z_up r 3 8 h29)
    (cut9_3_z_up r 3 1 h30)
    (cut9_4_z_up r 3 9 h32)
    (cut9_7_z_up r 3 4 h33)
    (cut9_8_z_up r 3 7 h34)
    (cut4_1_9_8s r h6)
    (cut4_3_9_us r 1 h11)
    (cut4_9_z_us r 9 3 h21)
    (cut4_7_9_us r 4 h10)
    (cut4_8_9_7s r h8)
    (cut7_1_z_8s r 4 h15)
    (cut7_3_z_us r 4 1 h27)
    (cut7_9_z_us r 4 3 h20)
    (cut7_4_z_9s r 4 h9)
    (cut7_8_z_us r 4 7 h23)
    (cut8_1_z_us r 7 8 h28)
    (cut8_3_z_us r 7 1 h26)
    (cut8_9_z_up r 7 3 h35)
    (cut8_4_z_9p r 7 h31)
    (cut8_7_z_us r 7 4 h24)

theorem seed29851 (r : Model) : Yes (asgn r) (seeds 29851) :=
  moveClause r 29851 (sparseMask 0x3702d404ea052105ec06ff093d094b09a909c709f90b110b75311131153141314b321332173283328532a332a532f13411362b362d38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7234 r) rfl
  let h9 := neg h (eq7233 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6766 r) rfl
  let h15 := neg h (eq6765 r) rfl
  let h16 := neg h (eq6711 r) rfl
  let h17 := neg h (eq6709 r) rfl
  let h18 := neg h (eq6609 r) rfl
  let h19 := neg h (eq6604 r) rfl
  let h20 := neg h (eq6582 r) rfl
  let h21 := neg h (eq6580 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 1 3 9 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_6_us r 1 h21)
    (cut1_9_6_us r 3 h19)
    (cut1_4_6_9s r h9)
    (cut1_10_6_us r 4 h18)
    (cut1_6_z_10s r 6 h17)
    (cut3_1_z_6s r 1 h20)
    (cut3_9_z_us r 1 3 h25)
    (cut3_4_z_9s r 1 h15)
    (cut3_10_z_us r 1 4 h23)
    (cut3_6_z_10s r 1 h13)
    (cut9_1_z_up r 3 6 h26)
    (cut9_3_z_up r 3 1 h27)
    (cut9_4_z_up r 3 9 h28)
    (cut9_10_z_up r 3 4)
    (cut9_6_z_10p r 3)
    (cut4_1_9_6s r h8)
    (cut4_3_9_us r 1 h14)
    (cut4_9_z_us r 9 3 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_6_9_10s r h7)
    (cut10_1_z_up r 4 6)
    (cut10_3_z_up r 4 1)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_1_10_us r 6 h16)
    (cut6_3_10_us r 1 h12)
    (cut6_9_10_us r 3 h10)
    (cut6_4_10_9s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed29852 (r : Model) : Yes (asgn r) (seeds 29852) :=
  moveClause r 29852 (sparseMask 0x4102d404ea052105c205ec07c7093d094b096609a909cd09f90b110b7531513155317f3189321b321f3283328532a732a932f1372f373138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7364 r) rfl
  let h8 := neg h (eq7363 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6640 r) rfl
  let h17 := neg h (eq6635 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 1 3 9 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_9_7_us r 3 h17)
    (cut1_4_7_9s r h8)
    (cut1_10_7_us r 4 h16)
    (cut1_7_z_10s r 7 h15)
    (cut3_1_z_7s r 1 h18)
    (cut3_9_z_us r 1 3 h23)
    (cut3_4_z_9s r 1 h13)
    (cut3_10_z_us r 1 4 h21)
    (cut3_7_z_10s r 1 h11)
    (cut9_1_z_up r 3 7 h24)
    (cut9_3_z_up r 3 1 h25)
    (cut9_4_z_up r 3 9 h27)
    (cut9_10_z_up r 3 4)
    (cut9_7_z_10p r 3)
    (cut4_1_9_7s r h7)
    (cut4_3_9_us r 1 h12)
    (cut4_9_z_us r 9 3 h22)
    (cut4_10_9_us r 4 h9)
    (cut4_7_9_10s r h6)
    (cut10_1_z_up r 4 7)
    (cut10_3_z_up r 4 1)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_1_10_us r 7 h14)
    (cut7_3_10_us r 1 h10)
    (cut7_9_10_up r 3 h28)
    (cut7_4_10_9p r h26)
    (cut7_10_z_us r 10 4 h20)

theorem seed29853 (r : Model) : Yes (asgn r) (seeds 29853) :=
  moveClause r 29853 (sparseMask 0x4b02c002d404d604ea052105ec0879093d094b09a909d009f90b110b75318f319331bb31c332233283328532ab32f13807380938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7472 r) rfl
  let h8 := neg h (eq7471 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6665 r) rfl
  let h16 := neg h (eq6645 r) rfl
  let h17 := neg h (eq6643 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1191 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 9 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h17)
    (cut1_9_8_us r 3 h15)
    (cut1_4_8_9s r h8)
    (cut1_10_8_us r 4 h14)
    (cut1_8_z_10s r 8 h13)
    (cut3_1_z_8s r 1 h16)
    (cut3_9_z_us r 1 3 h20)
    (cut3_4_z_9s r 1 h12)
    (cut3_10_z_us r 1 4 h18)
    (cut3_8_z_10s r 1 h10)
    (cut9_1_z_up r 3 8 h22)
    (cut9_3_z_up r 3 1 h24)
    (cut9_4_z_up r 3 9 h25)
    (cut9_10_z_up r 3 4)
    (cut9_8_z_10p r 3)
    (cut4_1_9_8s r h7)
    (cut4_3_9_us r 1 h11)
    (cut4_9_z_us r 9 3 h19)
    (cut4_10_9_us r 4 h9)
    (cut4_8_9_10s r h6)
    (cut10_1_z_up r 4 8)
    (cut10_3_z_up r 4 1)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h21)
    (cut8_3_10_up r 1 h23)
    (cut8_9_10_up r 3)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h26)

theorem seed29854 (r : Model) : Yes (asgn r) (seeds 29854) :=
  moveClause r 29854 (sparseMask 0x370299049704af0527066d069b06e7076f09a909b509bf09c709f90b150b4d30e33111311531213125314b3233329b329d32f332f532f935ef36413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7245 r) rfl
  let h7 := neg h (eq7244 r) rfl
  let h8 := neg h (eq7203 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6590 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6582 r) rfl
  let h19 := neg h (eq6580 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1238 r) rfl
  let h25 := neg h (eq953 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq601 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq334 r) rfl
  sixTest r.q 1 3 10 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_6_us r 1 h19)
    (cut1_10_6_us r 3 h15)
    (cut1_4_6_10s r h7)
    (cut1_5_6_us r 4 h17)
    (cut1_6_z_5s r 6 h20)
    (cut3_1_z_6s r 1 h18)
    (cut3_10_z_us r 1 3 h24)
    (cut3_4_z_10s r 1 h13)
    (cut3_5_z_us r 1 4 h27)
    (cut3_6_z_5s r 1 h14)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut10_6_z_up r 3 5)
    (cut4_1_10_6s r h6)
    (cut4_3_10_us r 1 h12)
    (cut4_10_z_us r 10 3 h23)
    (cut4_5_10_us r 4 h11)
    (cut4_6_10_5s r h8)
    (cut5_1_z_6s r 4 h16)
    (cut5_3_z_us r 4 1 h29)
    (cut5_10_z_us r 4 3 h22)
    (cut5_4_z_10s r 4 h10)
    (cut5_6_z_us r 4 5 h25)
    (cut6_1_z_us r 5 6 h30)
    (cut6_3_z_us r 5 1 h28)
    (cut6_10_z_us r 5 3 h21)
    (cut6_4_z_10s r 5 h9)
    (cut6_5_z_us r 5 4 h26)

theorem seed29855 (r : Model) : Yes (asgn r) (seeds 29855) :=
  moveClause r 29855 (sparseMask 0x4102af049704c50527066d06af07b1082d09a909b509bf09cd09f90b150b4d30ed315131553161316531893235329b329d32f332f532fd35f137473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq7204 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6622 r) rfl
  let h17 := neg h (eq6620 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6562 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1238 r) rfl
  let h25 := neg h (eq1048 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 1 3 10 4 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_10_7_us r 3 h15)
    (cut1_4_7_10s r h7)
    (cut1_5_7_us r 4 h17)
    (cut1_7_z_5s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_10_z_us r 1 3 h24)
    (cut3_4_z_10s r 1 h13)
    (cut3_5_z_us r 1 4 h27)
    (cut3_7_z_5s r 1 h14)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut10_7_z_up r 3 5)
    (cut4_1_10_7s r h6)
    (cut4_3_10_us r 1 h12)
    (cut4_10_z_us r 10 3 h23)
    (cut4_5_10_us r 4 h11)
    (cut4_7_10_5s r h8)
    (cut5_1_z_7s r 4 h16)
    (cut5_3_z_us r 4 1 h29)
    (cut5_10_z_us r 4 3 h22)
    (cut5_4_z_10s r 4 h10)
    (cut5_7_z_us r 4 5 h25)
    (cut7_1_z_us r 5 7 h30)
    (cut7_3_z_us r 5 1 h28)
    (cut7_10_z_us r 5 3 h21)
    (cut7_4_z_10s r 5 h9)
    (cut7_5_z_us r 5 4 h26)

theorem seed29856 (r : Model) : Yes (asgn r) (seeds 29856) :=
  moveClause r 29856 (sparseMask 0x4102af04af04c505270745078107b5083d09a909b509c709cd09f90b150b59312d315131553169316d31893249329b329d32f732f932fd36f137473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq7332 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq6594 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1238 r) rfl
  let h25 := neg h (eq1056 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq932 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 1 3 10 4 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_10_7_us r 3 h15)
    (cut1_4_7_10s r h7)
    (cut1_6_7_us r 4 h17)
    (cut1_7_z_6s r 7 h20)
    (cut3_1_z_7s r 1 h18)
    (cut3_10_z_us r 1 3 h24)
    (cut3_4_z_10s r 1 h13)
    (cut3_6_z_us r 1 4 h27)
    (cut3_7_z_6s r 1 h14)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_7_z_up r 3 6)
    (cut4_1_10_7s r h6)
    (cut4_3_10_us r 1 h12)
    (cut4_10_z_us r 10 3 h23)
    (cut4_6_10_us r 4 h11)
    (cut4_7_10_6s r h8)
    (cut6_1_z_7s r 4 h16)
    (cut6_3_z_us r 4 1 h29)
    (cut6_10_z_us r 4 3 h22)
    (cut6_4_z_10s r 4 h10)
    (cut6_7_z_us r 4 6 h25)
    (cut7_1_z_us r 6 7 h30)
    (cut7_3_z_us r 6 1 h28)
    (cut7_10_z_us r 6 3 h21)
    (cut7_4_z_10s r 6 h9)
    (cut7_6_z_us r 6 4 h26)

theorem seed29857 (r : Model) : Yes (asgn r) (seeds 29857) :=
  moveClause r 29857 (sparseMask 0x4b02c304af04d9052705d807450791086908e309a909b509c709d009f90b150b593137318f319331a731ab31c3324b329b329d32f732f936f3381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq7333 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6657 r) rfl
  let h16 := neg h (eq6655 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq6599 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 10 4 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h18)
    (cut1_10_8_us r 3 h14)
    (cut1_4_8_10s r h7)
    (cut1_6_8_us r 4 h16)
    (cut1_8_z_6s r 8 h19)
    (cut3_1_z_8s r 1 h17)
    (cut3_10_z_us r 1 3 h22)
    (cut3_4_z_10s r 1 h12)
    (cut3_6_z_us r 1 4 h25)
    (cut3_8_z_6s r 1 h13)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_8_z_up r 3 6)
    (cut4_1_10_8s r h6)
    (cut4_3_10_us r 1 h11)
    (cut4_10_z_us r 10 3 h21)
    (cut4_6_10_us r 4 h10)
    (cut4_8_10_6s r h8)
    (cut6_1_z_8s r 4 h15)
    (cut6_3_z_us r 4 1 h27)
    (cut6_10_z_us r 4 3 h20)
    (cut6_4_z_10s r 4 h9)
    (cut6_8_z_us r 4 6 h23)
    (cut8_1_z_us r 6 8 h28)
    (cut8_3_z_us r 6 1 h26)
    (cut8_10_z_up r 6 3 h30)
    (cut8_4_z_10p r 6 h29)
    (cut8_6_z_us r 6 4 h24)

theorem seed29858 (r : Model) : Yes (asgn r) (seeds 29858) :=
  moveClause r 29858 (sparseMask 0x4b02c304c504d9052705d80807084b086d08ef09a909b509cd09d009f90b150b633175318f319331af31b331c33261329b329d32fb32fd37e3381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7484 r) rfl
  let h7 := neg h (eq7483 r) rfl
  let h8 := neg h (eq7453 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq6630 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 10 4 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_8_us r 1 h18)
    (cut1_10_8_us r 3 h14)
    (cut1_4_8_10s r h7)
    (cut1_7_8_us r 4 h16)
    (cut1_8_z_7s r 8 h19)
    (cut3_1_z_8s r 1 h17)
    (cut3_10_z_us r 1 3 h22)
    (cut3_4_z_10s r 1 h12)
    (cut3_7_z_us r 1 4 h25)
    (cut3_8_z_7s r 1 h13)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_8_z_up r 3 7)
    (cut4_1_10_8s r h6)
    (cut4_3_10_us r 1 h11)
    (cut4_10_z_us r 10 3 h21)
    (cut4_7_10_us r 4 h10)
    (cut4_8_10_7s r h8)
    (cut7_1_z_8s r 4 h15)
    (cut7_3_z_us r 4 1 h27)
    (cut7_10_z_us r 4 3 h20)
    (cut7_4_z_10s r 4 h9)
    (cut7_8_z_us r 4 7 h23)
    (cut8_1_z_us r 7 8 h28)
    (cut8_3_z_us r 7 1 h26)
    (cut8_10_z_up r 7 3 h30)
    (cut8_4_z_10p r 7 h29)
    (cut8_7_z_us r 7 4 h24)

theorem seed29859 (r : Model) : Yes (asgn r) (seeds 29859) :=
  moveClause r 29859 (sparseMask 0x5502d404c504ea0527080708560905096909a909b509cd09f90b150b63317f31c731cb31e731eb31f73263329b329d32fb32fd37e538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7552 r) rfl
  let h7 := neg h (eq7551 r) rfl
  let h8 := neg h (eq7454 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6689 r) rfl
  let h16 := neg h (eq6687 r) rfl
  let h17 := neg h (eq6673 r) rfl
  let h18 := neg h (eq6671 r) rfl
  let h19 := neg h (eq6635 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq612 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 1 3 10 4 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h18)
    (cut1_10_9_us r 3 h14)
    (cut1_4_9_10s r h7)
    (cut1_7_9_us r 4 h16)
    (cut1_9_z_7s r 9 h19)
    (cut3_1_z_9s r 1 h17)
    (cut3_10_z_us r 1 3 h22)
    (cut3_4_z_10s r 1 h12)
    (cut3_7_z_us r 1 4 h24)
    (cut3_9_z_7s r 1 h13)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_9_z_up r 3 7)
    (cut4_1_10_9s r h6)
    (cut4_3_10_us r 1 h11)
    (cut4_10_z_us r 10 3 h21)
    (cut4_7_10_us r 4 h10)
    (cut4_9_10_7s r h8)
    (cut7_1_z_9s r 4 h15)
    (cut7_3_z_us r 4 1 h25)
    (cut7_10_z_us r 4 3 h20)
    (cut7_4_z_10s r 4 h9)
    (cut7_9_z_us r 4 7 h23)
    (cut9_1_z_up r 7 9 h26)
    (cut9_3_z_up r 7 1 h27)
    (cut9_10_z_up r 7 3)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h28)

theorem seed29860 (r : Model) : Yes (asgn r) (seeds 29860) :=
  moveClause r 29860 (sparseMask 0x5502c202d404d904ea052705d808b308f60909096e09a909b509d009f90b150b6b31bb31c731cb31ef31f7327b329b329d32ff388d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7552 r) rfl
  let h7 := neg h (eq7551 r) rfl
  let h8 := neg h (eq7538 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6673 r) rfl
  let h16 := neg h (eq6671 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := pos h (eq354 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 1 3 10 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_3_9_us r 1 h16)
    (cut1_10_9_us r 3 h13)
    (cut1_4_9_10s r h7)
    (cut1_8_9_us r 4 h14)
    (cut1_9_z_8s r 9 h17)
    (cut3_1_z_9s r 1 h15)
    (cut3_10_z_us r 1 3 h19)
    (cut3_4_z_10s r 1 h11)
    (cut3_8_z_us r 1 4 h20)
    (cut3_9_z_8s r 1 h12)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_9_z_up r 3 8)
    (cut4_1_10_9s r h6)
    (cut4_3_10_us r 1 h10)
    (cut4_10_z_us r 10 3 h18)
    (cut4_8_10_us r 4 h9)
    (cut4_9_10_8s r h8)
    (cut8_1_z_9p r 4 h22)
    (cut8_3_z_us r 4 1 h21)
    (cut8_10_z_up r 4 3 h28)
    (cut8_4_z_10p r 4 h25)
    (cut8_9_z_up r 4 8 h27)
    (cut9_1_z_up r 8 9 h23)
    (cut9_3_z_up r 8 1 h24)
    (cut9_10_z_up r 8 3)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h26)

theorem seed29861 (r : Model) : Yes (asgn r) (seeds 29861) :=
  moveClause r 29861 (sparseMask 0x4102d404ea052705c207c10856093d096909a909b509ca09f90b150b7131513155317f318931e731eb328f3291329b329d33013747374938e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7376 r) rfl
  let h8 := neg h (eq7375 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq6640 r) rfl
  let h17 := neg h (eq6635 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 1 3 10 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_7_us r 1 h19)
    (cut1_10_7_us r 3 h16)
    (cut1_4_7_10s r h8)
    (cut1_9_7_us r 4 h17)
    (cut1_7_z_9s r 7 h15)
    (cut3_1_z_7s r 1 h18)
    (cut3_10_z_us r 1 3 h21)
    (cut3_4_z_10s r 1 h11)
    (cut3_9_z_us r 1 4 h23)
    (cut3_7_z_9s r 1 h13)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_7_z_up r 3 9)
    (cut4_1_10_7s r h7)
    (cut4_3_10_us r 1 h10)
    (cut4_10_z_us r 10 3 h20)
    (cut4_9_10_us r 4 h9)
    (cut4_7_10_9s r h6)
    (cut9_1_z_up r 4 7 h24)
    (cut9_3_z_up r 4 1 h25)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h27)
    (cut7_1_9_us r 7 h14)
    (cut7_3_9_us r 1 h12)
    (cut7_10_9_up r 3 h28)
    (cut7_4_9_10p r h26)
    (cut7_9_z_us r 9 4 h22)

theorem seed29862 (r : Model) : Yes (asgn r) (seeds 29862) :=
  moveClause r 29862 (sparseMask 0x4b02c202d404d804ea0527087308f6093d096e09a909b509f90b150b71318f319331bb31c331ef3293329b329d3301381f382138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7484 r) rfl
  let h8 := neg h (eq7483 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6773 r) rfl
  let h13 := neg h (eq6691 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6665 r) rfl
  let h16 := neg h (eq6645 r) rfl
  let h17 := neg h (eq6643 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 3 10 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_3_8_us r 1 h17)
    (cut1_10_8_us r 3 h14)
    (cut1_4_8_10s r h8)
    (cut1_9_8_us r 4 h15)
    (cut1_8_z_9s r 8 h13)
    (cut3_1_z_8s r 1 h16)
    (cut3_10_z_us r 1 3 h19)
    (cut3_4_z_10s r 1 h11)
    (cut3_9_z_us r 1 4 h20)
    (cut3_8_z_9s r 1 h12)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_8_z_up r 3 9)
    (cut4_1_10_8s r h7)
    (cut4_3_10_us r 1 h10)
    (cut4_10_z_us r 10 3 h18)
    (cut4_9_10_us r 4 h9)
    (cut4_8_10_9s r h6)
    (cut9_1_z_up r 4 8 h22)
    (cut9_3_z_up r 4 1 h24)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h25)
    (cut8_1_9_up r 8 h21)
    (cut8_3_9_up r 1 h23)
    (cut8_10_9_up r 3)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h26)

theorem seed29863 (r : Model) : Yes (asgn r) (seeds 29863) :=
  moveClause r 29863 (sparseMask 0x5f01170145018f052b059905c70625068506af07b1082d097909cd09fd0a0d0b8130ab30b130eb3187318932033207320b320f321f32b132d1335f353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1048 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq836 r) rfl
  let h24 := neg h (eq788 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq718 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq201 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 1 4 0 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h14)
    (cut1_0_10_us r 4 h18)
    (cut1_5_10_us r 0 h12)
    (cut1_7_10_5s r h6)
    (cut1_10_z_7s r 10 h15)
    (cut4_1_z_10s r 1 h13)
    (cut4_0_z_us r 1 4 h30)
    (cut4_5_z_us r 1 0 h23)
    (cut4_7_z_5s r 1 h9)
    (cut4_10_z_7s r 1 h8)
    (cut0_1_z_10s r 4 h19)
    (cut0_4_z_us r 4 1 h27)
    (cut0_5_z_us r 4 0 h24)
    (cut0_7_z_5s r 4 h17)
    (cut0_10_z_7s r 4 h16)
    (cut5_1_z_10s r 0 h11)
    (cut5_4_z_us r 0 1 h26)
    (cut5_0_z_us r 0 4 h29)
    (cut5_7_z_us r 0 5 h21)
    (cut5_10_z_7s r 0 h7)
    (cut7_1_z_10s r 5 h10)
    (cut7_4_z_us r 5 1 h25)
    (cut7_0_z_us r 5 4 h28)
    (cut7_5_z_us r 5 0 h22)
    (cut7_10_z_us r 5 7 h20)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_0_z_up r 7 4)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)

theorem seed29864 (r : Model) : Yes (asgn r) (seeds 29864) :=
  moveClause r 29864 (sparseMask 0x5f0117014501ab02c0052b059905db0625068506c1086508d5097d09d009fd0a0d0b8130ab30b130f531c131c332033207320b320f32b332e13373353f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7115 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6668 r) rfl
  let h16 := neg h (eq6566 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1132 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq788 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq718 r) rfl
  let h25 := neg h (eq663 r) rfl
  let h26 := neg h (eq215 r) rfl
  let h27 := neg h (eq164 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq353 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 0 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_0_10_us r 4 h17)
    (cut1_5_10_us r 0 h11)
    (cut1_8_10_5s r h6)
    (cut1_10_z_8s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_0_z_us r 1 4 h28)
    (cut4_5_z_us r 1 0 h21)
    (cut4_8_z_5s r 1 h9)
    (cut4_10_z_8s r 1 h8)
    (cut0_1_z_10s r 4 h18)
    (cut0_4_z_us r 4 1 h25)
    (cut0_5_z_us r 4 0 h22)
    (cut0_8_z_5s r 4 h16)
    (cut0_10_z_8s r 4 h15)
    (cut5_1_z_10s r 0 h10)
    (cut5_4_z_us r 0 1 h24)
    (cut5_0_z_us r 0 4 h27)
    (cut5_8_z_us r 0 5 h19)
    (cut5_10_z_8s r 0 h7)
    (cut8_1_z_10p r 5 h29)
    (cut8_4_z_us r 5 1 h23)
    (cut8_0_z_us r 5 4 h26)
    (cut8_5_z_us r 5 0 h20)
    (cut8_10_z_up r 5 8 h30)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_0_z_up r 8 4)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)

theorem seed29865 (r : Model) : Yes (asgn r) (seeds 29865) :=
  moveClause r 29865 (sparseMask 0x5f0117014501c0052b059905ec0625068506d008fd0957098109fd0a0d0b8130ab30b130ff31f531f732033207320b320f32b532f133873541) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7116 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6694 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq164 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 4 0 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h13)
    (cut1_0_10_us r 4 h17)
    (cut1_5_10_us r 0 h11)
    (cut1_9_10_5s r h6)
    (cut1_10_z_9s r 10 h14)
    (cut4_1_z_10s r 1 h12)
    (cut4_0_z_us r 1 4 h25)
    (cut4_5_z_us r 1 0 h20)
    (cut4_9_z_5s r 1 h9)
    (cut4_10_z_9s r 1 h8)
    (cut0_1_z_10s r 4 h18)
    (cut0_4_z_us r 4 1 h23)
    (cut0_5_z_us r 4 0 h21)
    (cut0_9_z_5s r 4 h16)
    (cut0_10_z_9s r 4 h15)
    (cut5_1_z_10s r 0 h10)
    (cut5_4_z_us r 0 1 h22)
    (cut5_0_z_us r 0 4 h24)
    (cut5_9_z_us r 0 5 h19)
    (cut5_10_z_9s r 0 h7)
    (cut9_1_z_10p r 5)
    (cut9_4_z_up r 5 1 h27)
    (cut9_0_z_up r 5 4 h26)
    (cut9_5_z_up r 5 0 h28)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut10_0_z_up r 9 4)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)

theorem seed29866 (r : Model) : Yes (asgn r) (seeds 29866) :=
  moveClause r 29866 (sparseMask 0x410117016d018f02af052b05b105c70609069b06af0703075b076f078107b1083d09fd0a0d0bc73087308d30df30e730eb30ed3159315d3169316d32b132b932bb334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6793 r) rfl
  let h10 := neg h (eq6792 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq730 r) rfl
  let h31 := neg h (eq663 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 4 0 6 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_7_us r 1 h15)
    (cut1_0_7_us r 4 h20)
    (cut1_6_7_us r 0 h13)
    (cut1_5_7_6s r h7)
    (cut1_7_z_5s r 7 h16)
    (cut4_1_z_7s r 1 h14)
    (cut4_0_z_us r 1 4 h35)
    (cut4_6_z_us r 1 0 h25)
    (cut4_5_z_6s r 1 h10)
    (cut4_7_z_5s r 1 h11)
    (cut0_1_z_7s r 4 h21)
    (cut0_4_z_us r 4 1 h31)
    (cut0_6_z_us r 4 0 h26)
    (cut0_5_z_6s r 4 h19)
    (cut0_7_z_5s r 4 h17)
    (cut6_1_z_7s r 0 h12)
    (cut6_4_z_us r 0 1 h30)
    (cut6_0_z_us r 0 4 h34)
    (cut6_5_z_us r 0 6 h28)
    (cut6_7_z_us r 0 5 h22)
    (cut5_1_6_7s r h6)
    (cut5_4_6_us r 1 h9)
    (cut5_0_6_us r 4 h18)
    (cut5_6_z_us r 6 0 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_1_z_us r 5 7 h32)
    (cut7_4_z_us r 5 1 h29)
    (cut7_0_z_us r 5 4 h33)
    (cut7_6_z_us r 5 0 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed29867 (r : Model) : Yes (asgn r) (seeds 29867) :=
  moveClause r 29867 (sparseMask 0x5f0117016d018f052b05b105c70703075b078107b5083d097909cd09fd0a0d0bc730ab30b1312b318731893203320732133217321f32bd32d133e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7248 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6593 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1056 r) rfl
  let h22 := neg h (eq962 r) rfl
  let h23 := neg h (eq943 r) rfl
  let h24 := neg h (eq899 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq201 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 1 4 0 6 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h14)
    (cut1_0_10_us r 4 h18)
    (cut1_6_10_us r 0 h12)
    (cut1_7_10_6s r h6)
    (cut1_10_z_7s r 10 h15)
    (cut4_1_z_10s r 1 h13)
    (cut4_0_z_us r 1 4 h30)
    (cut4_6_z_us r 1 0 h23)
    (cut4_7_z_6s r 1 h9)
    (cut4_10_z_7s r 1 h8)
    (cut0_1_z_10s r 4 h19)
    (cut0_4_z_us r 4 1 h27)
    (cut0_6_z_us r 4 0 h24)
    (cut0_7_z_6s r 4 h17)
    (cut0_10_z_7s r 4 h16)
    (cut6_1_z_10s r 0 h11)
    (cut6_4_z_us r 0 1 h26)
    (cut6_0_z_us r 0 4 h29)
    (cut6_7_z_us r 0 6 h21)
    (cut6_10_z_7s r 0 h7)
    (cut7_1_z_10s r 6 h10)
    (cut7_4_z_us r 6 1 h25)
    (cut7_0_z_us r 6 4 h28)
    (cut7_6_z_us r 6 0 h22)
    (cut7_10_z_us r 6 7 h20)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_0_z_up r 7 4)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)

theorem seed29868 (r : Model) : Yes (asgn r) (seeds 29868) :=
  moveClause r 29868 (sparseMask 0x4b0117018f01ab02c3052b05c705db06ed0781079107cb081b083d084b086908ef09fd0a0d0c0b3093309931293131313531373197319b31af31b332bf32c932cb33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6649 r) rfl
  let h15 := neg h (eq6647 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq6598 r) rfl
  let h18 := neg h (eq6596 r) rfl
  let h19 := neg h (eq6592 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq751 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq663 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 4 0 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_8_us r 1 h15)
    (cut1_0_8_us r 4 h20)
    (cut1_7_8_us r 0 h13)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h16)
    (cut4_1_z_8s r 1 h14)
    (cut4_0_z_us r 1 4 h35)
    (cut4_7_z_us r 1 0 h25)
    (cut4_6_z_7s r 1 h10)
    (cut4_8_z_6s r 1 h11)
    (cut0_1_z_8s r 4 h21)
    (cut0_4_z_us r 4 1 h31)
    (cut0_7_z_us r 4 0 h26)
    (cut0_6_z_7s r 4 h19)
    (cut0_8_z_6s r 4 h17)
    (cut7_1_z_8s r 0 h12)
    (cut7_4_z_us r 0 1 h30)
    (cut7_0_z_us r 0 4 h34)
    (cut7_6_z_us r 0 7 h28)
    (cut7_8_z_us r 0 6 h22)
    (cut6_1_7_8s r h6)
    (cut6_4_7_us r 1 h9)
    (cut6_0_7_us r 4 h18)
    (cut6_7_z_us r 7 0 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h32)
    (cut8_4_z_us r 6 1 h29)
    (cut8_0_z_us r 6 4 h33)
    (cut8_7_z_us r 6 0 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29869 (r : Model) : Yes (asgn r) (seeds 29869) :=
  moveClause r 29869 (sparseMask 0x5f0117018f01ab02c0052b05c705db07cb081b084b086d08ef097d09cc09d009fd0a0d0c0b30ab30b1317331c131c332033207321b321f32cd32e13753) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7381 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6529 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq1039 r) rfl
  let h21 := neg h (eq999 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq663 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq201 r) rfl
  let h27 := neg h (eq141 r) rfl
  let h28 := pos h (eq353 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 0 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h12)
    (cut1_0_10_us r 4 h16)
    (cut1_7_10_us r 0 h10)
    (cut1_8_10_7s r h6)
    (cut1_10_z_8s r 10 h13)
    (cut4_1_z_10s r 1 h11)
    (cut4_0_z_us r 1 4 h27)
    (cut4_7_z_us r 1 0 h20)
    (cut4_8_z_7s r 1 h8)
    (cut4_10_z_8s r 1 h7)
    (cut0_1_z_10s r 4 h17)
    (cut0_4_z_us r 4 1 h24)
    (cut0_7_z_us r 4 0 h21)
    (cut0_8_z_7s r 4 h15)
    (cut0_10_z_8s r 4 h14)
    (cut7_1_z_10s r 0 h9)
    (cut7_4_z_us r 0 1 h23)
    (cut7_0_z_us r 0 4 h26)
    (cut7_8_z_us r 0 7 h18)
    (cut7_10_z_8p r 0 h29)
    (cut8_1_z_10p r 7 h28)
    (cut8_4_z_us r 7 1 h22)
    (cut8_0_z_us r 7 4 h25)
    (cut8_7_z_us r 7 0 h19)
    (cut8_10_z_up r 7 8 h30)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_0_z_up r 8 4)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)

theorem seed29870 (r : Model) : Yes (asgn r) (seeds 29870) :=
  moveClause r 29870 (sparseMask 0x5f0117018f01c0052b05c705ec07cb081b085609050969098109ca09fd0a0d0c0b30ab30b1317d31f531f732033207321b321f32cf32f13755) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7382 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6529 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 1 4 0 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h12)
    (cut1_0_10_us r 4 h16)
    (cut1_7_10_us r 0 h10)
    (cut1_9_10_7s r h6)
    (cut1_10_z_9s r 10 h13)
    (cut4_1_z_10s r 1 h11)
    (cut4_0_z_us r 1 4 h24)
    (cut4_7_z_us r 1 0 h19)
    (cut4_9_z_7s r 1 h8)
    (cut4_10_z_9s r 1 h7)
    (cut0_1_z_10s r 4 h17)
    (cut0_4_z_us r 4 1 h22)
    (cut0_7_z_us r 4 0 h20)
    (cut0_9_z_7s r 4 h15)
    (cut0_10_z_9s r 4 h14)
    (cut7_1_z_10s r 0 h9)
    (cut7_4_z_us r 0 1 h21)
    (cut7_0_z_us r 0 4 h23)
    (cut7_9_z_us r 0 7 h18)
    (cut7_10_z_9p r 0 h28)
    (cut9_1_z_10p r 7)
    (cut9_4_z_up r 7 1 h26)
    (cut9_0_z_up r 7 4 h25)
    (cut9_7_z_up r 7 0 h27)
    (cut9_10_z_up r 7 9)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut10_0_z_up r 9 4)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)

theorem seed29871 (r : Model) : Yes (asgn r) (seeds 29871) :=
  moveClause r 29871 (sparseMask 0x410117018f01ab02af02c3052b05c705db06f3079107b5084b087d08c508e308ef09fd0a0d0c4d3087308d312b312d3133313b3159315d317532bd32d732d933eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 1 4 0 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_7_us r 1 h15)
    (cut1_0_7_us r 4 h20)
    (cut1_8_7_us r 0 h13)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h18)
    (cut4_1_z_7s r 1 h14)
    (cut4_0_z_us r 1 4 h35)
    (cut4_8_z_us r 1 0 h24)
    (cut4_6_z_8s r 1 h11)
    (cut4_7_z_6s r 1 h12)
    (cut0_1_z_7s r 4 h21)
    (cut0_4_z_us r 4 1 h30)
    (cut0_8_z_us r 4 0 h25)
    (cut0_6_z_8s r 4 h17)
    (cut0_7_z_6s r 4 h19)
    (cut8_1_z_us r 0 7 h31)
    (cut8_4_z_us r 0 1 h28)
    (cut8_0_z_us r 0 4 h33)
    (cut8_6_z_us r 0 8 h27)
    (cut8_7_z_us r 0 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_4_8_us r 1 h10)
    (cut6_0_8_us r 4 h16)
    (cut6_8_z_us r 8 0 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h32)
    (cut7_4_z_us r 6 1 h29)
    (cut7_0_z_us r 6 4 h34)
    (cut7_8_z_us r 6 0 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29872 (r : Model) : Yes (asgn r) (seeds 29872) :=
  moveClause r 29872 (sparseMask 0x55011701ab01c002c202d4052b05db05ec06f30791079e087d08c508e308f60901096e09fd0a0d0c4d309f30a53133313b313f314131cf31d331ef32c132d732d933f1380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7476 r) rfl
  let h7 := neg h (eq7475 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6677 r) rfl
  let h14 := neg h (eq6675 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6601 r) rfl
  let h18 := neg h (eq6597 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1088 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq663 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 4 0 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h14)
    (cut1_0_9_us r 4 h19)
    (cut1_8_9_us r 0 h12)
    (cut1_6_9_8s r h7)
    (cut1_9_z_6s r 9 h15)
    (cut4_1_z_9s r 1 h13)
    (cut4_0_z_us r 1 4 h28)
    (cut4_8_z_us r 1 0 h22)
    (cut4_6_z_8s r 1 h10)
    (cut4_9_z_6s r 1 h11)
    (cut0_1_z_9s r 4 h20)
    (cut0_4_z_us r 4 1 h26)
    (cut0_8_z_us r 4 0 h23)
    (cut0_6_z_8s r 4 h18)
    (cut0_9_z_6s r 4 h16)
    (cut8_1_z_9p r 0 h30)
    (cut8_4_z_us r 0 1 h25)
    (cut8_0_z_us r 0 4 h27)
    (cut8_6_z_us r 0 8 h24)
    (cut8_9_z_up r 0 6 h35)
    (cut6_1_8_9s r h6)
    (cut6_4_8_us r 1 h9)
    (cut6_0_8_us r 4 h17)
    (cut6_8_z_us r 8 0 h21)
    (cut6_9_8_us r 6 h8)
    (cut9_1_z_up r 6 9 h31)
    (cut9_4_z_up r 6 1 h32)
    (cut9_0_z_up r 6 4 h29)
    (cut9_8_z_up r 6 0 h34)
    (cut9_6_z_up r 6 8 h33)

theorem seed29873 (r : Model) : Yes (asgn r) (seeds 29873) :=
  moveClause r 29873 (sparseMask 0x5f011701c002aa052b05ec07c108560913094b0969097909ca09fd0a0d0c8d30ab30b1317b31833187318932033207322732d132eb32ed38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6633 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq342 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 1 4 0 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h12)
    (cut1_0_10_us r 4 h17)
    (cut1_9_10_us r 0 h10)
    (cut1_7_10_9s r h6)
    (cut1_10_z_7s r 10 h13)
    (cut4_1_z_10s r 1 h11)
    (cut4_0_z_us r 1 4 h23)
    (cut4_9_z_us r 1 0 h20)
    (cut4_7_z_9s r 1 h8)
    (cut4_10_z_7s r 1 h9)
    (cut0_1_z_10s r 4 h18)
    (cut0_4_z_us r 4 1 h22)
    (cut0_9_z_us r 4 0 h21)
    (cut0_7_z_9s r 4 h16)
    (cut0_10_z_7s r 4 h14)
    (cut9_1_z_10p r 0)
    (cut9_4_z_up r 0 1 h26)
    (cut9_0_z_up r 0 4 h24)
    (cut9_7_z_up r 0 9 h27)
    (cut9_10_z_up r 0 7)
    (cut7_1_9_10p r h25)
    (cut7_4_9_us r 1 h7)
    (cut7_0_9_us r 4 h15)
    (cut7_9_z_us r 9 0 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_0_z_up r 7 4)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)

theorem seed29874 (r : Model) : Yes (asgn r) (seeds 29874) :=
  moveClause r 29874 (sparseMask 0x55011701a601c002d4052b05d805ec08790909098509b509d009fd0a0d0ccb309f30a531b931bb31bf31cf31d331f732df32ff38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7558 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6526 r) rfl
  let h16 := neg h (eq6523 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 0 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h11)
    (cut1_0_9_us r 4 h15)
    (cut1_10_9_us r 0 h9)
    (cut1_8_9_10s r h6)
    (cut1_9_z_8s r 9 h13)
    (cut4_1_z_9s r 1 h10)
    (cut4_0_z_us r 1 4 h20)
    (cut4_10_z_us r 1 0 h17)
    (cut4_8_z_10s r 1 h7)
    (cut4_9_z_8s r 1 h8)
    (cut0_1_z_9s r 4 h16)
    (cut0_4_z_us r 4 1 h19)
    (cut0_10_z_us r 4 0 h18)
    (cut0_8_z_10s r 4 h12)
    (cut0_9_z_8s r 4 h14)
    (cut10_1_z_up r 0 9)
    (cut10_4_z_up r 0 1)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut10_9_z_up r 0 8)
    (cut8_1_10_9p r )
    (cut8_4_10_up r 1 h24)
    (cut8_0_10_up r 4 h21)
    (cut8_10_z_up r 10 0 h26)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h23)
    (cut9_4_z_up r 8 1 h25)
    (cut9_0_z_up r 8 4 h22)
    (cut9_10_z_up r 8 0)
    (cut9_8_z_10p r 8)

theorem seed29875 (r : Model) : Yes (asgn r) (seeds 29875) :=
  moveClause r 29875 (sparseMask 0x550375038f0563059906550685090f097109bf0a0d0a8b0b33310d31cf31d331d731db32273229327f328132b73301339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7106 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq6719 r) rfl
  let h14 := neg h (eq6681 r) rfl
  let h15 := neg h (eq6679 r) rfl
  let h16 := neg h (eq6677 r) rfl
  let h17 := neg h (eq6675 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq1249 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq691 r) rfl
  let h24 := neg h (eq457 r) rfl
  let h25 := neg h (eq444 r) rfl
  sixTest r.q 1 4 2 5 10 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_9_us r 1 h17)
    (cut1_2_9_us r 4 h11)
    (cut1_5_9_us r 2 h15)
    (cut1_10_9_5s r h6)
    (cut1_9_z_10s r 9 h13)
    (cut4_1_z_9s r 1 h16)
    (cut4_2_z_us r 1 4 h25)
    (cut4_5_z_us r 1 2 h20)
    (cut4_10_z_5s r 1 h9)
    (cut4_9_z_10s r 1 h8)
    (cut2_1_z_9s r 4 h10)
    (cut2_4_z_us r 4 1 h23)
    (cut2_5_z_us r 4 2 h21)
    (cut2_10_z_5s r 4 h18)
    (cut2_9_z_10s r 4 h12)
    (cut5_1_z_9s r 2 h14)
    (cut5_4_z_us r 2 1 h22)
    (cut5_2_z_us r 2 4 h24)
    (cut5_10_z_us r 2 5 h19)
    (cut5_9_z_10s r 2 h7)
    (cut10_1_z_up r 5 9)
    (cut10_4_z_up r 5 1)
    (cut10_2_z_up r 5 4)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_2_10_up r 4)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)

theorem seed29876 (r : Model) : Yes (asgn r) (seeds 29876) :=
  moveClause r 29876 (sparseMask 0x4b02c002d4037503ce03e2056305d805ec0879092f094b09810a0d0aaf0b333197319b31bb31f9322332253267326932f132ff3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6649 r) rfl
  let h16 := neg h (eq6647 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq759 r) rfl
  sixTest r.q 1 4 2 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h16)
    (cut1_2_8_us r 4 h10)
    (cut1_9_8_us r 2 h14)
    (cut1_10_8_9s r h6)
    (cut1_8_z_10s r 8 h12)
    (cut4_1_z_8s r 1 h15)
    (cut4_2_z_us r 1 4 h20)
    (cut4_9_z_us r 1 2 h17)
    (cut4_10_z_9s r 1 h8)
    (cut4_8_z_10s r 1 h7)
    (cut2_1_z_8s r 4 h9)
    (cut2_4_z_us r 4 1 h19)
    (cut2_9_z_us r 4 2 h18)
    (cut2_10_z_9s r 4 h13)
    (cut2_8_z_10s r 4 h11)
    (cut9_1_z_up r 2 8 h22)
    (cut9_4_z_up r 2 1 h26)
    (cut9_2_z_up r 2 4 h24)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut10_1_z_up r 9 8)
    (cut10_4_z_up r 9 1)
    (cut10_2_z_up r 9 4)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h21)
    (cut8_4_10_up r 1 h25)
    (cut8_2_10_up r 4 h23)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)

theorem seed29877 (r : Model) : Yes (asgn r) (seeds 29877) :=
  moveClause r 29877 (sparseMask 0x5502aa02d4037503e2056305ec07c709050966099d09b509cd0a0d0ab30b33317f318131cf31d331f7321d3221327f328132cf32fb32fd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6635 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq444 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 1 4 2 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h16)
    (cut1_2_9_us r 4 h11)
    (cut1_10_9_us r 2 h14)
    (cut1_7_9_10s r h6)
    (cut1_9_z_7s r 9 h18)
    (cut4_1_z_9s r 1 h15)
    (cut4_2_z_us r 1 4 h23)
    (cut4_10_z_us r 1 2 h20)
    (cut4_7_z_10s r 1 h8)
    (cut4_9_z_7s r 1 h9)
    (cut2_1_z_9s r 4 h10)
    (cut2_4_z_us r 4 1 h22)
    (cut2_10_z_us r 4 2 h21)
    (cut2_7_z_10s r 4 h13)
    (cut2_9_z_7s r 4 h17)
    (cut10_1_z_up r 2 9)
    (cut10_4_z_up r 2 1)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut7_1_10_9p r h24)
    (cut7_4_10_us r 1 h7)
    (cut7_2_10_us r 4 h12)
    (cut7_10_z_us r 10 2 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_1_z_up r 7 9 h25)
    (cut9_4_z_up r 7 1 h27)
    (cut9_2_z_up r 7 4 h26)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)

theorem seed29878 (r : Model) : Yes (asgn r) (seeds 29878) :=
  moveClause r 29878 (sparseMask 0x4b02c0047d04af04d6057f05b105d80745075b078e0879097509c709d00a0d0af90b41318f31933197319b31a731ab3223324f32ab32c332ff340d3621) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7228 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6649 r) rfl
  let h16 := neg h (eq6647 r) rfl
  let h17 := neg h (eq6645 r) rfl
  let h18 := neg h (eq6643 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq705 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq576 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 3 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h16)
    (cut1_3_8_us r 4 h18)
    (cut1_6_8_us r 3 h14)
    (cut1_10_8_6s r h6)
    (cut1_8_z_10s r 8 h12)
    (cut4_1_z_8s r 1 h15)
    (cut4_3_z_us r 1 4 h25)
    (cut4_6_z_us r 1 3 h20)
    (cut4_10_z_6s r 1 h9)
    (cut4_8_z_10s r 1 h8)
    (cut3_1_z_8s r 4 h17)
    (cut3_4_z_us r 4 1 h23)
    (cut3_6_z_us r 4 3 h21)
    (cut3_10_z_6s r 4 h11)
    (cut3_8_z_10s r 4 h10)
    (cut6_1_z_8s r 3 h13)
    (cut6_4_z_us r 3 1 h22)
    (cut6_3_z_us r 3 4 h24)
    (cut6_10_z_us r 3 6 h19)
    (cut6_8_z_10s r 3 h7)
    (cut10_1_z_up r 6 8)
    (cut10_4_z_up r 6 1)
    (cut10_3_z_up r 6 4)
    (cut10_6_z_up r 6 3)
    (cut10_8_z_up r 6 10)
    (cut8_1_10_up r 8 h26)
    (cut8_4_10_up r 1 h28)
    (cut8_3_10_up r 4 h27)
    (cut8_6_10_up r 3 h29)
    (cut8_10_z_up r 10 6 h30)

theorem seed29879 (r : Model) : Yes (asgn r) (seeds 29879) :=
  moveClause r 29879 (sparseMask 0x4b02c002d4047d04d604ea057f05d805ec0879093d094b09810a0d0b110b41318f31933197319b31bb3223329532ab32f132ff3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7478 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6649 r) rfl
  let h14 := neg h (eq6647 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq759 r) rfl
  sixTest r.q 1 4 3 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h14)
    (cut1_3_8_us r 4 h16)
    (cut1_9_8_us r 3 h12)
    (cut1_10_8_9s r h6)
    (cut1_8_z_10s r 8 h11)
    (cut4_1_z_8s r 1 h13)
    (cut4_3_z_us r 1 4 h20)
    (cut4_9_z_us r 1 3 h17)
    (cut4_10_z_9s r 1 h8)
    (cut4_8_z_10s r 1 h7)
    (cut3_1_z_8s r 4 h15)
    (cut3_4_z_us r 4 1 h19)
    (cut3_9_z_us r 4 3 h18)
    (cut3_10_z_9s r 4 h10)
    (cut3_8_z_10s r 4 h9)
    (cut9_1_z_up r 3 8 h22)
    (cut9_4_z_up r 3 1 h26)
    (cut9_3_z_up r 3 4 h24)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_1_z_up r 9 8)
    (cut10_4_z_up r 9 1)
    (cut10_3_z_up r 9 4)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_1_10_up r 8 h21)
    (cut8_4_10_up r 1 h25)
    (cut8_3_10_up r 4 h23)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed29880 (r : Model) : Yes (asgn r) (seeds 29880) :=
  moveClause r 29880 (sparseMask 0x4b02c3047d04d9057f05db062106be086509a909b509bf09d00a0d0b150b4130f7318f31933197319b31c33237329f32a132b332f332f5339738233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7486 r) rfl
  let h7 := neg h (eq7485 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq6669 r) rfl
  let h16 := neg h (eq6649 r) rfl
  let h17 := neg h (eq6647 r) rfl
  let h18 := neg h (eq6645 r) rfl
  let h19 := neg h (eq6643 r) rfl
  let h20 := neg h (eq6567 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq705 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq576 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 3 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_8_us r 1 h17)
    (cut1_3_8_us r 4 h19)
    (cut1_10_8_us r 3 h15)
    (cut1_5_8_10s r h7)
    (cut1_8_z_5s r 8 h20)
    (cut4_1_z_8s r 1 h16)
    (cut4_3_z_us r 1 4 h27)
    (cut4_10_z_us r 1 3 h22)
    (cut4_5_z_10s r 1 h10)
    (cut4_8_z_5s r 1 h11)
    (cut3_1_z_8s r 4 h18)
    (cut3_4_z_us r 4 1 h25)
    (cut3_10_z_us r 4 3 h23)
    (cut3_5_z_10s r 4 h13)
    (cut3_8_z_5s r 4 h14)
    (cut10_1_z_up r 3 8)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_1_10_8s r h6)
    (cut5_4_10_us r 1 h9)
    (cut5_3_10_us r 4 h12)
    (cut5_10_z_us r 10 3 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_1_z_us r 5 8 h28)
    (cut8_4_z_us r 5 1 h24)
    (cut8_3_z_us r 5 4 h26)
    (cut8_10_z_up r 5 3 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29881 (r : Model) : Yes (asgn r) (seeds 29881) :=
  moveClause r 29881 (sparseMask 0x5502aa02d4047d04ea057f05ec07c70905096609a909b509cd0a0d0b150b41317f31c731cb31cf31d331f7326332a732a932cf32fb32fd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6677 r) rfl
  let h15 := neg h (eq6675 r) rfl
  let h16 := neg h (eq6673 r) rfl
  let h17 := neg h (eq6671 r) rfl
  let h18 := neg h (eq6635 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq705 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 1 4 3 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h15)
    (cut1_3_9_us r 4 h17)
    (cut1_10_9_us r 3 h13)
    (cut1_7_9_10s r h6)
    (cut1_9_z_7s r 9 h18)
    (cut4_1_z_9s r 1 h14)
    (cut4_3_z_us r 1 4 h23)
    (cut4_10_z_us r 1 3 h20)
    (cut4_7_z_10s r 1 h8)
    (cut4_9_z_7s r 1 h9)
    (cut3_1_z_9s r 4 h16)
    (cut3_4_z_us r 4 1 h22)
    (cut3_10_z_us r 4 3 h21)
    (cut3_7_z_10s r 4 h11)
    (cut3_9_z_7s r 4 h12)
    (cut10_1_z_up r 3 9)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut7_1_10_9p r h24)
    (cut7_4_10_us r 1 h7)
    (cut7_3_10_us r 4 h10)
    (cut7_10_z_us r 10 3 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_1_z_up r 7 9 h25)
    (cut9_4_z_up r 7 1 h27)
    (cut9_3_z_up r 7 4 h26)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)

theorem seed29882 (r : Model) : Yes (asgn r) (seeds 29882) :=
  moveClause r 29882 (sparseMask 0x3300550145018f01c002d4059905c705ec0625068506af06d0081b082d0856090509690a0d0b4d0c0b30b730b930eb317f31cf31d331d731db31e731eb32cf335b337b34af34b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7044 r) rfl
  let h7 := neg h (eq7043 r) rfl
  let h8 := neg h (eq6889 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6635 r) rfl
  let h18 := neg h (eq6561 r) rfl
  let h19 := neg h (eq6536 r) rfl
  let h20 := neg h (eq6535 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1048 r) rfl
  let h23 := neg h (eq1039 r) rfl
  let h24 := neg h (eq857 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq741 r) rfl
  let h28 := neg h (eq718 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq164 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 1 4 5 0 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h16)
    (cut1_5_9_us r 4 h14)
    (cut1_0_9_5s r h6)
    (cut1_7_9_us r 0 h12)
    (cut1_9_z_7s r 9 h17)
    (cut4_1_z_9s r 1 h15)
    (cut4_5_z_us r 1 4 h25)
    (cut4_0_z_5s r 1 h19)
    (cut4_7_z_us r 1 0 h23)
    (cut4_9_z_7s r 1 h10)
    (cut5_1_z_9s r 4 h13)
    (cut5_4_z_us r 4 1 h28)
    (cut5_0_z_us r 4 5 h30)
    (cut5_7_z_us r 4 0 h22)
    (cut5_9_z_7s r 4 h9)
    (cut0_1_5_9s r h7)
    (cut0_4_5_us r 1 h20)
    (cut0_5_z_us r 5 4 h26)
    (cut0_7_5_us r 0 h18)
    (cut0_9_5_7s r h8)
    (cut7_1_z_9s r 0 h11)
    (cut7_4_z_us r 0 1 h27)
    (cut7_5_z_us r 0 4 h24)
    (cut7_0_z_us r 0 5 h29)
    (cut7_9_z_us r 0 7 h21)
    (cut9_1_z_up r 7 9 h32)
    (cut9_4_z_up r 7 1 h33)
    (cut9_5_z_up r 7 4 h34)
    (cut9_0_z_up r 7 5 h31)
    (cut9_7_z_up r 7 0 h35)

theorem seed29883 (r : Model) : Yes (asgn r) (seeds 29883) :=
  moveClause r 29883 (sparseMask 0x5502f3038f059906550685090f09b509bf0a0d0ab30b4d30d930dd310d31cf31d331d731db31f732273301339b351b351d3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7098 r) rfl
  let h8 := neg h (eq7097 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6578 r) rfl
  let h18 := neg h (eq6554 r) rfl
  let h19 := neg h (eq6552 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq836 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq718 r) rfl
  let h25 := neg h (eq457 r) rfl
  sixTest r.q 1 4 5 2 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_9_us r 1 h16)
    (cut1_5_9_us r 4 h14)
    (cut1_2_9_5s r h8)
    (cut1_10_9_us r 2 h12)
    (cut1_9_z_10s r 9 h11)
    (cut4_1_z_9s r 1 h15)
    (cut4_5_z_us r 1 4 h22)
    (cut4_2_z_5s r 1 h18)
    (cut4_10_z_us r 1 2 h21)
    (cut4_9_z_10s r 1 h10)
    (cut5_1_z_9s r 4 h13)
    (cut5_4_z_us r 4 1 h24)
    (cut5_2_z_us r 4 5 h25)
    (cut5_10_z_us r 4 2 h20)
    (cut5_9_z_10s r 4 h9)
    (cut2_1_5_9s r h7)
    (cut2_4_5_us r 1 h19)
    (cut2_5_z_us r 5 4 h23)
    (cut2_10_5_us r 2 h17)
    (cut2_9_5_10s r h6)
    (cut10_1_z_up r 2 9)
    (cut10_4_z_up r 2 1)
    (cut10_5_z_up r 2 4)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_5_10_up r 4)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)

theorem seed29884 (r : Model) : Yes (asgn r) (seeds 29884) :=
  moveClause r 29884 (sparseMask 0x4b02c0040704af04d605b105d80745075b078e087909b509c709d00a0d0b150b593197319b31a731ab31c3322332413243324f32ff340d3611361336cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7313 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6669 r) rfl
  let h16 := neg h (eq6657 r) rfl
  let h17 := neg h (eq6655 r) rfl
  let h18 := neg h (eq6649 r) rfl
  let h19 := neg h (eq6647 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq943 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq601 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 6 3 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h19)
    (cut1_6_8_us r 4 h17)
    (cut1_3_8_6s r h8)
    (cut1_10_8_us r 3 h15)
    (cut1_8_z_10s r 8 h14)
    (cut4_1_z_8s r 1 h18)
    (cut4_6_z_us r 1 4 h22)
    (cut4_3_z_6s r 1 h12)
    (cut4_10_z_us r 1 3 h21)
    (cut4_8_z_10s r 1 h10)
    (cut6_1_z_8s r 4 h16)
    (cut6_4_z_us r 4 1 h24)
    (cut6_3_z_us r 4 6 h25)
    (cut6_10_z_us r 4 3 h20)
    (cut6_8_z_10s r 4 h9)
    (cut3_1_6_8s r h7)
    (cut3_4_6_us r 1 h13)
    (cut3_6_z_us r 6 4 h23)
    (cut3_10_6_us r 3 h11)
    (cut3_8_6_10s r h6)
    (cut10_1_z_up r 3 8)
    (cut10_4_z_up r 3 1)
    (cut10_6_z_up r 3 4)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h26)
    (cut8_4_10_up r 1 h28)
    (cut8_6_10_up r 4 h29)
    (cut8_3_10_up r 6 h27)
    (cut8_10_z_up r 10 3 h30)

theorem seed29885 (r : Model) : Yes (asgn r) (seeds 29885) :=
  moveClause r 29885 (sparseMask 0x4b02c0040d04c504d605c705d80807081b0848087908ec09b509cd09d00a0d0b150b633197319b31af31b331c3322332553257326532ff3713371537bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7435 r) rfl
  let h7 := neg h (eq7350 r) rfl
  let h8 := neg h (eq7349 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6649 r) rfl
  let h18 := neg h (eq6647 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1029 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq612 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 7 3 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h18)
    (cut1_7_8_us r 4 h16)
    (cut1_3_8_7s r h8)
    (cut1_10_8_us r 3 h14)
    (cut1_8_z_10s r 8 h13)
    (cut4_1_z_8s r 1 h17)
    (cut4_7_z_us r 1 4 h21)
    (cut4_3_z_7s r 1 h11)
    (cut4_10_z_us r 1 3 h20)
    (cut4_8_z_10s r 1 h9)
    (cut7_1_z_8s r 4 h15)
    (cut7_4_z_us r 4 1 h23)
    (cut7_3_z_us r 4 7 h24)
    (cut7_10_z_us r 4 3 h19)
    (cut7_8_z_10p r 4 h29)
    (cut3_1_7_8s r h7)
    (cut3_4_7_us r 1 h12)
    (cut3_7_z_us r 7 4 h22)
    (cut3_10_7_us r 3 h10)
    (cut3_8_7_10s r h6)
    (cut10_1_z_up r 3 8)
    (cut10_4_z_up r 3 1)
    (cut10_7_z_up r 3 4)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h25)
    (cut8_4_10_up r 1 h27)
    (cut8_7_10_up r 4 h28)
    (cut8_3_10_up r 7 h26)
    (cut8_10_z_up r 10 3 h30)

theorem seed29886 (r : Model) : Yes (asgn r) (seeds 29886) :=
  moveClause r 29886 (sparseMask 0x5502c2041304d905db08b308c5090f09b509d00a0d0b150b6b31cf31d331ef31f73227326b326d327d3301380338053875) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7526 r) rfl
  let h7 := neg h (eq7470 r) rfl
  let h8 := neg h (eq7469 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6719 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6677 r) rfl
  let h17 := neg h (eq6675 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 8 3 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_9_us r 1 h17)
    (cut1_8_9_us r 4 h15)
    (cut1_3_9_8s r h8)
    (cut1_10_9_us r 3 h14)
    (cut1_9_z_10s r 9 h13)
    (cut4_1_z_9s r 1 h16)
    (cut4_8_z_us r 1 4 h19)
    (cut4_3_z_8s r 1 h11)
    (cut4_10_z_us r 1 3 h18)
    (cut4_9_z_10s r 1 h9)
    (cut8_1_z_9p r 4 h23)
    (cut8_4_z_us r 4 1 h21)
    (cut8_3_z_us r 4 8 h22)
    (cut8_10_z_up r 4 3 h24)
    (cut8_9_z_10p r 4)
    (cut3_1_8_9s r h7)
    (cut3_4_8_us r 1 h12)
    (cut3_8_z_us r 8 4 h20)
    (cut3_10_8_us r 3 h10)
    (cut3_9_8_10s r h6)
    (cut10_1_z_up r 3 9)
    (cut10_4_z_up r 3 1)
    (cut10_8_z_up r 3 4)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_8_10_up r 4)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed29887 (r : Model) : Yes (asgn r) (seeds 29887) :=
  moveClause r 29887 (sparseMask 0x4102af02d4030b03e205b105c705ec075b0781079e07b5083d0856092f094b096109690a0d0a970b71312d3159315d3169316d317f31d131d531e131e531ed32bd367f37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq7275 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6618 r) rfl
  let h19 := neg h (eq6616 r) rfl
  let h20 := neg h (eq6594 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1202 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := neg h (eq1177 r) rfl
  let h25 := neg h (eq1056 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 1 4 9 2 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_7_us r 1 h19)
    (cut1_9_7_us r 4 h15)
    (cut1_2_7_9s r h7)
    (cut1_6_7_us r 2 h17)
    (cut1_7_z_6s r 7 h20)
    (cut4_1_z_7s r 1 h18)
    (cut4_9_z_us r 1 4 h23)
    (cut4_2_z_9s r 1 h13)
    (cut4_6_z_us r 1 2 h27)
    (cut4_7_z_6s r 1 h9)
    (cut9_1_z_up r 4 7 h31)
    (cut9_4_z_up r 4 1 h33)
    (cut9_2_z_up r 4 9 h32)
    (cut9_6_z_up r 4 2 h34)
    (cut9_7_z_up r 4 6 h35)
    (cut2_1_9_7s r h6)
    (cut2_4_9_us r 1 h14)
    (cut2_9_z_us r 9 4 h24)
    (cut2_6_9_us r 2 h12)
    (cut2_7_9_6s r h8)
    (cut6_1_z_7s r 2 h16)
    (cut6_4_z_us r 2 1 h29)
    (cut6_9_z_us r 2 4 h22)
    (cut6_2_z_9s r 2 h11)
    (cut6_7_z_us r 2 6 h25)
    (cut7_1_z_us r 6 7 h30)
    (cut7_4_z_us r 6 1 h28)
    (cut7_9_z_us r 6 4 h21)
    (cut7_2_z_9s r 6 h10)
    (cut7_6_z_us r 6 2 h26)

theorem seed29888 (r : Model) : Yes (asgn r) (seeds 29888) :=
  moveClause r 29888 (sparseMask 0x4b02c302d4041904d804ea05c705db05ec081b084b0856086d08ef08f6093d094b0969096e0a0d0b030b7131753197319b31af31b331bb32833285328f329132cd37af38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq7427 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6649 r) rfl
  let h18 := neg h (eq6647 r) rfl
  let h19 := neg h (eq6630 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := neg h (eq1191 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq741 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq621 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 4 9 3 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_8_us r 1 h18)
    (cut1_9_8_us r 4 h14)
    (cut1_3_8_9s r h7)
    (cut1_7_8_us r 3 h16)
    (cut1_8_z_7s r 8 h19)
    (cut4_1_z_8s r 1 h17)
    (cut4_9_z_us r 1 4 h21)
    (cut4_3_z_9s r 1 h12)
    (cut4_7_z_us r 1 3 h25)
    (cut4_8_z_7s r 1 h9)
    (cut9_1_z_up r 4 8 h29)
    (cut9_4_z_up r 4 1 h32)
    (cut9_3_z_up r 4 9 h31)
    (cut9_7_z_up r 4 3 h33)
    (cut9_8_z_up r 4 7 h34)
    (cut3_1_9_8s r h6)
    (cut3_4_9_us r 1 h13)
    (cut3_9_z_us r 9 4 h22)
    (cut3_7_9_us r 3 h11)
    (cut3_8_9_7s r h8)
    (cut7_1_z_8s r 3 h15)
    (cut7_4_z_us r 3 1 h27)
    (cut7_9_z_us r 3 4 h20)
    (cut7_3_z_9s r 3 h10)
    (cut7_8_z_us r 3 7 h23)
    (cut8_1_z_us r 7 8 h28)
    (cut8_4_z_us r 7 1 h26)
    (cut8_9_z_up r 7 4 h35)
    (cut8_3_z_9p r 7 h30)
    (cut8_7_z_us r 7 3 h24)

theorem seed29889 (r : Model) : Yes (asgn r) (seeds 29889) :=
  moveClause r 29889 (sparseMask 0x5f041904ea05c705ec081b0856093d094b0969097909cd0a0d0b030b71318932033207321b321f322732833285328f329132d137b138a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7550 r) rfl
  let h7 := neg h (eq7549 r) rfl
  let h8 := neg h (eq7428 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6713 r) rfl
  let h17 := neg h (eq6703 r) rfl
  let h18 := neg h (eq6701 r) rfl
  let h19 := neg h (eq6640 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 1 4 9 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_10_us r 1 h18)
    (cut1_9_10_us r 4 h14)
    (cut1_3_10_9s r h7)
    (cut1_7_10_us r 3 h16)
    (cut1_10_z_7s r 10 h19)
    (cut4_1_z_10s r 1 h17)
    (cut4_9_z_us r 1 4 h22)
    (cut4_3_z_9s r 1 h12)
    (cut4_7_z_us r 1 3 h24)
    (cut4_10_z_7s r 1 h9)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h27)
    (cut9_3_z_up r 4 9 h26)
    (cut9_7_z_up r 4 3 h28)
    (cut9_10_z_up r 4 7)
    (cut3_1_9_10s r h6)
    (cut3_4_9_us r 1 h13)
    (cut3_9_z_us r 9 4 h23)
    (cut3_7_9_us r 3 h11)
    (cut3_10_9_7s r h8)
    (cut7_1_z_10s r 3 h15)
    (cut7_4_z_us r 3 1 h25)
    (cut7_9_z_us r 3 4 h21)
    (cut7_3_z_9s r 3 h10)
    (cut7_10_z_us r 3 7 h20)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_9_z_up r 7 4)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)

theorem seed29890 (r : Model) : Yes (asgn r) (seeds 29890) :=
  moveClause r 29890 (sparseMask 0x4b02c002d4041904ea05d805ec0879093d094b09b509d00a0d0b150b713197319b31bb31c3322332833285329532ff3803380538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7470 r) rfl
  let h8 := neg h (eq7469 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6665 r) rfl
  let h16 := neg h (eq6649 r) rfl
  let h17 := neg h (eq6647 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1191 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 9 3 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h17)
    (cut1_9_8_us r 4 h15)
    (cut1_3_8_9s r h8)
    (cut1_10_8_us r 3 h14)
    (cut1_8_z_10s r 8 h13)
    (cut4_1_z_8s r 1 h16)
    (cut4_9_z_us r 1 4 h19)
    (cut4_3_z_9s r 1 h11)
    (cut4_10_z_us r 1 3 h18)
    (cut4_8_z_10s r 1 h9)
    (cut9_1_z_up r 4 8 h22)
    (cut9_4_z_up r 4 1 h25)
    (cut9_3_z_up r 4 9 h23)
    (cut9_10_z_up r 4 3)
    (cut9_8_z_10p r 4)
    (cut3_1_9_8s r h7)
    (cut3_4_9_us r 1 h12)
    (cut3_9_z_us r 9 4 h20)
    (cut3_10_9_us r 3 h10)
    (cut3_8_9_10s r h6)
    (cut10_1_z_up r 3 8)
    (cut10_4_z_up r 3 1)
    (cut10_9_z_up r 3 4)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h21)
    (cut8_4_10_up r 1 h24)
    (cut8_9_10_up r 4)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h26)

theorem seed29891 (r : Model) : Yes (asgn r) (seeds 29891) :=
  moveClause r 29891 (sparseMask 0x3702990311059905b10685069b06e7076f099d09b509bf09c70a0d0a8b0b7530e33119311d31213125314b32053209320d3211321932af358b3639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7241 r) rfl
  let h7 := neg h (eq7240 r) rfl
  let h8 := neg h (eq7153 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6704 r) rfl
  let h14 := neg h (eq6702 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6590 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6586 r) rfl
  let h19 := neg h (eq6584 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1232 r) rfl
  let h25 := neg h (eq953 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq836 r) rfl
  let h28 := neg h (eq730 r) rfl
  let h29 := neg h (eq718 r) rfl
  let h30 := neg h (eq334 r) rfl
  sixTest r.q 1 4 10 2 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_6_us r 1 h19)
    (cut1_10_6_us r 4 h15)
    (cut1_2_6_10s r h7)
    (cut1_5_6_us r 2 h17)
    (cut1_6_z_5s r 6 h20)
    (cut4_1_z_6s r 1 h18)
    (cut4_10_z_us r 1 4 h23)
    (cut4_2_z_10s r 1 h13)
    (cut4_5_z_us r 1 2 h27)
    (cut4_6_z_5s r 1 h9)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut10_6_z_up r 4 5)
    (cut2_1_10_6s r h6)
    (cut2_4_10_us r 1 h14)
    (cut2_10_z_us r 10 4 h24)
    (cut2_5_10_us r 2 h12)
    (cut2_6_10_5s r h8)
    (cut5_1_z_6s r 2 h16)
    (cut5_4_z_us r 2 1 h29)
    (cut5_10_z_us r 2 4 h22)
    (cut5_2_z_10s r 2 h11)
    (cut5_6_z_us r 2 5 h25)
    (cut6_1_z_us r 5 6 h30)
    (cut6_4_z_us r 5 1 h28)
    (cut6_10_z_us r 5 4 h21)
    (cut6_2_z_10s r 5 h10)
    (cut6_5_z_us r 5 2 h26)

theorem seed29892 (r : Model) : Yes (asgn r) (seeds 29892) :=
  moveClause r 29892 (sparseMask 0x4b02c3031103ce059905db068506c1086508d5099d09b509bf09d00a0d0a8b0b7530f73197319b319f31a331c332053209320d321132b3358f38173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7480 r) rfl
  let h7 := neg h (eq7479 r) rfl
  let h8 := neg h (eq7155 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6653 r) rfl
  let h16 := neg h (eq6651 r) rfl
  let h17 := neg h (eq6649 r) rfl
  let h18 := neg h (eq6647 r) rfl
  let h19 := neg h (eq6567 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq718 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq488 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 10 2 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_8_us r 1 h18)
    (cut1_10_8_us r 4 h14)
    (cut1_2_8_10s r h7)
    (cut1_5_8_us r 2 h16)
    (cut1_8_z_5s r 8 h19)
    (cut4_1_z_8s r 1 h17)
    (cut4_10_z_us r 1 4 h21)
    (cut4_2_z_10s r 1 h12)
    (cut4_5_z_us r 1 2 h25)
    (cut4_8_z_5s r 1 h9)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut10_8_z_up r 4 5)
    (cut2_1_10_8s r h6)
    (cut2_4_10_us r 1 h13)
    (cut2_10_z_us r 10 4 h22)
    (cut2_5_10_us r 2 h11)
    (cut2_8_10_5s r h8)
    (cut5_1_z_8s r 2 h15)
    (cut5_4_z_us r 2 1 h27)
    (cut5_10_z_us r 2 4 h20)
    (cut5_2_z_10s r 2 h10)
    (cut5_8_z_us r 2 5 h23)
    (cut8_1_z_us r 5 8 h28)
    (cut8_4_z_us r 5 1 h26)
    (cut8_10_z_up r 5 4 h30)
    (cut8_2_z_10p r 5 h29)
    (cut8_5_z_us r 5 2 h24)

theorem seed29893 (r : Model) : Yes (asgn r) (seeds 29893) :=
  moveClause r 29893 (sparseMask 0x4102af031105b105c7075b078107b5083d099d09b509c709cd0a0d0a970b75312d3159315d3169316d31893205320932153219322132bd3691373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7372 r) rfl
  let h7 := neg h (eq7371 r) rfl
  let h8 := neg h (eq7284 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6704 r) rfl
  let h14 := neg h (eq6702 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6618 r) rfl
  let h19 := neg h (eq6616 r) rfl
  let h20 := neg h (eq6594 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1232 r) rfl
  let h25 := neg h (eq1056 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 1 4 10 2 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_7_us r 1 h19)
    (cut1_10_7_us r 4 h15)
    (cut1_2_7_10s r h7)
    (cut1_6_7_us r 2 h17)
    (cut1_7_z_6s r 7 h20)
    (cut4_1_z_7s r 1 h18)
    (cut4_10_z_us r 1 4 h23)
    (cut4_2_z_10s r 1 h13)
    (cut4_6_z_us r 1 2 h27)
    (cut4_7_z_6s r 1 h9)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_7_z_up r 4 6)
    (cut2_1_10_7s r h6)
    (cut2_4_10_us r 1 h14)
    (cut2_10_z_us r 10 4 h24)
    (cut2_6_10_us r 2 h12)
    (cut2_7_10_6s r h8)
    (cut6_1_z_7s r 2 h16)
    (cut6_4_z_us r 2 1 h29)
    (cut6_10_z_us r 2 4 h22)
    (cut6_2_z_10s r 2 h11)
    (cut6_7_z_us r 2 6 h25)
    (cut7_1_z_us r 6 7 h30)
    (cut7_4_z_us r 6 1 h28)
    (cut7_10_z_us r 6 4 h21)
    (cut7_2_z_10s r 6 h10)
    (cut7_6_z_us r 6 2 h26)

theorem seed29894 (r : Model) : Yes (asgn r) (seeds 29894) :=
  moveClause r 29894 (sparseMask 0x4b02c3031103ce05b105db075b0791086908e3099d09b509c709d00a0d0a970b7531373197319b31a731ab31c3320532093215321932bf369338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7480 r) rfl
  let h7 := neg h (eq7479 r) rfl
  let h8 := neg h (eq7285 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6657 r) rfl
  let h16 := neg h (eq6655 r) rfl
  let h17 := neg h (eq6649 r) rfl
  let h18 := neg h (eq6647 r) rfl
  let h19 := neg h (eq6599 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := pos h (eq488 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 10 2 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_8_us r 1 h18)
    (cut1_10_8_us r 4 h14)
    (cut1_2_8_10s r h7)
    (cut1_6_8_us r 2 h16)
    (cut1_8_z_6s r 8 h19)
    (cut4_1_z_8s r 1 h17)
    (cut4_10_z_us r 1 4 h21)
    (cut4_2_z_10s r 1 h12)
    (cut4_6_z_us r 1 2 h25)
    (cut4_8_z_6s r 1 h9)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_8_z_up r 4 6)
    (cut2_1_10_8s r h6)
    (cut2_4_10_us r 1 h13)
    (cut2_10_z_us r 10 4 h22)
    (cut2_6_10_us r 2 h11)
    (cut2_8_10_6s r h8)
    (cut6_1_z_8s r 2 h15)
    (cut6_4_z_us r 2 1 h27)
    (cut6_10_z_us r 2 4 h20)
    (cut6_2_z_10s r 2 h10)
    (cut6_8_z_us r 2 6 h23)
    (cut8_1_z_us r 6 8 h28)
    (cut8_4_z_us r 6 1 h26)
    (cut8_10_z_up r 6 4 h30)
    (cut8_2_z_10p r 6 h29)
    (cut8_6_z_us r 6 2 h24)

theorem seed29895 (r : Model) : Yes (asgn r) (seeds 29895) :=
  moveClause r 29895 (sparseMask 0x5502d4031105b105ec075b079e09010961099d09b509c70a0d0a970b75314131cf31d331df31e331f7320532093215321932c13695389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7548 r) rfl
  let h7 := neg h (eq7547 r) rfl
  let h8 := neg h (eq7286 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6685 r) rfl
  let h16 := neg h (eq6683 r) rfl
  let h17 := neg h (eq6677 r) rfl
  let h18 := neg h (eq6675 r) rfl
  let h19 := neg h (eq6604 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq730 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 1 4 10 2 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h18)
    (cut1_10_9_us r 4 h14)
    (cut1_2_9_10s r h7)
    (cut1_6_9_us r 2 h16)
    (cut1_9_z_6s r 9 h19)
    (cut4_1_z_9s r 1 h17)
    (cut4_10_z_us r 1 4 h21)
    (cut4_2_z_10s r 1 h12)
    (cut4_6_z_us r 1 2 h24)
    (cut4_9_z_6s r 1 h9)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_9_z_up r 4 6)
    (cut2_1_10_9s r h6)
    (cut2_4_10_us r 1 h13)
    (cut2_10_z_us r 10 4 h22)
    (cut2_6_10_us r 2 h11)
    (cut2_9_10_6s r h8)
    (cut6_1_z_9s r 2 h15)
    (cut6_4_z_us r 2 1 h25)
    (cut6_10_z_us r 2 4 h20)
    (cut6_2_z_10s r 2 h10)
    (cut6_9_z_us r 2 6 h23)
    (cut9_1_z_up r 6 9 h26)
    (cut9_4_z_up r 6 1 h27)
    (cut9_10_z_up r 6 4)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h28)

theorem seed29896 (r : Model) : Yes (asgn r) (seeds 29896) :=
  moveClause r 29896 (sparseMask 0x5502c202d4031103ce05db05ec08c508f60909096e099d09b509d00a0d0aa90b7531bb31cf31d331ef31f732053209322532df3855389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7548 r) rfl
  let h7 := neg h (eq7547 r) rfl
  let h8 := neg h (eq7510 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6695 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6677 r) rfl
  let h16 := neg h (eq6675 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1232 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := pos h (eq354 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq488 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 1 4 10 2 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_4_9_us r 1 h16)
    (cut1_10_9_us r 4 h13)
    (cut1_2_9_10s r h7)
    (cut1_8_9_us r 2 h14)
    (cut1_9_z_8s r 9 h17)
    (cut4_1_z_9s r 1 h15)
    (cut4_10_z_us r 1 4 h18)
    (cut4_2_z_10s r 1 h11)
    (cut4_8_z_us r 1 2 h20)
    (cut4_9_z_8s r 1 h9)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_9_z_up r 4 8)
    (cut2_1_10_9s r h6)
    (cut2_4_10_us r 1 h12)
    (cut2_10_z_us r 10 4 h19)
    (cut2_8_10_us r 2 h10)
    (cut2_9_10_8s r h8)
    (cut8_1_z_9p r 2 h22)
    (cut8_4_z_us r 2 1 h21)
    (cut8_10_z_up r 2 4 h28)
    (cut8_2_z_10p r 2 h24)
    (cut8_9_z_up r 2 8 h27)
    (cut9_1_z_up r 8 9 h23)
    (cut9_4_z_up r 8 1 h25)
    (cut9_10_z_up r 8 4)
    (cut9_2_z_10p r 8)
    (cut9_8_z_up r 8 2 h26)

theorem seed29897 (r : Model) : Yes (asgn r) (seeds 29897) :=
  moveClause r 29897 (sparseMask 0x4b02c202d4041f05da05ec087308f6094b096e09a909b50a0d0b110b753197319b31bb31c331ef329b329d32ad32ef381b381d38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7482 r) rfl
  let h8 := neg h (eq7481 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6691 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6665 r) rfl
  let h16 := neg h (eq6649 r) rfl
  let h17 := neg h (eq6647 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 1 4 10 3 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut1_4_8_us r 1 h17)
    (cut1_10_8_us r 4 h14)
    (cut1_3_8_10s r h8)
    (cut1_9_8_us r 3 h15)
    (cut1_8_z_9s r 8 h13)
    (cut4_1_z_8s r 1 h16)
    (cut4_10_z_us r 1 4 h18)
    (cut4_3_z_10s r 1 h11)
    (cut4_9_z_us r 1 3 h20)
    (cut4_8_z_9s r 1 h9)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_8_z_up r 4 9)
    (cut3_1_10_8s r h7)
    (cut3_4_10_us r 1 h12)
    (cut3_10_z_us r 10 4 h19)
    (cut3_9_10_us r 3 h10)
    (cut3_8_10_9s r h6)
    (cut9_1_z_up r 3 8 h22)
    (cut9_4_z_up r 3 1 h24)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h25)
    (cut8_1_9_up r 8 h21)
    (cut8_4_9_up r 1 h23)
    (cut8_10_9_up r 4)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h26)

theorem seed29898 (r : Model) : Yes (asgn r) (seeds 29898) :=
  moveClause r 29898 (sparseMask 0x6900970145018f01ab0201028102af02c303d10625063d06af06c107b1082d084b086d08ef09d109e10a1d3095309b30eb30ed31733175317731a131a531b5326732693357356d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7138 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6521 r) rfl
  let h19 := neg h (eq6518 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1048 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq857 r) rfl
  let h25 := neg h (eq800 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq322 r) rfl
  let h31 := neg h (eq258 r) rfl
  let h32 := neg h (eq215 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 5 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h18)
    (cut2_1_8_us r 0 h8)
    (cut2_5_8_us r 1 h12)
    (cut2_7_8_5s r h6)
    (cut2_8_z_7s r 8 h13)
    (cut0_2_z_8s r 2 h19)
    (cut0_1_z_us r 2 0 h31)
    (cut0_5_z_us r 2 1 h26)
    (cut0_7_z_5s r 2 h17)
    (cut0_8_z_7s r 2 h15)
    (cut1_2_z_8s r 0 h9)
    (cut1_0_z_us r 0 2 h35)
    (cut1_5_z_us r 0 1 h25)
    (cut1_7_z_5s r 0 h16)
    (cut1_8_z_7s r 0 h14)
    (cut5_2_z_8s r 1 h11)
    (cut5_0_z_us r 1 2 h34)
    (cut5_1_z_us r 1 0 h30)
    (cut5_7_z_us r 1 5 h22)
    (cut5_8_z_7s r 1 h7)
    (cut7_2_z_8s r 5 h10)
    (cut7_0_z_us r 5 2 h33)
    (cut7_1_z_us r 5 0 h29)
    (cut7_5_z_us r 5 1 h24)
    (cut7_8_z_us r 5 7 h20)
    (cut8_2_z_us r 7 8 h27)
    (cut8_0_z_us r 7 2 h32)
    (cut8_1_z_us r 7 0 h28)
    (cut8_5_z_us r 7 1 h23)
    (cut8_7_z_us r 7 5 h21)

theorem seed29899 (r : Model) : Yes (asgn r) (seeds 29899) :=
  moveClause r 29899 (sparseMask 0x690097016d018f01ab0201029902af02c303d1070307190781079107b5083d084b086d08ef09d109e10a2b3095309b312b312d31733175317731a931ad31b53267326933df366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7266 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq6594 r) rfl
  let h17 := neg h (eq6593 r) rfl
  let h18 := neg h (eq6521 r) rfl
  let h19 := neg h (eq6518 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq970 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq355 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq334 r) rfl
  let h31 := neg h (eq258 r) rfl
  let h32 := neg h (eq215 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 6 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h18)
    (cut2_1_8_us r 0 h8)
    (cut2_6_8_us r 1 h12)
    (cut2_7_8_6s r h6)
    (cut2_8_z_7s r 8 h13)
    (cut0_2_z_8s r 2 h19)
    (cut0_1_z_us r 2 0 h31)
    (cut0_6_z_us r 2 1 h26)
    (cut0_7_z_6s r 2 h17)
    (cut0_8_z_7s r 2 h15)
    (cut1_2_z_8s r 0 h9)
    (cut1_0_z_us r 0 2 h35)
    (cut1_6_z_us r 0 1 h25)
    (cut1_7_z_6s r 0 h16)
    (cut1_8_z_7s r 0 h14)
    (cut6_2_z_8s r 1 h11)
    (cut6_0_z_us r 1 2 h34)
    (cut6_1_z_us r 1 0 h30)
    (cut6_7_z_us r 1 6 h22)
    (cut6_8_z_7s r 1 h7)
    (cut7_2_z_8s r 6 h10)
    (cut7_0_z_us r 6 2 h33)
    (cut7_1_z_us r 6 0 h29)
    (cut7_6_z_us r 6 1 h24)
    (cut7_8_z_us r 6 7 h20)
    (cut8_2_z_us r 7 8 h27)
    (cut8_0_z_us r 7 2 h32)
    (cut8_1_z_us r 7 0 h28)
    (cut8_6_z_us r 7 1 h23)
    (cut8_7_z_us r 7 6 h21)

theorem seed29900 (r : Model) : Yes (asgn r) (seeds 29900) :=
  moveClause r 29900 (sparseMask 0x690097018f01ab020102af02c303d1060f06af06c107cb07df082d084b086508ef09d109e10a373095309b30e930f130f530f730f93161316531b131b5326732693357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6564 r) rfl
  let h19 := neg h (eq6560 r) rfl
  let h20 := neg h (eq6521 r) rfl
  let h21 := neg h (eq6518 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq490 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 7 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h20)
    (cut2_1_8_us r 0 h9)
    (cut2_7_8_us r 1 h12)
    (cut2_5_8_7s r h7)
    (cut2_8_z_5s r 8 h15)
    (cut0_2_z_8s r 2 h21)
    (cut0_1_z_us r 2 0 h32)
    (cut0_7_z_us r 2 1 h26)
    (cut0_5_z_7s r 2 h19)
    (cut0_8_z_5s r 2 h17)
    (cut1_2_z_8s r 0 h10)
    (cut1_0_z_us r 0 2 h35)
    (cut1_7_z_us r 0 1 h25)
    (cut1_5_z_7s r 0 h14)
    (cut1_8_z_5s r 0 h16)
    (cut7_2_z_8s r 1 h11)
    (cut7_0_z_us r 1 2 h34)
    (cut7_1_z_us r 1 0 h31)
    (cut7_5_z_us r 1 7 h28)
    (cut7_8_z_us r 1 5 h22)
    (cut5_2_7_8s r h6)
    (cut5_0_7_us r 2 h18)
    (cut5_1_7_us r 0 h13)
    (cut5_7_z_us r 7 1 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_2_z_us r 5 8 h29)
    (cut8_0_z_us r 5 2 h33)
    (cut8_1_z_us r 5 0 h30)
    (cut8_7_z_us r 5 1 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29901 (r : Model) : Yes (asgn r) (seeds 29901) :=
  moveClause r 29901 (sparseMask 0x690097018f01ab020102af02c303d106ed0781079107cb07df083d084b086908ef09d109e10a373095309b312931313135313731393169316d31b131b53267326933df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq6598 r) rfl
  let h18 := neg h (eq6596 r) rfl
  let h19 := neg h (eq6592 r) rfl
  let h20 := neg h (eq6521 r) rfl
  let h21 := neg h (eq6518 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq490 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 7 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h20)
    (cut2_1_8_us r 0 h9)
    (cut2_7_8_us r 1 h12)
    (cut2_6_8_7s r h7)
    (cut2_8_z_6s r 8 h15)
    (cut0_2_z_8s r 2 h21)
    (cut0_1_z_us r 2 0 h32)
    (cut0_7_z_us r 2 1 h26)
    (cut0_6_z_7s r 2 h19)
    (cut0_8_z_6s r 2 h17)
    (cut1_2_z_8s r 0 h10)
    (cut1_0_z_us r 0 2 h35)
    (cut1_7_z_us r 0 1 h25)
    (cut1_6_z_7s r 0 h14)
    (cut1_8_z_6s r 0 h16)
    (cut7_2_z_8s r 1 h11)
    (cut7_0_z_us r 1 2 h34)
    (cut7_1_z_us r 1 0 h31)
    (cut7_6_z_us r 1 7 h28)
    (cut7_8_z_us r 1 6 h22)
    (cut6_2_7_8s r h6)
    (cut6_0_7_us r 2 h18)
    (cut6_1_7_us r 0 h13)
    (cut6_7_z_us r 7 1 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_2_z_us r 6 8 h29)
    (cut8_0_z_us r 6 2 h33)
    (cut8_1_z_us r 6 0 h30)
    (cut8_7_z_us r 6 1 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29902 (r : Model) : Yes (asgn r) (seeds 29902) :=
  moveClause r 29902 (sparseMask 0x69009f018f01c0020102af02d407cb07df085609050969098109ca09d109e10a3730ad30b3317d317f31f531f731f9321d3221329732993791) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7412 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 2 0 1 7 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_10_us r 2 h16)
    (cut2_1_10_us r 0 h7)
    (cut2_7_10_us r 1 h10)
    (cut2_9_10_7s r h6)
    (cut2_10_z_9s r 10 h11)
    (cut0_2_z_10s r 2 h17)
    (cut0_1_z_us r 2 0 h22)
    (cut0_7_z_us r 2 1 h20)
    (cut0_9_z_7s r 2 h15)
    (cut0_10_z_9s r 2 h13)
    (cut1_2_z_10s r 0 h8)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h19)
    (cut1_9_z_7s r 0 h14)
    (cut1_10_z_9s r 0 h12)
    (cut7_2_z_10s r 1 h9)
    (cut7_0_z_us r 1 2 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_9_z_us r 1 7 h18)
    (cut7_10_z_9p r 1 h28)
    (cut9_2_z_10p r 7)
    (cut9_0_z_up r 7 2 h25)
    (cut9_1_z_up r 7 0 h26)
    (cut9_7_z_up r 7 1 h27)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_0_z_up r 9 2)
    (cut10_1_z_up r 9 0)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)

theorem seed29903 (r : Model) : Yes (asgn r) (seeds 29903) :=
  moveClause r 29903 (sparseMask 0x690093018f01ab020102af02c303bd03d1061506c107b1084b087d088f08d508ef09d109e10a413089308f30eb30ed30ef30f330fb3177319f31a3325132533369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6569 r) rfl
  let h16 := neg h (eq6565 r) rfl
  let h17 := neg h (eq6563 r) rfl
  let h18 := neg h (eq6562 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1097 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 8 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h20)
    (cut2_1_7_us r 0 h10)
    (cut2_8_7_us r 1 h14)
    (cut2_5_7_8s r h7)
    (cut2_7_z_5s r 7 h17)
    (cut0_2_z_7s r 2 h21)
    (cut0_1_z_us r 2 0 h32)
    (cut0_8_z_us r 2 1 h25)
    (cut0_5_z_8s r 2 h16)
    (cut0_7_z_5s r 2 h19)
    (cut1_2_z_7s r 0 h11)
    (cut1_0_z_us r 0 2 h35)
    (cut1_8_z_us r 0 1 h24)
    (cut1_5_z_8s r 0 h13)
    (cut1_7_z_5s r 0 h18)
    (cut8_2_z_us r 1 7 h28)
    (cut8_0_z_us r 1 2 h33)
    (cut8_1_z_us r 1 0 h30)
    (cut8_5_z_us r 1 8 h27)
    (cut8_7_z_us r 1 5 h26)
    (cut5_2_8_7s r h6)
    (cut5_0_8_us r 2 h15)
    (cut5_1_8_us r 0 h12)
    (cut5_8_z_us r 8 1 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_2_z_us r 5 7 h29)
    (cut7_0_z_us r 5 2 h34)
    (cut7_1_z_us r 5 0 h31)
    (cut7_8_z_us r 5 1 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29904 (r : Model) : Yes (asgn r) (seeds 29904) :=
  moveClause r 29904 (sparseMask 0x690093018f01ab020102af02c303bd03d106f3079107b5084b087d088f08e308ef09d109e10a413089308f312b312d312f3133313b317731a731ab3251325333eb33ed37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6601 r) rfl
  let h16 := neg h (eq6597 r) rfl
  let h17 := neg h (eq6595 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1097 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 0 1 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h20)
    (cut2_1_7_us r 0 h10)
    (cut2_8_7_us r 1 h14)
    (cut2_6_7_8s r h7)
    (cut2_7_z_6s r 7 h17)
    (cut0_2_z_7s r 2 h21)
    (cut0_1_z_us r 2 0 h32)
    (cut0_8_z_us r 2 1 h25)
    (cut0_6_z_8s r 2 h16)
    (cut0_7_z_6s r 2 h19)
    (cut1_2_z_7s r 0 h11)
    (cut1_0_z_us r 0 2 h35)
    (cut1_8_z_us r 0 1 h24)
    (cut1_6_z_8s r 0 h13)
    (cut1_7_z_6s r 0 h18)
    (cut8_2_z_us r 1 7 h28)
    (cut8_0_z_us r 1 2 h33)
    (cut8_1_z_us r 1 0 h30)
    (cut8_6_z_us r 1 8 h27)
    (cut8_7_z_us r 1 6 h26)
    (cut6_2_8_7s r h6)
    (cut6_0_8_us r 2 h15)
    (cut6_1_8_us r 0 h12)
    (cut6_8_z_us r 8 1 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_2_z_us r 6 7 h29)
    (cut7_0_z_us r 6 2 h34)
    (cut7_1_z_us r 6 0 h31)
    (cut7_8_z_us r 6 1 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29905 (r : Model) : Yes (asgn r) (seeds 29905) :=
  moveClause r 29905 (sparseMask 0x69009f01aa01c0020102c202d4087308f609130921096e097d09d109e10a4930ad30b331b731c131c331c531ef32293297329938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 1 9 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_10_us r 2 h15)
    (cut2_1_10_us r 0 h7)
    (cut2_9_10_us r 1 h9)
    (cut2_8_10_9s r h6)
    (cut2_10_z_8s r 10 h11)
    (cut0_2_z_10s r 2 h16)
    (cut0_1_z_us r 2 0 h19)
    (cut0_9_z_us r 2 1 h18)
    (cut0_8_z_9s r 2 h14)
    (cut0_10_z_8s r 2 h13)
    (cut1_2_z_10s r 0 h8)
    (cut1_0_z_us r 0 2 h20)
    (cut1_9_z_us r 0 1 h17)
    (cut1_8_z_9s r 0 h10)
    (cut1_10_z_8s r 0 h12)
    (cut9_2_z_10p r 1)
    (cut9_0_z_up r 1 2 h22)
    (cut9_1_z_up r 1 0 h24)
    (cut9_8_z_up r 1 9 h25)
    (cut9_10_z_up r 1 8)
    (cut8_2_9_10p r )
    (cut8_0_9_up r 2 h21)
    (cut8_1_9_up r 0 h23)
    (cut8_9_z_up r 9 1 h26)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_0_z_up r 8 2)
    (cut10_1_z_up r 8 0)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)

theorem seed29906 (r : Model) : Yes (asgn r) (seeds 29906) :=
  moveClause r 29906 (sparseMask 0x69009701ab020102c303d106ff078e08690985099109c709d009d109e10a4d3095309b3135313731393147314f31c53213321732673269340d384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7508 r) rfl
  let h7 := neg h (eq7507 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq6611 r) rfl
  let h15 := neg h (eq6607 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6599 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6521 r) rfl
  let h20 := neg h (eq6518 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1226 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq258 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq54 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 1 10 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h19)
    (cut2_1_8_us r 0 h9)
    (cut2_10_8_us r 1 h13)
    (cut2_6_8_10s r h7)
    (cut2_8_z_6s r 8 h16)
    (cut0_2_z_8s r 2 h20)
    (cut0_1_z_us r 2 0 h26)
    (cut0_10_z_us r 2 1 h23)
    (cut0_6_z_10s r 2 h15)
    (cut0_8_z_6s r 2 h18)
    (cut1_2_z_8s r 0 h10)
    (cut1_0_z_us r 0 2 h28)
    (cut1_10_z_us r 0 1 h22)
    (cut1_6_z_10s r 0 h12)
    (cut1_8_z_6s r 0 h17)
    (cut10_2_z_up r 1 8)
    (cut10_0_z_up r 1 2)
    (cut10_1_z_up r 1 0)
    (cut10_6_z_up r 1 10)
    (cut10_8_z_up r 1 6)
    (cut6_2_10_8s r h6)
    (cut6_0_10_us r 2 h14)
    (cut6_1_10_us r 0 h11)
    (cut6_10_z_us r 10 1 h21)
    (cut6_8_10_us r 6 h8)
    (cut8_2_z_us r 6 8 h24)
    (cut8_0_z_us r 6 2 h27)
    (cut8_1_z_us r 6 0 h25)
    (cut8_10_z_up r 6 1 h30)
    (cut8_6_z_10p r 6 h29)

theorem seed29907 (r : Model) : Yes (asgn r) (seeds 29907) :=
  moveClause r 29907 (sparseMask 0x69009b01a601c0020102c002d403e2087909090985099109d009d109e10a4d30a130a731b931bb31bd31bf31f93223327f328138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6527 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 1 10 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_9_us r 2 h15)
    (cut2_1_9_us r 0 h7)
    (cut2_10_9_us r 1 h10)
    (cut2_8_9_10s r h6)
    (cut2_9_z_8s r 9 h12)
    (cut0_2_z_9s r 2 h16)
    (cut0_1_z_us r 2 0 h19)
    (cut0_10_z_us r 2 1 h18)
    (cut0_8_z_10s r 2 h11)
    (cut0_9_z_8s r 2 h14)
    (cut1_2_z_9s r 0 h8)
    (cut1_0_z_us r 0 2 h20)
    (cut1_10_z_us r 0 1 h17)
    (cut1_8_z_10s r 0 h9)
    (cut1_9_z_8s r 0 h13)
    (cut10_2_z_up r 1 9)
    (cut10_0_z_up r 1 2)
    (cut10_1_z_up r 1 0)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut8_2_10_9p r )
    (cut8_0_10_up r 2 h21)
    (cut8_1_10_up r 0 h23)
    (cut8_10_z_up r 10 1 h26)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h25)
    (cut9_0_z_up r 8 2 h22)
    (cut9_1_z_up r 8 0 h24)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)

theorem seed29908 (r : Model) : Yes (asgn r) (seeds 29908) :=
  moveClause r 29908 (sparseMask 0x8f00dd0145018f03bd0423049704c50625066d06af06ed078107b1082d083d09d10ac10aed307d308330eb311331173123312731293131316b316f3235325d325f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7121 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq6591 r) rfl
  let h17 := neg h (eq6589 r) rfl
  let h18 := neg h (eq6583 r) rfl
  let h19 := neg h (eq6581 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6509 r) rfl
  let h22 := neg h (eq6506 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq589 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 2 0 3 5 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_6_us r 2 h21)
    (cut2_3_6_us r 0 h19)
    (cut2_5_6_us r 3 h17)
    (cut2_7_6_5s r h6)
    (cut2_6_z_7s r 6 h13)
    (cut0_2_z_6s r 2 h22)
    (cut0_3_z_us r 2 0 h31)
    (cut0_5_z_us r 2 3 h28)
    (cut0_7_z_5s r 2 h20)
    (cut0_6_z_7s r 2 h15)
    (cut3_2_z_6s r 0 h18)
    (cut3_0_z_us r 0 2 h35)
    (cut3_5_z_us r 0 3 h27)
    (cut3_7_z_5s r 0 h11)
    (cut3_6_z_7s r 0 h10)
    (cut5_2_z_6s r 3 h16)
    (cut5_0_z_us r 3 2 h34)
    (cut5_3_z_us r 3 0 h30)
    (cut5_7_z_us r 3 5 h24)
    (cut5_6_z_7s r 3 h8)
    (cut7_2_z_us r 5 6 h32)
    (cut7_0_z_us r 5 2 h33)
    (cut7_3_z_us r 5 0 h29)
    (cut7_5_z_us r 5 3 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_2_7_us r 6 h12)
    (cut6_0_7_us r 2 h14)
    (cut6_3_7_us r 0 h9)
    (cut6_5_7_us r 3 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed29909 (r : Model) : Yes (asgn r) (seeds 29909) :=
  moveClause r 29909 (sparseMask 0x8b00dd016d01ab03a703d1042304af04d9061506c1070307450791086908e309d10ac10af93071307730d130d530e530f330fb313531a131a5324b326f3271334533633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7122 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6598 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6558 r) rfl
  let h19 := neg h (eq6550 r) rfl
  let h20 := neg h (eq6548 r) rfl
  let h21 := neg h (eq6503 r) rfl
  let h22 := neg h (eq6500 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq531 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq469 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 2 0 3 6 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_5_us r 2 h21)
    (cut2_3_5_us r 0 h20)
    (cut2_6_5_us r 3 h18)
    (cut2_8_5_6s r h6)
    (cut2_5_z_8s r 5 h14)
    (cut0_2_z_5s r 2 h22)
    (cut0_3_z_us r 2 0 h30)
    (cut0_6_z_us r 2 3 h26)
    (cut0_8_z_6s r 2 h15)
    (cut0_5_z_8s r 2 h17)
    (cut3_2_z_5s r 0 h19)
    (cut3_0_z_us r 0 2 h35)
    (cut3_6_z_us r 0 3 h25)
    (cut3_8_z_6s r 0 h12)
    (cut3_5_z_8s r 0 h11)
    (cut6_2_z_us r 3 5 h32)
    (cut6_0_z_us r 3 2 h34)
    (cut6_3_z_us r 3 0 h29)
    (cut6_8_z_us r 3 6 h23)
    (cut6_5_z_8s r 3 h7)
    (cut8_2_z_us r 6 5 h31)
    (cut8_0_z_us r 6 2 h33)
    (cut8_3_z_us r 6 0 h28)
    (cut8_6_z_us r 6 3 h24)
    (cut8_5_z_us r 6 8 h27)
    (cut5_2_8_us r 5 h13)
    (cut5_0_8_us r 2 h16)
    (cut5_3_8_us r 0 h10)
    (cut5_6_8_us r 3 h8)
    (cut5_8_z_6s r 8 h9)

theorem seed29910 (r : Model) : Yes (asgn r) (seeds 29910) :=
  moveClause r 29910 (sparseMask 0x9700dd018f01ab03d1042304c504d9060f06af06c107cb0807082d084b086508ef09d10ac10b033095309b30e930f130f530f93191319531b131b532373259325b3357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6646 r) rfl
  let h15 := neg h (eq6644 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6564 r) rfl
  let h19 := neg h (eq6560 r) rfl
  let h20 := neg h (eq6521 r) rfl
  let h21 := neg h (eq6518 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq612 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq490 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 2 0 3 7 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h20)
    (cut2_3_8_us r 0 h15)
    (cut2_7_8_us r 3 h13)
    (cut2_5_8_7s r h7)
    (cut2_8_z_5s r 8 h16)
    (cut0_2_z_8s r 2 h21)
    (cut0_3_z_us r 2 0 h31)
    (cut0_7_z_us r 2 3 h26)
    (cut0_5_z_7s r 2 h19)
    (cut0_8_z_5s r 2 h17)
    (cut3_2_z_8s r 0 h14)
    (cut3_0_z_us r 0 2 h35)
    (cut3_7_z_us r 0 3 h25)
    (cut3_5_z_7s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut7_2_z_8s r 3 h12)
    (cut7_0_z_us r 3 2 h34)
    (cut7_3_z_us r 3 0 h30)
    (cut7_5_z_us r 3 7 h28)
    (cut7_8_z_us r 3 5 h22)
    (cut5_2_7_8s r h6)
    (cut5_0_7_us r 2 h18)
    (cut5_3_7_us r 0 h9)
    (cut5_7_z_us r 7 3 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_2_z_us r 5 8 h32)
    (cut8_0_z_us r 5 2 h33)
    (cut8_3_z_us r 5 0 h29)
    (cut8_7_z_us r 5 3 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29911 (r : Model) : Yes (asgn r) (seeds 29911) :=
  moveClause r 29911 (sparseMask 0x9700dd018f01aa01c003d003e2042304c504d804ea07cb0807084a0856087308ee08f609050969096e09d10ac10b033095309b317d3191319531b131b531b731f1326332933767) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6521 r) rfl
  let h17 := neg h (eq6518 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq498 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 3 7 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h16)
    (cut2_3_8_us r 0 h14)
    (cut2_7_8_us r 3 h12)
    (cut2_9_8_7s r h6)
    (cut2_8_z_9s r 8 h9)
    (cut0_2_z_8s r 2 h17)
    (cut0_3_z_us r 2 0 h22)
    (cut0_7_z_us r 2 3 h20)
    (cut0_9_z_7s r 2 h15)
    (cut0_8_z_9s r 2 h10)
    (cut3_2_z_8s r 0 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_7_z_us r 0 3 h19)
    (cut3_9_z_7s r 0 h8)
    (cut3_8_z_9s r 0 h7)
    (cut7_2_z_8s r 3 h11)
    (cut7_0_z_us r 3 2 h23)
    (cut7_3_z_us r 3 0 h21)
    (cut7_9_z_us r 3 7 h18)
    (cut7_8_z_9p r 3 h33)
    (cut9_2_z_up r 7 8 h28)
    (cut9_0_z_up r 7 2 h26)
    (cut9_3_z_up r 7 0 h30)
    (cut9_7_z_up r 7 3 h32)
    (cut9_8_z_up r 7 9 h34)
    (cut8_2_9_up r 8 h27)
    (cut8_0_9_up r 2 h25)
    (cut8_3_9_up r 0 h29)
    (cut8_7_9_up r 3 h31)
    (cut8_9_z_up r 9 7 h35)

theorem seed29912 (r : Model) : Yes (asgn r) (seeds 29912) :=
  moveClause r 29912 (sparseMask 0x9700dd018f01a603ce042304c504d607cb08070848087908ec097909cd09d009d10ac10b033095309b31873191319531b131b531bf3225326532ab3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6521 r) rfl
  let h17 := neg h (eq6518 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  let h25 := pos h (eq212 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 3 7 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h16)
    (cut2_3_8_us r 0 h14)
    (cut2_7_8_us r 3 h12)
    (cut2_10_8_7s r h6)
    (cut2_8_z_10s r 8 h9)
    (cut0_2_z_8s r 2 h17)
    (cut0_3_z_us r 2 0 h22)
    (cut0_7_z_us r 2 3 h20)
    (cut0_10_z_7s r 2 h15)
    (cut0_8_z_10s r 2 h10)
    (cut3_2_z_8s r 0 h13)
    (cut3_0_z_us r 0 2 h24)
    (cut3_7_z_us r 0 3 h19)
    (cut3_10_z_7s r 0 h8)
    (cut3_8_z_10s r 0 h7)
    (cut7_2_z_8s r 3 h11)
    (cut7_0_z_us r 3 2 h23)
    (cut7_3_z_us r 3 0 h21)
    (cut7_10_z_us r 3 7 h18)
    (cut7_8_z_10p r 3 h29)
    (cut10_2_z_up r 7 8)
    (cut10_0_z_up r 7 2)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_2_10_up r 8 h26)
    (cut8_0_10_up r 2 h25)
    (cut8_3_10_up r 0 h27)
    (cut8_7_10_up r 3 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed29913 (r : Model) : Yes (asgn r) (seeds 29913) :=
  moveClause r 29913 (sparseMask 0x9300dd018f01ab03bd03d1042304c504d9061506c107b1084b087d08b308d508ef09d10ac10b0b3089308f30eb30ef30f330fb3153315731773235326f32713369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6563 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq531 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 2 0 3 8 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h20)
    (cut2_3_7_us r 0 h15)
    (cut2_8_7_us r 3 h13)
    (cut2_5_7_8s r h7)
    (cut2_7_z_5s r 7 h18)
    (cut0_2_z_7s r 2 h21)
    (cut0_3_z_us r 2 0 h30)
    (cut0_8_z_us r 2 3 h25)
    (cut0_5_z_8s r 2 h17)
    (cut0_7_z_5s r 2 h19)
    (cut3_2_z_7s r 0 h14)
    (cut3_0_z_us r 0 2 h35)
    (cut3_8_z_us r 0 3 h24)
    (cut3_5_z_8s r 0 h11)
    (cut3_7_z_5s r 0 h12)
    (cut8_2_z_us r 3 7 h31)
    (cut8_0_z_us r 3 2 h33)
    (cut8_3_z_us r 3 0 h28)
    (cut8_5_z_us r 3 8 h27)
    (cut8_7_z_us r 3 5 h26)
    (cut5_2_8_7s r h6)
    (cut5_0_8_us r 2 h16)
    (cut5_3_8_us r 0 h10)
    (cut5_8_z_us r 8 3 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_2_z_us r 5 7 h32)
    (cut7_0_z_us r 5 2 h34)
    (cut7_3_z_us r 5 0 h29)
    (cut7_8_z_us r 5 3 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29914 (r : Model) : Yes (asgn r) (seeds 29914) :=
  moveClause r 29914 (sparseMask 0x9b00dd01ab03d0042304d9087d08b3090f097d09d009d10ac10b0b30a130a731c131c931cd31f131f33229327d32ad3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6527 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := neg h (eq112 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 3 8 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_9_us r 2 h15)
    (cut2_3_9_us r 0 h13)
    (cut2_8_9_us r 3 h11)
    (cut2_10_9_8s r h6)
    (cut2_9_z_10s r 9 h9)
    (cut0_2_z_9s r 2 h16)
    (cut0_3_z_us r 2 0 h20)
    (cut0_8_z_us r 2 3 h18)
    (cut0_10_z_8s r 2 h14)
    (cut0_9_z_10s r 2 h10)
    (cut3_2_z_9s r 0 h12)
    (cut3_0_z_us r 0 2 h22)
    (cut3_8_z_us r 0 3 h17)
    (cut3_10_z_8s r 0 h8)
    (cut3_9_z_10s r 0 h7)
    (cut8_2_z_9p r 3 h23)
    (cut8_0_z_us r 3 2 h21)
    (cut8_3_z_us r 3 0 h19)
    (cut8_10_z_up r 3 8 h24)
    (cut8_9_z_10p r 3)
    (cut10_2_z_up r 8 9)
    (cut10_0_z_up r 8 2)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_3_10_up r 0)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed29915 (r : Model) : Yes (asgn r) (seeds 29915) :=
  moveClause r 29915 (sparseMask 0x9700dd01ab01c003d103e2042304d904ea061b06c006d0086508f60913093d0957096e09d10ac10b113095309b30f530f930fd31053191319531bd323732873289338338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6574 r) rfl
  let h16 := neg h (eq6570 r) rfl
  let h17 := neg h (eq6568 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6521 r) rfl
  let h20 := neg h (eq6518 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 3 9 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h19)
    (cut2_3_8_us r 0 h14)
    (cut2_9_8_us r 3 h12)
    (cut2_5_8_9s r h7)
    (cut2_8_z_5s r 8 h17)
    (cut0_2_z_8s r 2 h20)
    (cut0_3_z_us r 2 0 h25)
    (cut0_9_z_us r 2 3 h23)
    (cut0_5_z_9s r 2 h16)
    (cut0_8_z_5s r 2 h18)
    (cut3_2_z_8s r 0 h13)
    (cut3_0_z_us r 0 2 h28)
    (cut3_9_z_us r 0 3 h22)
    (cut3_5_z_9s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut9_2_z_up r 3 8 h30)
    (cut9_0_z_up r 3 2 h29)
    (cut9_3_z_up r 3 0 h31)
    (cut9_5_z_up r 3 9 h33)
    (cut9_8_z_up r 3 5 h34)
    (cut5_2_9_8s r h6)
    (cut5_0_9_us r 2 h15)
    (cut5_3_9_us r 0 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_8_9_us r 5 h8)
    (cut8_2_z_us r 5 8 h26)
    (cut8_0_z_us r 5 2 h27)
    (cut8_3_z_us r 5 0 h24)
    (cut8_9_z_up r 5 3 h35)
    (cut8_5_z_9p r 5 h32)

theorem seed29916 (r : Model) : Yes (asgn r) (seeds 29916) :=
  moveClause r 29916 (sparseMask 0x9300dd01aa01c003d003e2042304d804ea07bb084a0856087308ee08f60913093d0968096e09d10ac10b113089308f3153315731713179318131b131b531b7327732793293377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7401 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6628 r) rfl
  let h16 := neg h (eq6615 r) rfl
  let h17 := neg h (eq6613 r) rfl
  let h18 := neg h (eq6515 r) rfl
  let h19 := neg h (eq6512 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 3 9 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_7_us r 2 h18)
    (cut2_3_7_us r 0 h17)
    (cut2_9_7_us r 3 h13)
    (cut2_8_7_9s r h6)
    (cut2_7_z_8s r 7 h12)
    (cut0_2_z_7s r 2 h19)
    (cut0_3_z_us r 2 0 h22)
    (cut0_9_z_us r 2 3 h21)
    (cut0_8_z_9s r 2 h10)
    (cut0_7_z_8s r 2 h15)
    (cut3_2_z_7s r 0 h16)
    (cut3_0_z_us r 0 2 h23)
    (cut3_9_z_us r 0 3 h20)
    (cut3_8_z_9s r 0 h7)
    (cut3_7_z_8s r 0 h9)
    (cut9_2_z_up r 3 7 h27)
    (cut9_0_z_up r 3 2 h25)
    (cut9_3_z_up r 3 0 h29)
    (cut9_8_z_up r 3 9 h33)
    (cut9_7_z_up r 3 8 h31)
    (cut8_2_9_up r 7 h26)
    (cut8_0_9_up r 2 h24)
    (cut8_3_9_up r 0 h28)
    (cut8_9_z_up r 9 3 h35)
    (cut8_7_9_up r 8 h30)
    (cut7_2_8_us r 7 h11)
    (cut7_0_8_us r 2 h14)
    (cut7_3_8_us r 0 h8)
    (cut7_9_8_up r 3 h34)
    (cut7_8_z_9p r 8 h32)

theorem seed29917 (r : Model) : Yes (asgn r) (seeds 29917) :=
  moveClause r 29917 (sparseMask 0x9700dd01a601c003ce03e2042304d604ea08790913093d098109d10ac10b113095309b3191319531bd31bf31f53225329532ab3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6521 r) rfl
  let h16 := neg h (eq6518 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq630 r) rfl
  sixTest r.q 2 0 3 9 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h15)
    (cut2_3_8_us r 0 h14)
    (cut2_9_8_us r 3 h12)
    (cut2_10_8_9s r h6)
    (cut2_8_z_10s r 8 h9)
    (cut0_2_z_8s r 2 h16)
    (cut0_3_z_us r 2 0 h19)
    (cut0_9_z_us r 2 3 h18)
    (cut0_10_z_9s r 2 h10)
    (cut0_8_z_10s r 2 h11)
    (cut3_2_z_8s r 0 h13)
    (cut3_0_z_us r 0 2 h20)
    (cut3_9_z_us r 0 3 h17)
    (cut3_10_z_9s r 0 h8)
    (cut3_8_z_10s r 0 h7)
    (cut9_2_z_up r 3 8 h24)
    (cut9_0_z_up r 3 2 h22)
    (cut9_3_z_up r 3 0 h26)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_2_z_up r 9 8)
    (cut10_0_z_up r 9 2)
    (cut10_3_z_up r 9 0)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_2_10_up r 8 h23)
    (cut8_0_10_up r 2 h21)
    (cut8_3_10_up r 0 h25)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed29918 (r : Model) : Yes (asgn r) (seeds 29918) :=
  moveClause r 29918 (sparseMask 0x9700dd01ab03d1042304d9062106be0865098509a909bf09d009d10ac10b153095309b30f530f93107310f3191319531c53237329f32a13397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6568 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6521 r) rfl
  let h20 := neg h (eq6518 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 3 10 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h19)
    (cut2_3_8_us r 0 h14)
    (cut2_10_8_us r 3 h12)
    (cut2_5_8_10s r h7)
    (cut2_8_z_5s r 8 h17)
    (cut0_2_z_8s r 2 h20)
    (cut0_3_z_us r 2 0 h25)
    (cut0_10_z_us r 2 3 h23)
    (cut0_5_z_10s r 2 h16)
    (cut0_8_z_5s r 2 h18)
    (cut3_2_z_8s r 0 h13)
    (cut3_0_z_us r 0 2 h28)
    (cut3_10_z_us r 0 3 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut10_2_z_up r 3 8)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_2_10_8s r h6)
    (cut5_0_10_us r 2 h15)
    (cut5_3_10_us r 0 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_2_z_us r 5 8 h26)
    (cut8_0_z_us r 5 2 h27)
    (cut8_3_z_us r 5 0 h24)
    (cut8_10_z_up r 5 3 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29919 (r : Model) : Yes (asgn r) (seeds 29919) :=
  moveClause r 29919 (sparseMask 0x8f00dd042306f9090f098509a909d10ac10b15307d308331133117313d3145314d31e131e531f3328b328d32ad340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7286 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq6606 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6583 r) rfl
  let h19 := neg h (eq6581 r) rfl
  let h20 := neg h (eq6509 r) rfl
  let h21 := neg h (eq6506 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  sixTest r.q 2 0 3 10 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_6_us r 2 h20)
    (cut2_3_6_us r 0 h19)
    (cut2_10_6_us r 3 h15)
    (cut2_9_6_10s r h6)
    (cut2_6_z_9s r 6 h14)
    (cut0_2_z_6s r 2 h21)
    (cut0_3_z_us r 2 0 h24)
    (cut0_10_z_us r 2 3 h23)
    (cut0_9_z_10s r 2 h12)
    (cut0_6_z_9s r 2 h17)
    (cut3_2_z_6s r 0 h18)
    (cut3_0_z_us r 0 2 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_9_z_10s r 0 h9)
    (cut3_6_z_9s r 0 h11)
    (cut10_2_z_up r 3 6)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut9_2_10_up r 6)
    (cut9_0_10_up r 2)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut6_2_9_us r 6 h13)
    (cut6_0_9_us r 2 h16)
    (cut6_3_9_us r 0 h10)
    (cut6_10_9_us r 3 h8)
    (cut6_9_z_10s r 9 h7)

end ElevenFiveSAT
