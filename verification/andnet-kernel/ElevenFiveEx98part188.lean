import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed30080 (r : Model) : Yes (asgn r) (seeds 30080) :=
  moveClause r 30080 (sparseMask 0x6900d1018f01aa01c0020102af02c202d404d804ea07cb07df084a0856087308ee08f609050969096e0a4f0ac30c0b3097309d317d317f318f319331b731ef327732793293379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6522 r) rfl
  let h17 := neg h (eq6519 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq354 r) rfl
  let h28 := pos h (eq363 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 1 0 7 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_8_us r 3 h12)
    (cut3_0_8_us r 1 h16)
    (cut3_7_8_us r 0 h9)
    (cut3_9_8_7s r h6)
    (cut3_8_z_9s r 8 h7)
    (cut1_3_z_8s r 3 h13)
    (cut1_0_z_us r 3 1 h24)
    (cut1_7_z_us r 3 0 h19)
    (cut1_9_z_7s r 3 h14)
    (cut1_8_z_9s r 3 h10)
    (cut0_3_z_8s r 1 h17)
    (cut0_1_z_us r 1 3 h22)
    (cut0_7_z_us r 1 0 h20)
    (cut0_9_z_7s r 1 h15)
    (cut0_8_z_9s r 1 h11)
    (cut7_3_z_8s r 0 h8)
    (cut7_1_z_us r 0 3 h21)
    (cut7_0_z_us r 0 1 h23)
    (cut7_9_z_us r 0 7 h18)
    (cut7_8_z_9p r 0 h33)
    (cut9_3_z_up r 7 8 h30)
    (cut9_1_z_up r 7 3 h28)
    (cut9_0_z_up r 7 1 h26)
    (cut9_7_z_up r 7 0 h32)
    (cut9_8_z_up r 7 9 h34)
    (cut8_3_9_up r 8 h29)
    (cut8_1_9_up r 3 h27)
    (cut8_0_9_up r 1 h25)
    (cut8_7_9_up r 0 h31)
    (cut8_9_z_up r 9 7 h35)

theorem seed30081 (r : Model) : Yes (asgn r) (seeds 30081) :=
  moveClause r 30081 (sparseMask 0x6900d1018f01a6020102af02c004d607cb07df0848087908ec097909cd09d00a4f0ac30c0b3097309d31873189318f319331bf32233277327932ab37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6522 r) rfl
  let h17 := neg h (eq6519 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  let h25 := pos h (eq212 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 1 0 7 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_8_us r 3 h12)
    (cut3_0_8_us r 1 h16)
    (cut3_7_8_us r 0 h9)
    (cut3_10_8_7s r h6)
    (cut3_8_z_10s r 8 h7)
    (cut1_3_z_8s r 3 h13)
    (cut1_0_z_us r 3 1 h24)
    (cut1_7_z_us r 3 0 h19)
    (cut1_10_z_7s r 3 h14)
    (cut1_8_z_10s r 3 h10)
    (cut0_3_z_8s r 1 h17)
    (cut0_1_z_us r 1 3 h22)
    (cut0_7_z_us r 1 0 h20)
    (cut0_10_z_7s r 1 h15)
    (cut0_8_z_10s r 1 h11)
    (cut7_3_z_8s r 0 h8)
    (cut7_1_z_us r 0 3 h21)
    (cut7_0_z_us r 0 1 h23)
    (cut7_10_z_us r 0 7 h18)
    (cut7_8_z_10p r 0 h29)
    (cut10_3_z_up r 7 8)
    (cut10_1_z_up r 7 3)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h27)
    (cut8_1_10_up r 3 h26)
    (cut8_0_10_up r 1 h25)
    (cut8_7_10_up r 0 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed30082 (r : Model) : Yes (asgn r) (seeds 30082) :=
  moveClause r 30082 (sparseMask 0x6900cd01ab01c0020102c302d404d904ea07c1084a0856087d088f08ee08f609090968096e0a4f0ac30c4d308b309131513155317b318331b931bb31e731eb3261328f3291379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq6614 r) rfl
  let h17 := neg h (eq6612 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq258 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq54 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq363 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 1 0 8 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h16)
    (cut3_0_7_us r 1 h18)
    (cut3_8_7_us r 0 h9)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h8)
    (cut1_3_z_7s r 3 h17)
    (cut1_0_z_us r 3 1 h26)
    (cut1_8_z_us r 3 0 h20)
    (cut1_9_z_8s r 3 h12)
    (cut1_7_z_9s r 3 h11)
    (cut0_3_z_7s r 1 h19)
    (cut0_1_z_us r 1 3 h24)
    (cut0_8_z_us r 1 0 h21)
    (cut0_9_z_8s r 1 h13)
    (cut0_7_z_9s r 1 h15)
    (cut8_3_z_us r 0 7 h22)
    (cut8_1_z_us r 0 3 h23)
    (cut8_0_z_us r 0 1 h25)
    (cut8_9_z_up r 0 8 h35)
    (cut8_7_z_9p r 0 h30)
    (cut9_3_z_up r 8 7 h29)
    (cut9_1_z_up r 8 3 h28)
    (cut9_0_z_up r 8 1 h27)
    (cut9_8_z_up r 8 0 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_3_9_us r 7 h7)
    (cut7_1_9_us r 3 h10)
    (cut7_0_9_us r 1 h14)
    (cut7_8_9_up r 0 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed30083 (r : Model) : Yes (asgn r) (seeds 30083) :=
  moveClause r 30083 (sparseMask 0x6900d501ab020102c304d8087d088f090f097d09d00a4f0ac30c4d30a330a931c131c331c731cb31f33227329332ad3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6528 r) rfl
  let h16 := neg h (eq6525 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := neg h (eq54 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 3 1 0 8 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_9_us r 3 h11)
    (cut3_0_9_us r 1 h15)
    (cut3_8_9_us r 0 h8)
    (cut3_10_9_8s r h6)
    (cut3_9_z_10s r 9 h7)
    (cut1_3_z_9s r 3 h12)
    (cut1_0_z_us r 3 1 h22)
    (cut1_8_z_us r 3 0 h17)
    (cut1_10_z_8s r 3 h13)
    (cut1_9_z_10s r 3 h9)
    (cut0_3_z_9s r 1 h16)
    (cut0_1_z_us r 1 3 h20)
    (cut0_8_z_us r 1 0 h18)
    (cut0_10_z_8s r 1 h14)
    (cut0_9_z_10s r 1 h10)
    (cut8_3_z_9p r 0 h23)
    (cut8_1_z_us r 0 3 h19)
    (cut8_0_z_us r 0 1 h21)
    (cut8_10_z_up r 0 8 h24)
    (cut8_9_z_10p r 0)
    (cut10_3_z_up r 8 9)
    (cut10_1_z_up r 8 3)
    (cut10_0_z_up r 8 1)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_1_10_up r 3)
    (cut9_0_10_up r 1)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)

theorem seed30084 (r : Model) : Yes (asgn r) (seeds 30084) :=
  moveClause r 30084 (sparseMask 0x6900cd018f01c0020102af02d404c504ea06f9079e07b5085609130921096109690a4f0ac30c8d308b3091312b312d313d31453151315531df31e33249326333f933fb37ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7426 r) rfl
  let h7 := neg h (eq7425 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6606 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6516 r) rfl
  let h21 := neg h (eq6513 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1170 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq345 r) rfl
  let h28 := neg h (eq258 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq54 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 1 0 9 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_1_7_us r 3 h14)
    (cut3_0_7_us r 1 h20)
    (cut3_9_7_us r 0 h10)
    (cut3_6_7_9s r h7)
    (cut3_7_z_6s r 7 h11)
    (cut1_3_z_7s r 3 h15)
    (cut1_0_z_us r 3 1 h30)
    (cut1_9_z_us r 3 0 h24)
    (cut1_6_z_9s r 3 h13)
    (cut1_7_z_6s r 3 h18)
    (cut0_3_z_7s r 1 h21)
    (cut0_1_z_us r 1 3 h28)
    (cut0_9_z_us r 1 0 h25)
    (cut0_6_z_9s r 1 h17)
    (cut0_7_z_6s r 1 h19)
    (cut9_3_z_up r 0 7 h33)
    (cut9_1_z_up r 0 3 h32)
    (cut9_0_z_up r 0 1 h31)
    (cut9_6_z_up r 0 9 h34)
    (cut9_7_z_up r 0 6 h35)
    (cut6_3_9_7s r h6)
    (cut6_1_9_us r 3 h12)
    (cut6_0_9_us r 1 h16)
    (cut6_9_z_us r 9 0 h23)
    (cut6_7_9_us r 6 h9)
    (cut7_3_z_us r 6 7 h26)
    (cut7_1_z_us r 6 3 h27)
    (cut7_0_z_us r 6 1 h29)
    (cut7_9_z_us r 6 0 h22)
    (cut7_6_z_9s r 6 h8)

theorem seed30085 (r : Model) : Yes (asgn r) (seeds 30085) :=
  moveClause r 30085 (sparseMask 0x6900d101ab01c0020102c302d404d904ea06f90790079e086908f6091309210961096e0a4f0ac30c8d3097309d31353137313d3145318f319331df31e3324b327b33ff385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7516 r) rfl
  let h7 := neg h (eq7515 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6602 r) rfl
  let h17 := neg h (eq6599 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6522 r) rfl
  let h20 := neg h (eq6519 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1170 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq258 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq54 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 1 0 9 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_1_8_us r 3 h13)
    (cut3_0_8_us r 1 h19)
    (cut3_9_8_us r 0 h9)
    (cut3_6_8_9s r h7)
    (cut3_8_z_6s r 8 h10)
    (cut1_3_z_8s r 3 h14)
    (cut1_0_z_us r 3 1 h28)
    (cut1_9_z_us r 3 0 h22)
    (cut1_6_z_9s r 3 h12)
    (cut1_8_z_6s r 3 h17)
    (cut0_3_z_8s r 1 h20)
    (cut0_1_z_us r 1 3 h26)
    (cut0_9_z_us r 1 0 h23)
    (cut0_6_z_9s r 1 h16)
    (cut0_8_z_6s r 1 h18)
    (cut9_3_z_up r 0 8 h31)
    (cut9_1_z_up r 0 3 h30)
    (cut9_0_z_up r 0 1 h29)
    (cut9_6_z_up r 0 9 h33)
    (cut9_8_z_up r 0 6 h34)
    (cut6_3_9_8s r h6)
    (cut6_1_9_us r 3 h11)
    (cut6_0_9_us r 1 h15)
    (cut6_9_z_us r 9 0 h21)
    (cut6_8_9_us r 6 h8)
    (cut8_3_z_us r 6 8 h24)
    (cut8_1_z_us r 6 3 h25)
    (cut8_0_z_us r 6 1 h27)
    (cut8_9_z_up r 6 0 h35)
    (cut8_6_z_9p r 6 h32)

theorem seed30086 (r : Model) : Yes (asgn r) (seeds 30086) :=
  moveClause r 30086 (sparseMask 0x6900cd01aa01c0020102c202d404d804ea07bb084a0856087308ee08f6091309210968096e0a4f0ac30c8d308b3091315131553171317931af31b331b731ef32633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6628 r) rfl
  let h16 := neg h (eq6614 r) rfl
  let h17 := neg h (eq6612 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq54 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq354 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 1 0 9 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h16)
    (cut3_0_7_us r 1 h18)
    (cut3_9_7_us r 0 h9)
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h8)
    (cut1_3_z_7s r 3 h17)
    (cut1_0_z_us r 3 1 h23)
    (cut1_9_z_us r 3 0 h20)
    (cut1_8_z_9s r 3 h10)
    (cut1_7_z_8s r 3 h13)
    (cut0_3_z_7s r 1 h19)
    (cut0_1_z_us r 1 3 h22)
    (cut0_9_z_us r 1 0 h21)
    (cut0_8_z_9s r 1 h11)
    (cut0_7_z_8s r 1 h15)
    (cut9_3_z_up r 0 7 h29)
    (cut9_1_z_up r 0 3 h27)
    (cut9_0_z_up r 0 1 h25)
    (cut9_8_z_up r 0 9 h33)
    (cut9_7_z_up r 0 8 h31)
    (cut8_3_9_up r 7 h28)
    (cut8_1_9_up r 3 h26)
    (cut8_0_9_up r 1 h24)
    (cut8_9_z_up r 9 0 h35)
    (cut8_7_9_up r 8 h30)
    (cut7_3_8_us r 7 h7)
    (cut7_1_8_us r 3 h12)
    (cut7_0_8_us r 1 h14)
    (cut7_9_8_up r 0 h34)
    (cut7_8_z_9p r 8 h32)

theorem seed30087 (r : Model) : Yes (asgn r) (seeds 30087) :=
  moveClause r 30087 (sparseMask 0x6900d101a601c0020102c002d404d604ea08790913092109810a4f0ac30c8d3097309d318f319331bf31f531f73223327b32ab3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6522 r) rfl
  let h16 := neg h (eq6519 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq630 r) rfl
  sixTest r.q 3 1 0 9 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_8_us r 3 h13)
    (cut3_0_8_us r 1 h15)
    (cut3_9_8_us r 0 h8)
    (cut3_10_8_9s r h6)
    (cut3_8_z_10s r 8 h7)
    (cut1_3_z_8s r 3 h14)
    (cut1_0_z_us r 3 1 h20)
    (cut1_9_z_us r 3 0 h17)
    (cut1_10_z_9s r 3 h10)
    (cut1_8_z_10s r 3 h9)
    (cut0_3_z_8s r 1 h16)
    (cut0_1_z_us r 1 3 h19)
    (cut0_9_z_us r 1 0 h18)
    (cut0_10_z_9s r 1 h11)
    (cut0_8_z_10s r 1 h12)
    (cut9_3_z_up r 0 8 h26)
    (cut9_1_z_up r 0 3 h24)
    (cut9_0_z_up r 0 1 h22)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut10_3_z_up r 9 8)
    (cut10_1_z_up r 9 3)
    (cut10_0_z_up r 9 1)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut8_3_10_up r 8 h25)
    (cut8_1_10_up r 3 h23)
    (cut8_0_10_up r 1 h21)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)

theorem seed30088 (r : Model) : Yes (asgn r) (seeds 30088) :=
  moveClause r 30088 (sparseMask 0x6900cd020107c1090f09660985099109ca0a4f0ac30ccb308b309131513155317b318331e731eb31f332273265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7436 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq6614 r) rfl
  let h17 := neg h (eq6612 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1226 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq54 r) rfl
  let h24 := pos h (eq1204 r) rfl
  let h25 := pos h (eq1254 r) rfl
  sixTest r.q 3 1 0 10 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h16)
    (cut3_0_7_us r 1 h18)
    (cut3_10_7_us r 0 h9)
    (cut3_9_7_10s r h6)
    (cut3_7_z_9s r 7 h8)
    (cut1_3_z_7s r 3 h17)
    (cut1_0_z_us r 3 1 h23)
    (cut1_10_z_us r 3 0 h20)
    (cut1_9_z_10s r 3 h10)
    (cut1_7_z_9s r 3 h13)
    (cut0_3_z_7s r 1 h19)
    (cut0_1_z_us r 1 3 h22)
    (cut0_10_z_us r 1 0 h21)
    (cut0_9_z_10s r 1 h11)
    (cut0_7_z_9s r 1 h15)
    (cut10_3_z_up r 0 7)
    (cut10_1_z_up r 0 3)
    (cut10_0_z_up r 0 1)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut9_3_10_up r 7)
    (cut9_1_10_up r 3)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)
    (cut9_7_10_up r 9)
    (cut7_3_9_us r 7 h7)
    (cut7_1_9_us r 3 h12)
    (cut7_0_9_us r 1 h14)
    (cut7_10_9_up r 0 h25)
    (cut7_9_z_10p r 9 h24)

theorem seed30089 (r : Model) : Yes (asgn r) (seeds 30089) :=
  moveClause r 30089 (sparseMask 0xc50267029904af054705b106210719075b097509c70a0d0ac30b5930cf30d3314b320b320f322f32313233329f32a132c332f332f5334d338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6725 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6707 r) rfl
  let h19 := neg h (eq6705 r) rfl
  let h20 := neg h (eq6609 r) rfl
  let h21 := neg h (eq6549 r) rfl
  let h22 := neg h (eq6547 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq677 r) rfl
  let h28 := neg h (eq601 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq309 r) rfl
  sixTest r.q 3 1 4 6 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_5_us r 3 h21)
    (cut3_4_5_us r 1 h17)
    (cut3_6_5_us r 4 h15)
    (cut3_10_5_6s r h6)
    (cut3_5_z_10s r 5 h14)
    (cut1_3_z_5s r 3 h22)
    (cut1_4_z_us r 3 1 h27)
    (cut1_6_z_us r 3 4 h25)
    (cut1_10_z_6s r 3 h20)
    (cut1_5_z_10s r 3 h19)
    (cut4_3_z_5s r 1 h16)
    (cut4_1_z_us r 1 3 h30)
    (cut4_6_z_us r 1 4 h24)
    (cut4_10_z_6s r 1 h12)
    (cut4_5_z_10s r 1 h11)
    (cut6_3_z_us r 4 5 h28)
    (cut6_1_z_us r 4 3 h29)
    (cut6_4_z_us r 4 1 h26)
    (cut6_10_z_us r 4 6 h23)
    (cut6_5_z_10s r 4 h7)
    (cut10_3_z_up r 6 5)
    (cut10_1_z_up r 6 3)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)
    (cut10_5_z_up r 6 10)
    (cut5_3_10_us r 5 h13)
    (cut5_1_10_us r 3 h18)
    (cut5_4_10_us r 1 h10)
    (cut5_6_10_us r 4 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed30090 (r : Model) : Yes (asgn r) (seeds 30090) :=
  moveClause r 30090 (sparseMask 0xd1026702af02c202d404d804ea054705c705da05ec07df081b084a0856087308ee08f609050969096e0a0d0ac30b63317f318f319331ef326b326d32773279329332cf32ef379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq6635 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq677 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq309 r) rfl
  let h25 := pos h (eq354 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq621 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq750 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 1 4 7 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_8_us r 3 h15)
    (cut3_4_8_us r 1 h13)
    (cut3_7_8_us r 4 h11)
    (cut3_9_8_7s r h6)
    (cut3_8_z_9s r 8 h9)
    (cut1_3_z_8s r 3 h16)
    (cut1_4_z_us r 3 1 h22)
    (cut1_7_z_us r 3 4 h20)
    (cut1_9_z_7s r 3 h17)
    (cut1_8_z_9s r 3 h14)
    (cut4_3_z_8s r 1 h12)
    (cut4_1_z_us r 1 3 h24)
    (cut4_7_z_us r 1 4 h19)
    (cut4_9_z_7s r 1 h8)
    (cut4_8_z_9s r 1 h7)
    (cut7_3_z_8s r 4 h10)
    (cut7_1_z_us r 4 3 h23)
    (cut7_4_z_us r 4 1 h21)
    (cut7_9_z_us r 4 7 h18)
    (cut7_8_z_9p r 4 h33)
    (cut9_3_z_up r 7 8 h28)
    (cut9_1_z_up r 7 3 h26)
    (cut9_4_z_up r 7 1 h30)
    (cut9_7_z_up r 7 4 h32)
    (cut9_8_z_up r 7 9 h34)
    (cut8_3_9_up r 8 h27)
    (cut8_1_9_up r 3 h25)
    (cut8_4_9_up r 1 h29)
    (cut8_7_9_up r 4 h31)
    (cut8_9_z_up r 9 7 h35)

theorem seed30091 (r : Model) : Yes (asgn r) (seeds 30091) :=
  moveClause r 30091 (sparseMask 0xc5026702c304d9054705db060f06c107bb084b088f08c508ef0a0d0ac30b6b30cf30d33161316531af31b3322f323132373259325b327932c532c732db32dd33573369336b35b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7172 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6760 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6727 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6661 r) rfl
  let h21 := neg h (eq6659 r) rfl
  let h22 := neg h (eq6622 r) rfl
  let h23 := neg h (eq6620 r) rfl
  let h24 := neg h (eq6549 r) rfl
  let h25 := neg h (eq6547 r) rfl
  let h26 := neg h (eq1145 r) rfl
  let h27 := neg h (eq1124 r) rfl
  let h28 := neg h (eq1097 r) rfl
  let h29 := neg h (eq1063 r) rfl
  let h30 := neg h (eq866 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq677 r) rfl
  let h33 := neg h (eq622 r) rfl
  let h34 := neg h (eq355 r) rfl
  let h35 := neg h (eq309 r) rfl
  sixTest r.q 3 1 4 8 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_5_us r 3 h24)
    (cut3_4_5_us r 1 h19)
    (cut3_8_5_us r 4 h17)
    (cut3_7_5_8s r h6)
    (cut3_5_z_7s r 5 h16)
    (cut1_3_z_5s r 3 h25)
    (cut1_4_z_us r 3 1 h32)
    (cut1_8_z_us r 3 4 h28)
    (cut1_7_z_8s r 3 h21)
    (cut1_5_z_7s r 3 h23)
    (cut4_3_z_5s r 1 h18)
    (cut4_1_z_us r 1 3 h35)
    (cut4_8_z_us r 1 4 h27)
    (cut4_7_z_8s r 1 h11)
    (cut4_5_z_7s r 1 h13)
    (cut8_3_z_us r 4 5 h33)
    (cut8_1_z_us r 4 3 h34)
    (cut8_4_z_us r 4 1 h31)
    (cut8_7_z_us r 4 8 h29)
    (cut8_5_z_us r 4 7 h30)
    (cut7_3_8_us r 5 h14)
    (cut7_1_8_us r 3 h20)
    (cut7_4_8_us r 1 h10)
    (cut7_8_z_us r 8 4 h26)
    (cut7_5_8_us r 7 h7)
    (cut5_3_7_us r 5 h15)
    (cut5_1_7_us r 3 h22)
    (cut5_4_7_us r 1 h12)
    (cut5_8_7_us r 4 h9)
    (cut5_7_z_8s r 7 h8)

theorem seed30092 (r : Model) : Yes (asgn r) (seeds 30092) :=
  moveClause r 30092 (sparseMask 0xc502af04c5051505c7062107df081b099109bf09cd0a370ac30b7530cf30d33159315d320b320f3235323b329f32a132d133913393359f35a137db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq7164 r) rfl
  let h9 := neg h (eq7163 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6729 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq6707 r) rfl
  let h18 := neg h (eq6705 r) rfl
  let h19 := neg h (eq6618 r) rfl
  let h20 := neg h (eq6616 r) rfl
  let h21 := neg h (eq6549 r) rfl
  let h22 := neg h (eq6547 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq1226 r) rfl
  let h26 := neg h (eq1039 r) rfl
  let h27 := neg h (eq1009 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 3 1 7 4 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_5_us r 3 h21)
    (cut3_7_5_us r 1 h16)
    (cut3_4_5_7s r h9)
    (cut3_10_5_us r 4 h15)
    (cut3_5_z_10s r 5 h14)
    (cut1_3_z_5s r 3 h22)
    (cut1_7_z_us r 3 1 h27)
    (cut1_4_z_7s r 3 h20)
    (cut1_10_z_us r 3 4 h25)
    (cut1_5_z_10s r 3 h18)
    (cut7_3_z_us r 1 5 h29)
    (cut7_1_z_us r 1 3 h30)
    (cut7_4_z_us r 1 7 h28)
    (cut7_10_z_us r 1 4 h23)
    (cut7_5_z_10s r 1 h10)
    (cut4_3_7_5s r h8)
    (cut4_1_7_us r 3 h19)
    (cut4_7_z_us r 7 1 h26)
    (cut4_10_7_us r 4 h12)
    (cut4_5_7_10s r h7)
    (cut10_3_z_up r 4 5)
    (cut10_1_z_up r 4 3)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h13)
    (cut5_1_10_us r 3 h17)
    (cut5_7_10_us r 1 h11)
    (cut5_4_10_7s r h6)
    (cut5_10_z_us r 10 4 h24)

theorem seed30093 (r : Model) : Yes (asgn r) (seeds 30093) :=
  moveClause r 30093 (sparseMask 0xc902af04c5051505c706ff07df081b099109c709cd0a370ac30b75311131153159315d321332173249324f32a332a532d1340734093697369937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq7288 r) rfl
  let h9 := neg h (eq7287 r) rfl
  let h10 := neg h (eq6960 r) rfl
  let h11 := neg h (eq6959 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq6736 r) rfl
  let h17 := neg h (eq6711 r) rfl
  let h18 := neg h (eq6709 r) rfl
  let h19 := neg h (eq6618 r) rfl
  let h20 := neg h (eq6616 r) rfl
  let h21 := neg h (eq6582 r) rfl
  let h22 := neg h (eq6580 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq1226 r) rfl
  let h26 := neg h (eq1039 r) rfl
  let h27 := neg h (eq1009 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq345 r) rfl
  sixTest r.q 3 1 7 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_6_us r 3 h21)
    (cut3_7_6_us r 1 h16)
    (cut3_4_6_7s r h9)
    (cut3_10_6_us r 4 h15)
    (cut3_6_z_10s r 6 h14)
    (cut1_3_z_6s r 3 h22)
    (cut1_7_z_us r 3 1 h27)
    (cut1_4_z_7s r 3 h20)
    (cut1_10_z_us r 3 4 h25)
    (cut1_6_z_10s r 3 h18)
    (cut7_3_z_us r 1 6 h29)
    (cut7_1_z_us r 1 3 h30)
    (cut7_4_z_us r 1 7 h28)
    (cut7_10_z_us r 1 4 h23)
    (cut7_6_z_10s r 1 h10)
    (cut4_3_7_6s r h8)
    (cut4_1_7_us r 3 h19)
    (cut4_7_z_us r 7 1 h26)
    (cut4_10_7_us r 4 h12)
    (cut4_6_7_10s r h7)
    (cut10_3_z_up r 4 6)
    (cut10_1_z_up r 4 3)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h13)
    (cut6_1_10_us r 3 h17)
    (cut6_7_10_us r 1 h11)
    (cut6_4_10_7s r h6)
    (cut6_10_z_us r 10 4 h24)

theorem seed30094 (r : Model) : Yes (asgn r) (seeds 30094) :=
  moveClause r 30094 (sparseMask 0xc502d404ea052105ec06210921094b099109bf0a490ac30b7530cf30d331cf31d3320b320f3239323b329f32a132f1339b35b735b938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7578 r) rfl
  let h7 := neg h (eq7577 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6707 r) rfl
  let h17 := neg h (eq6705 r) rfl
  let h18 := neg h (eq6677 r) rfl
  let h19 := neg h (eq6675 r) rfl
  let h20 := neg h (eq6549 r) rfl
  let h21 := neg h (eq6547 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 3 1 9 4 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_5_us r 3 h20)
    (cut3_9_5_us r 1 h15)
    (cut3_4_5_9s r h9)
    (cut3_10_5_us r 4 h14)
    (cut3_5_z_10s r 5 h13)
    (cut1_3_z_5s r 3 h21)
    (cut1_9_z_us r 3 1 h25)
    (cut1_4_z_9s r 3 h19)
    (cut1_10_z_us r 3 4 h23)
    (cut1_5_z_10s r 3 h17)
    (cut9_3_z_up r 1 5 h27)
    (cut9_1_z_up r 1 3 h26)
    (cut9_4_z_up r 1 9 h28)
    (cut9_10_z_up r 1 4)
    (cut9_5_z_10p r 1)
    (cut4_3_9_5s r h8)
    (cut4_1_9_us r 3 h18)
    (cut4_9_z_us r 9 1 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_5_9_10s r h7)
    (cut10_3_z_up r 4 5)
    (cut10_1_z_up r 4 3)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h12)
    (cut5_1_10_us r 3 h16)
    (cut5_9_10_us r 1 h10)
    (cut5_4_10_9s r h6)
    (cut5_10_z_us r 10 4 h22)

theorem seed30095 (r : Model) : Yes (asgn r) (seeds 30095) :=
  moveClause r 30095 (sparseMask 0xcd02d404ea052105c205ec07c70921094b0966099109cd0a490ac30b753151315531cf31d3321b321f3263326532a732a932f137a337a538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7422 r) rfl
  let h8 := neg h (eq7421 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6677 r) rfl
  let h17 := neg h (eq6675 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 3 1 9 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h18)
    (cut3_9_7_us r 1 h13)
    (cut3_4_7_9s r h8)
    (cut3_10_7_us r 4 h12)
    (cut3_7_z_10s r 7 h11)
    (cut1_3_z_7s r 3 h19)
    (cut1_9_z_us r 3 1 h23)
    (cut1_4_z_9s r 3 h17)
    (cut1_10_z_us r 3 4 h21)
    (cut1_7_z_10s r 3 h15)
    (cut9_3_z_up r 1 7 h25)
    (cut9_1_z_up r 1 3 h24)
    (cut9_4_z_up r 1 9 h27)
    (cut9_10_z_up r 1 4)
    (cut9_7_z_10p r 1)
    (cut4_3_9_7s r h7)
    (cut4_1_9_us r 3 h16)
    (cut4_9_z_us r 9 1 h22)
    (cut4_10_9_us r 4 h9)
    (cut4_7_9_10s r h6)
    (cut10_3_z_up r 4 7)
    (cut10_1_z_up r 4 3)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h10)
    (cut7_1_10_us r 3 h14)
    (cut7_9_10_up r 1 h28)
    (cut7_4_10_9p r h26)
    (cut7_10_z_us r 10 4 h20)

theorem seed30096 (r : Model) : Yes (asgn r) (seeds 30096) :=
  moveClause r 30096 (sparseMask 0x6500cd018a01a602c304d907bb084b088f08ef0985099109cc09d00a4d0ac30c4d30ab30b13151315531af31b331bf3261326532773279342734293485) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq52 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6976 r) rfl
  let h8 := neg h (eq6975 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6667 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq6614 r) rfl
  let h17 := neg h (eq6612 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1226 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := pos h (eq198 r) rfl
  let h28 := pos h (eq212 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 1 10 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h16)
    (cut3_10_7_us r 1 h11)
    (cut3_0_7_10s r h7)
    (cut3_8_7_us r 0 h12)
    (cut3_7_z_8s r 7 h10)
    (cut1_3_z_7s r 3 h17)
    (cut1_10_z_us r 3 1 h20)
    (cut1_0_z_10s r 3 h18)
    (cut1_8_z_us r 3 0 h23)
    (cut1_7_z_8s r 3 h15)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)
    (cut10_0_z_up r 1 10)
    (cut10_8_z_up r 1 0)
    (cut10_7_z_up r 1 8)
    (cut0_3_10_7s r h8)
    (cut0_1_10_us r 3 h19)
    (cut0_10_z_us r 10 1 h21)
    (cut0_8_10_us r 0 h13)
    (cut0_7_10_8s r h6)
    (cut8_3_z_us r 0 7 h25)
    (cut8_1_z_us r 0 3 h26)
    (cut8_10_z_up r 0 1 h30)
    (cut8_0_z_10p r 0 h28)
    (cut8_7_z_us r 0 8 h24)
    (cut7_3_8_us r 7 h9)
    (cut7_1_8_us r 3 h14)
    (cut7_10_8_up r 1 h29)
    (cut7_0_8_10p r h27)
    (cut7_8_z_us r 8 0 h22)

theorem seed30097 (r : Model) : Yes (asgn r) (seeds 30097) :=
  moveClause r 30097 (sparseMask 0xc502d404ea0527061b06d009210957099109b50a4d0ac30b7130cf30d331d731db320332073239323b328732893301338735c335c538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7578 r) rfl
  let h7 := neg h (eq7577 r) rfl
  let h8 := neg h (eq7182 r) rfl
  let h9 := neg h (eq7181 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6703 r) rfl
  let h17 := neg h (eq6701 r) rfl
  let h18 := neg h (eq6681 r) rfl
  let h19 := neg h (eq6679 r) rfl
  let h20 := neg h (eq6549 r) rfl
  let h21 := neg h (eq6547 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 3 1 10 4 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_5_us r 3 h20)
    (cut3_10_5_us r 1 h14)
    (cut3_4_5_10s r h9)
    (cut3_9_5_us r 4 h15)
    (cut3_5_z_9s r 5 h13)
    (cut1_3_z_5s r 3 h21)
    (cut1_10_z_us r 3 1 h23)
    (cut1_4_z_10s r 3 h17)
    (cut1_9_z_us r 3 4 h25)
    (cut1_5_z_9s r 3 h19)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_5_z_up r 1 9)
    (cut4_3_10_5s r h8)
    (cut4_1_10_us r 3 h16)
    (cut4_10_z_us r 10 1 h22)
    (cut4_9_10_us r 4 h11)
    (cut4_5_10_9s r h7)
    (cut9_3_z_up r 4 5 h27)
    (cut9_1_z_up r 4 3 h26)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h28)
    (cut5_3_9_us r 5 h12)
    (cut5_1_9_us r 3 h18)
    (cut5_10_9_us r 1 h10)
    (cut5_4_9_10s r h6)
    (cut5_9_z_us r 9 4 h24)

theorem seed30098 (r : Model) : Yes (asgn r) (seeds 30098) :=
  moveClause r 30098 (sparseMask 0xa300c9014501c00315038f03e204ea0625065506d006f9079e08fd0957096109d10ad10b81307f308530ff310331133117313d314531e131e532453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7161 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6602 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6571 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq812 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 3 2 0 5 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h17)
    (cut3_0_6_us r 2 h21)
    (cut3_5_6_us r 0 h12)
    (cut3_9_6_5s r h6)
    (cut3_6_z_9s r 6 h10)
    (cut2_3_z_6s r 3 h18)
    (cut2_0_z_us r 3 2 h30)
    (cut2_5_z_us r 3 0 h25)
    (cut2_9_z_5s r 3 h19)
    (cut2_6_z_9s r 3 h14)
    (cut0_3_z_6s r 2 h22)
    (cut0_2_z_us r 2 3 h28)
    (cut0_5_z_us r 2 0 h26)
    (cut0_9_z_5s r 2 h20)
    (cut0_6_z_9s r 2 h16)
    (cut5_3_z_6s r 0 h11)
    (cut5_2_z_us r 0 3 h27)
    (cut5_0_z_us r 0 2 h29)
    (cut5_9_z_us r 0 5 h24)
    (cut5_6_z_9s r 0 h8)
    (cut9_3_z_up r 5 6 h33)
    (cut9_2_z_up r 5 3 h32)
    (cut9_0_z_up r 5 2 h31)
    (cut9_5_z_up r 5 0 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut6_3_9_us r 6 h9)
    (cut6_2_9_us r 3 h13)
    (cut6_0_9_us r 2 h15)
    (cut6_5_9_us r 0 h7)
    (cut6_9_z_us r 9 5 h23)

theorem seed30099 (r : Model) : Yes (asgn r) (seeds 30099) :=
  moveClause r 30099 (sparseMask 0xa300c901450315038f0625065506ff097109bf09c709d10ad10b81307f30853109310d311331173147314f321532193245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6607 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq6578 r) rfl
  let h20 := neg h (eq6576 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq812 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 3 2 0 5 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h17)
    (cut3_0_6_us r 2 h21)
    (cut3_5_6_us r 0 h12)
    (cut3_10_6_5s r h6)
    (cut3_6_z_10s r 6 h10)
    (cut2_3_z_6s r 3 h18)
    (cut2_0_z_us r 3 2 h30)
    (cut2_5_z_us r 3 0 h25)
    (cut2_10_z_5s r 3 h19)
    (cut2_6_z_10s r 3 h14)
    (cut0_3_z_6s r 2 h22)
    (cut0_2_z_us r 2 3 h28)
    (cut0_5_z_us r 2 0 h26)
    (cut0_10_z_5s r 2 h20)
    (cut0_6_z_10s r 2 h16)
    (cut5_3_z_6s r 0 h11)
    (cut5_2_z_us r 0 3 h27)
    (cut5_0_z_us r 0 2 h29)
    (cut5_10_z_us r 0 5 h24)
    (cut5_6_z_10s r 0 h8)
    (cut10_3_z_up r 5 6)
    (cut10_2_z_up r 5 3)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut6_3_10_us r 6 h9)
    (cut6_2_10_us r 3 h13)
    (cut6_0_10_us r 2 h15)
    (cut6_5_10_us r 0 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed30100 (r : Model) : Yes (asgn r) (seeds 30100) :=
  moveClause r 30100 (sparseMask 0xa300cd016d018f031503a703bd04c50609069b06af0703072f076f078107b1083d09d10ad10bc7308b309130df30e730eb30ef31233127315331573235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6516 r) rfl
  let h21 := neg h (eq6513 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 2 0 6 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_2_7_us r 3 h12)
    (cut3_0_7_us r 2 h20)
    (cut3_6_7_us r 0 h10)
    (cut3_5_7_6s r h7)
    (cut3_7_z_5s r 7 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_0_z_us r 3 2 h35)
    (cut2_6_z_us r 3 0 h25)
    (cut2_5_z_6s r 3 h15)
    (cut2_7_z_5s r 3 h16)
    (cut0_3_z_7s r 2 h21)
    (cut0_2_z_us r 2 3 h32)
    (cut0_6_z_us r 2 0 h26)
    (cut0_5_z_6s r 2 h19)
    (cut0_7_z_5s r 2 h17)
    (cut6_3_z_7s r 0 h9)
    (cut6_2_z_us r 0 3 h31)
    (cut6_0_z_us r 0 2 h34)
    (cut6_5_z_us r 0 6 h28)
    (cut6_7_z_us r 0 5 h22)
    (cut5_3_6_7s r h6)
    (cut5_2_6_us r 3 h14)
    (cut5_0_6_us r 2 h18)
    (cut5_6_z_us r 6 0 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_3_z_us r 5 7 h29)
    (cut7_2_z_us r 5 3 h30)
    (cut7_0_z_us r 5 2 h33)
    (cut7_6_z_us r 5 0 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed30101 (r : Model) : Yes (asgn r) (seeds 30101) :=
  moveClause r 30101 (sparseMask 0xa300c9016d018f031503a703bd04af04c5060f06af06e7078107cb07f3082d083d09d10ad10c0b307f308530e130e530e930f131133117316331673233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6564 r) rfl
  let h17 := neg h (eq6560 r) rfl
  let h18 := neg h (eq6558 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1019 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 2 0 7 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_2_6_us r 3 h14)
    (cut3_0_6_us r 2 h20)
    (cut3_7_6_us r 0 h10)
    (cut3_5_6_7s r h7)
    (cut3_6_z_5s r 6 h11)
    (cut2_3_z_6s r 3 h15)
    (cut2_0_z_us r 3 2 h35)
    (cut2_7_z_us r 3 0 h24)
    (cut2_5_z_7s r 3 h13)
    (cut2_6_z_5s r 3 h18)
    (cut0_3_z_6s r 2 h21)
    (cut0_2_z_us r 2 3 h32)
    (cut0_7_z_us r 2 0 h25)
    (cut0_5_z_7s r 2 h17)
    (cut0_6_z_5s r 2 h19)
    (cut7_3_z_us r 0 6 h28)
    (cut7_2_z_us r 0 3 h30)
    (cut7_0_z_us r 0 2 h33)
    (cut7_5_z_us r 0 7 h27)
    (cut7_6_z_us r 0 5 h26)
    (cut5_3_7_6s r h6)
    (cut5_2_7_us r 3 h12)
    (cut5_0_7_us r 2 h16)
    (cut5_7_z_us r 7 0 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_3_z_us r 5 6 h29)
    (cut6_2_z_us r 5 3 h31)
    (cut6_0_z_us r 5 2 h34)
    (cut6_7_z_us r 5 0 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed30102 (r : Model) : Yes (asgn r) (seeds 30102) :=
  moveClause r 30102 (sparseMask 0xa300d101ab01c0031503d103e204d904ea06f90790079e086908f60913092f0961096e09d10ad10c8d3097309d31353139313d31453191319531e131e5324b327b33ff385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7516 r) rfl
  let h7 := neg h (eq7515 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6602 r) rfl
  let h17 := neg h (eq6600 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6522 r) rfl
  let h20 := neg h (eq6519 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq490 r) rfl
  let h26 := neg h (eq396 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq83 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 0 9 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_2_8_us r 3 h13)
    (cut3_0_8_us r 2 h19)
    (cut3_9_8_us r 0 h9)
    (cut3_6_8_9s r h7)
    (cut3_8_z_6s r 8 h10)
    (cut2_3_z_8s r 3 h14)
    (cut2_0_z_us r 3 2 h28)
    (cut2_9_z_us r 3 0 h22)
    (cut2_6_z_9s r 3 h12)
    (cut2_8_z_6s r 3 h17)
    (cut0_3_z_8s r 2 h20)
    (cut0_2_z_us r 2 3 h26)
    (cut0_9_z_us r 2 0 h23)
    (cut0_6_z_9s r 2 h16)
    (cut0_8_z_6s r 2 h18)
    (cut9_3_z_up r 0 8 h31)
    (cut9_2_z_up r 0 3 h30)
    (cut9_0_z_up r 0 2 h29)
    (cut9_6_z_up r 0 9 h33)
    (cut9_8_z_up r 0 6 h34)
    (cut6_3_9_8s r h6)
    (cut6_2_9_us r 3 h11)
    (cut6_0_9_us r 2 h15)
    (cut6_9_z_us r 9 0 h21)
    (cut6_8_9_us r 6 h8)
    (cut8_3_z_us r 6 8 h24)
    (cut8_2_z_us r 6 3 h25)
    (cut8_0_z_us r 6 2 h27)
    (cut8_9_z_up r 6 0 h35)
    (cut8_6_z_9p r 6 h32)

theorem seed30103 (r : Model) : Yes (asgn r) (seeds 30103) :=
  moveClause r 30103 (sparseMask 0xc503bd03d104c504d9051b05db060f06af06c107f3082d084b08a108c508ef0aa90ad10b6330d130d5316331673199319d323532373259325b32db32dd335735ab35ad37c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7438 r) rfl
  let h7 := neg h (eq7437 r) rfl
  let h8 := neg h (eq7170 r) rfl
  let h9 := neg h (eq7169 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6809 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq6650 r) rfl
  let h18 := neg h (eq6648 r) rfl
  let h19 := neg h (eq6623 r) rfl
  let h20 := neg h (eq6621 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq1048 r) rfl
  let h28 := neg h (eq1019 r) rfl
  let h29 := neg h (eq866 r) rfl
  let h30 := neg h (eq857 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq622 r) rfl
  let h33 := neg h (eq612 r) rfl
  let h34 := neg h (eq490 r) rfl
  let h35 := neg h (eq480 r) rfl
  sixTest r.q 3 2 8 4 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h21)
    (cut3_8_5_us r 2 h15)
    (cut3_4_5_8s r h9)
    (cut3_7_5_us r 4 h16)
    (cut3_5_z_7s r 5 h14)
    (cut2_3_z_5s r 3 h22)
    (cut2_8_z_us r 3 2 h25)
    (cut2_4_z_8s r 3 h18)
    (cut2_7_z_us r 3 4 h28)
    (cut2_5_z_7s r 3 h20)
    (cut8_3_z_us r 2 5 h32)
    (cut8_2_z_us r 2 3 h34)
    (cut8_4_z_us r 2 8 h31)
    (cut8_7_z_us r 2 4 h26)
    (cut8_5_z_us r 2 7 h29)
    (cut4_3_8_5s r h8)
    (cut4_2_8_us r 3 h17)
    (cut4_8_z_us r 8 2 h24)
    (cut4_7_8_us r 4 h12)
    (cut4_5_8_7s r h7)
    (cut7_3_z_us r 4 5 h33)
    (cut7_2_z_us r 4 3 h35)
    (cut7_8_z_us r 4 2 h23)
    (cut7_4_z_8s r 4 h11)
    (cut7_5_z_us r 4 7 h30)
    (cut5_3_7_us r 5 h13)
    (cut5_2_7_us r 3 h19)
    (cut5_8_7_us r 2 h10)
    (cut5_4_7_8s r h6)
    (cut5_7_z_us r 7 4 h27)

theorem seed30104 (r : Model) : Yes (asgn r) (seeds 30104) :=
  moveClause r 30104 (sparseMask 0xc503d103e204d904ea051b05db05ec061b06c006d008a108c508f6092f0957096e0aa90ad10b7130d130d53199319d31d931dd323732393287328932df338335ab35ad38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7528 r) rfl
  let h7 := neg h (eq7527 r) rfl
  let h8 := neg h (eq7170 r) rfl
  let h9 := neg h (eq7169 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6682 r) rfl
  let h17 := neg h (eq6680 r) rfl
  let h18 := neg h (eq6650 r) rfl
  let h19 := neg h (eq6648 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 8 4 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_8_5_us r 2 h15)
    (cut3_4_5_8s r h9)
    (cut3_9_5_us r 4 h14)
    (cut3_5_z_9s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_8_z_us r 3 2 h25)
    (cut2_4_z_8s r 3 h19)
    (cut2_9_z_us r 3 4 h23)
    (cut2_5_z_9s r 3 h17)
    (cut8_3_z_us r 2 5 h27)
    (cut8_2_z_us r 2 3 h28)
    (cut8_4_z_us r 2 8 h26)
    (cut8_9_z_up r 2 4 h35)
    (cut8_5_z_9p r 2 h32)
    (cut4_3_8_5s r h8)
    (cut4_2_8_us r 3 h18)
    (cut4_8_z_us r 8 2 h24)
    (cut4_9_8_us r 4 h11)
    (cut4_5_8_9s r h7)
    (cut9_3_z_up r 4 5 h30)
    (cut9_2_z_up r 4 3 h29)
    (cut9_8_z_up r 4 2 h34)
    (cut9_4_z_up r 4 8 h31)
    (cut9_5_z_up r 4 9 h33)
    (cut5_3_9_us r 5 h12)
    (cut5_2_9_us r 3 h16)
    (cut5_8_9_us r 2 h10)
    (cut5_4_9_8s r h6)
    (cut5_9_z_us r 9 4 h22)

theorem seed30105 (r : Model) : Yes (asgn r) (seeds 30105) :=
  moveClause r 30105 (sparseMask 0xcd03d103e204d904ea051b05c605db05ec07c1084a085608a108c508ee08f6092f0969096e0aa90ad10b71315331573199319d31e931ed32613263328f329132df37933795387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq7414 r) rfl
  let h8 := neg h (eq7413 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq6650 r) rfl
  let h17 := neg h (eq6648 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq740 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 8 4 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_7_us r 3 h18)
    (cut3_8_7_us r 2 h13)
    (cut3_4_7_8s r h8)
    (cut3_9_7_us r 4 h12)
    (cut3_7_z_9s r 7 h11)
    (cut2_3_z_7s r 3 h19)
    (cut2_8_z_us r 3 2 h23)
    (cut2_4_z_8s r 3 h17)
    (cut2_9_z_us r 3 4 h21)
    (cut2_7_z_9s r 3 h15)
    (cut8_3_z_us r 2 7 h25)
    (cut8_2_z_us r 2 3 h26)
    (cut8_4_z_us r 2 8 h24)
    (cut8_9_z_up r 2 4 h35)
    (cut8_7_z_9p r 2 h31)
    (cut4_3_8_7s r h7)
    (cut4_2_8_us r 3 h16)
    (cut4_8_z_us r 8 2 h22)
    (cut4_9_8_us r 4 h9)
    (cut4_7_8_9s r h6)
    (cut9_3_z_up r 4 7 h28)
    (cut9_2_z_up r 4 3 h27)
    (cut9_8_z_up r 4 2 h34)
    (cut9_4_z_up r 4 8 h30)
    (cut9_7_z_up r 4 9 h32)
    (cut7_3_9_us r 7 h10)
    (cut7_2_9_us r 3 h14)
    (cut7_8_9_up r 2 h33)
    (cut7_4_9_8p r h29)
    (cut7_9_z_us r 9 4 h20)

theorem seed30106 (r : Model) : Yes (asgn r) (seeds 30106) :=
  moveClause r 30106 (sparseMask 0xc503d104d9051b05db062106be08a108c5099d09bf09d00aa90ad10b7530d130d53199319d320d32113237323b329f32a132e1339735ab35ad38833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7534 r) rfl
  let h7 := neg h (eq7533 r) rfl
  let h8 := neg h (eq7170 r) rfl
  let h9 := neg h (eq7169 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6650 r) rfl
  let h19 := neg h (eq6648 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 2 8 4 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_8_5_us r 2 h15)
    (cut3_4_5_8s r h9)
    (cut3_10_5_us r 4 h14)
    (cut3_5_z_10s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_8_z_us r 3 2 h25)
    (cut2_4_z_8s r 3 h19)
    (cut2_10_z_us r 3 4 h23)
    (cut2_5_z_10s r 3 h17)
    (cut8_3_z_us r 2 5 h27)
    (cut8_2_z_us r 2 3 h28)
    (cut8_4_z_us r 2 8 h26)
    (cut8_10_z_up r 2 4 h30)
    (cut8_5_z_10p r 2 h29)
    (cut4_3_8_5s r h8)
    (cut4_2_8_us r 3 h18)
    (cut4_8_z_us r 8 2 h24)
    (cut4_10_8_us r 4 h11)
    (cut4_5_8_10s r h7)
    (cut10_3_z_up r 4 5)
    (cut10_2_z_up r 4 3)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h12)
    (cut5_2_10_us r 3 h16)
    (cut5_8_10_us r 2 h10)
    (cut5_4_10_8s r h6)
    (cut5_10_z_us r 10 4 h22)

theorem seed30107 (r : Model) : Yes (asgn r) (seeds 30107) :=
  moveClause r 30107 (sparseMask 0xc903d104d9051b05db06ff078e08a108c5099d09c709d00aa90ad10b75311331173199319d32153219324b324f32a332a532e1340d36a536a738873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7536 r) rfl
  let h7 := neg h (eq7535 r) rfl
  let h8 := neg h (eq7295 r) rfl
  let h9 := neg h (eq7294 r) rfl
  let h10 := neg h (eq6962 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6712 r) rfl
  let h17 := neg h (eq6710 r) rfl
  let h18 := neg h (eq6650 r) rfl
  let h19 := neg h (eq6648 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 2 8 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h20)
    (cut3_8_6_us r 2 h15)
    (cut3_4_6_8s r h9)
    (cut3_10_6_us r 4 h14)
    (cut3_6_z_10s r 6 h13)
    (cut2_3_z_6s r 3 h21)
    (cut2_8_z_us r 3 2 h25)
    (cut2_4_z_8s r 3 h19)
    (cut2_10_z_us r 3 4 h23)
    (cut2_6_z_10s r 3 h17)
    (cut8_3_z_us r 2 6 h27)
    (cut8_2_z_us r 2 3 h28)
    (cut8_4_z_us r 2 8 h26)
    (cut8_10_z_up r 2 4 h30)
    (cut8_6_z_10p r 2 h29)
    (cut4_3_8_6s r h8)
    (cut4_2_8_us r 3 h18)
    (cut4_8_z_us r 8 2 h24)
    (cut4_10_8_us r 4 h11)
    (cut4_6_8_10s r h7)
    (cut10_3_z_up r 4 6)
    (cut10_2_z_up r 4 3)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h12)
    (cut6_2_10_us r 3 h16)
    (cut6_8_10_us r 2 h10)
    (cut6_4_10_8s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed30108 (r : Model) : Yes (asgn r) (seeds 30108) :=
  moveClause r 30108 (sparseMask 0xcd03d104d9051b05c405db07c7084808a108c508ec099d09cd09d00aa90ad10b75315331573199319d321d32213261326532a732a932e137933795388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7537 r) rfl
  let h7 := neg h (eq7414 r) rfl
  let h8 := neg h (eq7413 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6650 r) rfl
  let h17 := neg h (eq6648 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq739 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 2 8 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_7_us r 3 h18)
    (cut3_8_7_us r 2 h13)
    (cut3_4_7_8s r h8)
    (cut3_10_7_us r 4 h12)
    (cut3_7_z_10s r 7 h11)
    (cut2_3_z_7s r 3 h19)
    (cut2_8_z_us r 3 2 h23)
    (cut2_4_z_8s r 3 h17)
    (cut2_10_z_us r 3 4 h21)
    (cut2_7_z_10s r 3 h15)
    (cut8_3_z_us r 2 7 h25)
    (cut8_2_z_us r 2 3 h26)
    (cut8_4_z_us r 2 8 h24)
    (cut8_10_z_up r 2 4 h30)
    (cut8_7_z_10p r 2 h28)
    (cut4_3_8_7s r h7)
    (cut4_2_8_us r 3 h16)
    (cut4_8_z_us r 8 2 h22)
    (cut4_10_8_us r 4 h9)
    (cut4_7_8_10s r h6)
    (cut10_3_z_up r 4 7)
    (cut10_2_z_up r 4 3)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h10)
    (cut7_2_10_us r 3 h14)
    (cut7_8_10_up r 2 h29)
    (cut7_4_10_8p r h27)
    (cut7_10_z_us r 10 4 h20)

theorem seed30109 (r : Model) : Yes (asgn r) (seeds 30109) :=
  moveClause r 30109 (sparseMask 0xc503bd03e204c504ea052105ec060f06af06d007f3082d0856092f094b09690aaf0ad10b6330d130d53163316731d131d5323532393259325b32eb32ed335b35b735b937cf37d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7444 r) rfl
  let h7 := neg h (eq7443 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6817 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq6678 r) rfl
  let h18 := neg h (eq6676 r) rfl
  let h19 := neg h (eq6623 r) rfl
  let h20 := neg h (eq6621 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq1019 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 2 9 4 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h21)
    (cut3_9_5_us r 2 h15)
    (cut3_4_5_9s r h9)
    (cut3_7_5_us r 4 h16)
    (cut3_5_z_7s r 5 h14)
    (cut2_3_z_5s r 3 h22)
    (cut2_9_z_us r 3 2 h25)
    (cut2_4_z_9s r 3 h18)
    (cut2_7_z_us r 3 4 h27)
    (cut2_5_z_7s r 3 h20)
    (cut9_3_z_up r 2 5 h32)
    (cut9_2_z_up r 2 3 h31)
    (cut9_4_z_up r 2 9 h33)
    (cut9_7_z_up r 2 4 h35)
    (cut9_5_z_up r 2 7 h34)
    (cut4_3_9_5s r h8)
    (cut4_2_9_us r 3 h17)
    (cut4_9_z_us r 9 2 h24)
    (cut4_7_9_us r 4 h12)
    (cut4_5_9_7s r h7)
    (cut7_3_z_us r 4 5 h29)
    (cut7_2_z_us r 4 3 h30)
    (cut7_9_z_us r 4 2 h23)
    (cut7_4_z_9s r 4 h11)
    (cut7_5_z_us r 4 7 h28)
    (cut5_3_7_us r 5 h13)
    (cut5_2_7_us r 3 h19)
    (cut5_9_7_us r 2 h10)
    (cut5_4_7_9s r h6)
    (cut5_7_z_us r 7 4 h26)

theorem seed30110 (r : Model) : Yes (asgn r) (seeds 30110) :=
  moveClause r 30110 (sparseMask 0xc903bd03e204c504ea052105ec06ed0781079e07f3083d0856092f094b09690aaf0ad10b6331133117316b316f31d131d53249324d325d325f32eb32ed33e336b336b537d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7446 r) rfl
  let h7 := neg h (eq7445 r) rfl
  let h8 := neg h (eq7302 r) rfl
  let h9 := neg h (eq7301 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6817 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6736 r) rfl
  let h17 := neg h (eq6678 r) rfl
  let h18 := neg h (eq6676 r) rfl
  let h19 := neg h (eq6627 r) rfl
  let h20 := neg h (eq6625 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1019 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 2 9 4 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h21)
    (cut3_9_6_us r 2 h15)
    (cut3_4_6_9s r h9)
    (cut3_7_6_us r 4 h16)
    (cut3_6_z_7s r 6 h14)
    (cut2_3_z_6s r 3 h22)
    (cut2_9_z_us r 3 2 h25)
    (cut2_4_z_9s r 3 h18)
    (cut2_7_z_us r 3 4 h27)
    (cut2_6_z_7s r 3 h20)
    (cut9_3_z_up r 2 6 h32)
    (cut9_2_z_up r 2 3 h31)
    (cut9_4_z_up r 2 9 h33)
    (cut9_7_z_up r 2 4 h35)
    (cut9_6_z_up r 2 7 h34)
    (cut4_3_9_6s r h8)
    (cut4_2_9_us r 3 h17)
    (cut4_9_z_us r 9 2 h24)
    (cut4_7_9_us r 4 h12)
    (cut4_6_9_7s r h7)
    (cut7_3_z_us r 4 6 h29)
    (cut7_2_z_us r 4 3 h30)
    (cut7_9_z_us r 4 2 h23)
    (cut7_4_z_9s r 4 h11)
    (cut7_6_z_us r 4 7 h28)
    (cut6_3_7_us r 6 h13)
    (cut6_2_7_us r 3 h19)
    (cut6_9_7_us r 2 h10)
    (cut6_4_7_9s r h6)
    (cut6_7_z_us r 7 4 h26)

theorem seed30111 (r : Model) : Yes (asgn r) (seeds 30111) :=
  moveClause r 30111 (sparseMask 0xc503d103e204d904ea052105da05ec061506c106d008a108d508f6092f094b096e0aaf0ad10b6b30d130d531a131a531d131d532373239326f327132ef336f35b735b938773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7528 r) rfl
  let h7 := neg h (eq7527 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6678 r) rfl
  let h17 := neg h (eq6676 r) rfl
  let h18 := neg h (eq6654 r) rfl
  let h19 := neg h (eq6652 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 9 4 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_9_5_us r 2 h14)
    (cut3_4_5_9s r h9)
    (cut3_8_5_us r 4 h15)
    (cut3_5_z_8s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_9_z_us r 3 2 h23)
    (cut2_4_z_9s r 3 h17)
    (cut2_8_z_us r 3 4 h25)
    (cut2_5_z_8s r 3 h19)
    (cut9_3_z_up r 2 5 h30)
    (cut9_2_z_up r 2 3 h29)
    (cut9_4_z_up r 2 9 h32)
    (cut9_8_z_up r 2 4 h34)
    (cut9_5_z_up r 2 8 h33)
    (cut4_3_9_5s r h8)
    (cut4_2_9_us r 3 h16)
    (cut4_9_z_us r 9 2 h22)
    (cut4_8_9_us r 4 h11)
    (cut4_5_9_8s r h7)
    (cut8_3_z_us r 4 5 h27)
    (cut8_2_z_us r 4 3 h28)
    (cut8_9_z_up r 4 2 h35)
    (cut8_4_z_9p r 4 h31)
    (cut8_5_z_us r 4 8 h26)
    (cut5_3_8_us r 5 h12)
    (cut5_2_8_us r 3 h18)
    (cut5_9_8_us r 2 h10)
    (cut5_4_8_9s r h6)
    (cut5_8_z_us r 8 4 h24)

theorem seed30112 (r : Model) : Yes (asgn r) (seeds 30112) :=
  moveClause r 30112 (sparseMask 0xc903d103e204d904ea052105da05ec06f30791079e08a108e308f6092f094b096e0aaf0ad10b6b3113311731a931ad31d131d5324b324d3273327532ef33f136b336b5387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq7302 r) rfl
  let h9 := neg h (eq7301 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6678 r) rfl
  let h17 := neg h (eq6676 r) rfl
  let h18 := neg h (eq6658 r) rfl
  let h19 := neg h (eq6656 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 9 4 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h20)
    (cut3_9_6_us r 2 h14)
    (cut3_4_6_9s r h9)
    (cut3_8_6_us r 4 h15)
    (cut3_6_z_8s r 6 h13)
    (cut2_3_z_6s r 3 h21)
    (cut2_9_z_us r 3 2 h23)
    (cut2_4_z_9s r 3 h17)
    (cut2_8_z_us r 3 4 h25)
    (cut2_6_z_8s r 3 h19)
    (cut9_3_z_up r 2 6 h30)
    (cut9_2_z_up r 2 3 h29)
    (cut9_4_z_up r 2 9 h32)
    (cut9_8_z_up r 2 4 h34)
    (cut9_6_z_up r 2 8 h33)
    (cut4_3_9_6s r h8)
    (cut4_2_9_us r 3 h16)
    (cut4_9_z_us r 9 2 h22)
    (cut4_8_9_us r 4 h11)
    (cut4_6_9_8s r h7)
    (cut8_3_z_us r 4 6 h27)
    (cut8_2_z_us r 4 3 h28)
    (cut8_9_z_up r 4 2 h35)
    (cut8_4_z_9p r 4 h31)
    (cut8_6_z_us r 4 8 h26)
    (cut6_3_8_us r 6 h12)
    (cut6_2_8_us r 3 h18)
    (cut6_9_8_us r 2 h10)
    (cut6_4_8_9s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed30113 (r : Model) : Yes (asgn r) (seeds 30113) :=
  moveClause r 30113 (sparseMask 0xcd03d103e204d904ea052105c605da05ec07bb084b085608a108ef08f6092f094b0968096e0aaf0ad10b6b3153315731b131b531d131d5326132633277327932ef37a337a5387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq7422 r) rfl
  let h8 := neg h (eq7421 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6678 r) rfl
  let h15 := neg h (eq6676 r) rfl
  let h16 := neg h (eq6662 r) rfl
  let h17 := neg h (eq6660 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq740 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 2 9 4 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_7_us r 3 h18)
    (cut3_9_7_us r 2 h12)
    (cut3_4_7_9s r h8)
    (cut3_8_7_us r 4 h13)
    (cut3_7_z_8s r 7 h11)
    (cut2_3_z_7s r 3 h19)
    (cut2_9_z_us r 3 2 h21)
    (cut2_4_z_9s r 3 h15)
    (cut2_8_z_us r 3 4 h23)
    (cut2_7_z_8s r 3 h17)
    (cut9_3_z_up r 2 7 h28)
    (cut9_2_z_up r 2 3 h27)
    (cut9_4_z_up r 2 9 h31)
    (cut9_8_z_up r 2 4 h33)
    (cut9_7_z_up r 2 8 h32)
    (cut4_3_9_7s r h7)
    (cut4_2_9_us r 3 h14)
    (cut4_9_z_us r 9 2 h20)
    (cut4_8_9_us r 4 h9)
    (cut4_7_9_8s r h6)
    (cut8_3_z_us r 4 7 h25)
    (cut8_2_z_us r 4 3 h26)
    (cut8_9_z_up r 4 2 h35)
    (cut8_4_z_9p r 4 h30)
    (cut8_7_z_us r 4 8 h24)
    (cut7_3_8_us r 7 h10)
    (cut7_2_8_us r 3 h16)
    (cut7_9_8_up r 2 h34)
    (cut7_4_8_9p r h29)
    (cut7_8_z_us r 8 4 h22)

theorem seed30114 (r : Model) : Yes (asgn r) (seeds 30114) :=
  moveClause r 30114 (sparseMask 0xc503e204ea052105ec0621092f094b099d09bf0aaf0ad10b7530d130d531d131d5320d32113239323b329f32a132f1339b35b735b938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7578 r) rfl
  let h7 := neg h (eq7577 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6678 r) rfl
  let h19 := neg h (eq6676 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 3 2 9 4 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_9_5_us r 2 h15)
    (cut3_4_5_9s r h9)
    (cut3_10_5_us r 4 h14)
    (cut3_5_z_10s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_9_z_us r 3 2 h25)
    (cut2_4_z_9s r 3 h19)
    (cut2_10_z_us r 3 4 h23)
    (cut2_5_z_10s r 3 h17)
    (cut9_3_z_up r 2 5 h27)
    (cut9_2_z_up r 2 3 h26)
    (cut9_4_z_up r 2 9 h28)
    (cut9_10_z_up r 2 4)
    (cut9_5_z_10p r 2)
    (cut4_3_9_5s r h8)
    (cut4_2_9_us r 3 h18)
    (cut4_9_z_us r 9 2 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_5_9_10s r h7)
    (cut10_3_z_up r 4 5)
    (cut10_2_z_up r 4 3)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h12)
    (cut5_2_10_us r 3 h16)
    (cut5_9_10_us r 2 h10)
    (cut5_4_10_9s r h6)
    (cut5_10_z_us r 10 4 h22)

theorem seed30115 (r : Model) : Yes (asgn r) (seeds 30115) :=
  moveClause r 30115 (sparseMask 0xc903e204ea052105ec06ff092f094b099d09c70aaf0ad10b753113311731d131d532153219324d324f32a332a532f1341136b336b538df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7302 r) rfl
  let h9 := neg h (eq7301 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6712 r) rfl
  let h17 := neg h (eq6710 r) rfl
  let h18 := neg h (eq6678 r) rfl
  let h19 := neg h (eq6676 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 3 2 9 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h20)
    (cut3_9_6_us r 2 h15)
    (cut3_4_6_9s r h9)
    (cut3_10_6_us r 4 h14)
    (cut3_6_z_10s r 6 h13)
    (cut2_3_z_6s r 3 h21)
    (cut2_9_z_us r 3 2 h25)
    (cut2_4_z_9s r 3 h19)
    (cut2_10_z_us r 3 4 h23)
    (cut2_6_z_10s r 3 h17)
    (cut9_3_z_up r 2 6 h27)
    (cut9_2_z_up r 2 3 h26)
    (cut9_4_z_up r 2 9 h28)
    (cut9_10_z_up r 2 4)
    (cut9_6_z_10p r 2)
    (cut4_3_9_6s r h8)
    (cut4_2_9_us r 3 h18)
    (cut4_9_z_us r 9 2 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_6_9_10s r h7)
    (cut10_3_z_up r 4 6)
    (cut10_2_z_up r 4 3)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h12)
    (cut6_2_10_us r 3 h16)
    (cut6_9_10_us r 2 h10)
    (cut6_4_10_9s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed30116 (r : Model) : Yes (asgn r) (seeds 30116) :=
  moveClause r 30116 (sparseMask 0xcd03e204ea052105c205ec07c7092f094b0966099d09cd0aaf0ad10b753153315731d131d5321d32213263326532a732a932f137a337a538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7422 r) rfl
  let h8 := neg h (eq7421 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6678 r) rfl
  let h17 := neg h (eq6676 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 3 2 9 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_7_us r 3 h18)
    (cut3_9_7_us r 2 h13)
    (cut3_4_7_9s r h8)
    (cut3_10_7_us r 4 h12)
    (cut3_7_z_10s r 7 h11)
    (cut2_3_z_7s r 3 h19)
    (cut2_9_z_us r 3 2 h23)
    (cut2_4_z_9s r 3 h17)
    (cut2_10_z_us r 3 4 h21)
    (cut2_7_z_10s r 3 h15)
    (cut9_3_z_up r 2 7 h25)
    (cut9_2_z_up r 2 3 h24)
    (cut9_4_z_up r 2 9 h27)
    (cut9_10_z_up r 2 4)
    (cut9_7_z_10p r 2)
    (cut4_3_9_7s r h7)
    (cut4_2_9_us r 3 h16)
    (cut4_9_z_us r 9 2 h22)
    (cut4_10_9_us r 4 h9)
    (cut4_7_9_10s r h6)
    (cut10_3_z_up r 4 7)
    (cut10_2_z_up r 4 3)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h10)
    (cut7_2_10_us r 3 h14)
    (cut7_9_10_up r 2 h28)
    (cut7_4_10_9p r h26)
    (cut7_10_z_us r 10 4 h20)

theorem seed30117 (r : Model) : Yes (asgn r) (seeds 30117) :=
  moveClause r 30117 (sparseMask 0xc503bd04c50527060f06af07f3082d099d09b509cd0ab30ad10b6330d130d531633167320532093235323b3259325b32fb32fd335f35c335c537db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq7182 r) rfl
  let h9 := neg h (eq7181 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6825 r) rfl
  let h13 := neg h (eq6745 r) rfl
  let h14 := neg h (eq6744 r) rfl
  let h15 := neg h (eq6729 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq6704 r) rfl
  let h18 := neg h (eq6702 r) rfl
  let h19 := neg h (eq6623 r) rfl
  let h20 := neg h (eq6621 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1232 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq1019 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 3 2 10 4 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h21)
    (cut3_10_5_us r 2 h15)
    (cut3_4_5_10s r h9)
    (cut3_7_5_us r 4 h16)
    (cut3_5_z_7s r 5 h14)
    (cut2_3_z_5s r 3 h22)
    (cut2_10_z_us r 3 2 h25)
    (cut2_4_z_10s r 3 h18)
    (cut2_7_z_us r 3 4 h27)
    (cut2_5_z_7s r 3 h20)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut10_5_z_up r 2 7)
    (cut4_3_10_5s r h8)
    (cut4_2_10_us r 3 h17)
    (cut4_10_z_us r 10 2 h24)
    (cut4_7_10_us r 4 h12)
    (cut4_5_10_7s r h7)
    (cut7_3_z_us r 4 5 h29)
    (cut7_2_z_us r 4 3 h30)
    (cut7_10_z_us r 4 2 h23)
    (cut7_4_z_10s r 4 h11)
    (cut7_5_z_us r 4 7 h28)
    (cut5_3_7_us r 5 h13)
    (cut5_2_7_us r 3 h19)
    (cut5_10_7_us r 2 h10)
    (cut5_4_7_10s r h6)
    (cut5_7_z_us r 7 4 h26)

theorem seed30118 (r : Model) : Yes (asgn r) (seeds 30118) :=
  moveClause r 30118 (sparseMask 0xc903bd04c5052706ed078107f3083d099d09b509cd0ab30ad10b6331133117316b316f320532093249324f325d325f32fb32fd33e736c136c337df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq7309 r) rfl
  let h9 := neg h (eq7308 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6825 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq6736 r) rfl
  let h17 := neg h (eq6704 r) rfl
  let h18 := neg h (eq6702 r) rfl
  let h19 := neg h (eq6627 r) rfl
  let h20 := neg h (eq6625 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1232 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1019 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 3 2 10 4 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h21)
    (cut3_10_6_us r 2 h15)
    (cut3_4_6_10s r h9)
    (cut3_7_6_us r 4 h16)
    (cut3_6_z_7s r 6 h14)
    (cut2_3_z_6s r 3 h22)
    (cut2_10_z_us r 3 2 h25)
    (cut2_4_z_10s r 3 h18)
    (cut2_7_z_us r 3 4 h27)
    (cut2_6_z_7s r 3 h20)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut10_6_z_up r 2 7)
    (cut4_3_10_6s r h8)
    (cut4_2_10_us r 3 h17)
    (cut4_10_z_us r 10 2 h24)
    (cut4_7_10_us r 4 h12)
    (cut4_6_10_7s r h7)
    (cut7_3_z_us r 4 6 h29)
    (cut7_2_z_us r 4 3 h30)
    (cut7_10_z_us r 4 2 h23)
    (cut7_4_z_10s r 4 h11)
    (cut7_6_z_us r 4 7 h28)
    (cut6_3_7_us r 6 h13)
    (cut6_2_7_us r 3 h19)
    (cut6_10_7_us r 2 h10)
    (cut6_4_7_10s r h6)
    (cut6_7_z_us r 7 4 h26)

theorem seed30119 (r : Model) : Yes (asgn r) (seeds 30119) :=
  moveClause r 30119 (sparseMask 0xc503d104d9052705d8061506c108a108d5099d09b509d00ab30ad10b6b30d130d531a131a5320532093237323b326f327132ff337335c335c538833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7534 r) rfl
  let h7 := neg h (eq7533 r) rfl
  let h8 := neg h (eq7182 r) rfl
  let h9 := neg h (eq7181 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6704 r) rfl
  let h17 := neg h (eq6702 r) rfl
  let h18 := neg h (eq6654 r) rfl
  let h19 := neg h (eq6652 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 2 10 4 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_10_5_us r 2 h14)
    (cut3_4_5_10s r h9)
    (cut3_8_5_us r 4 h15)
    (cut3_5_z_8s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_10_z_us r 3 2 h23)
    (cut2_4_z_10s r 3 h17)
    (cut2_8_z_us r 3 4 h25)
    (cut2_5_z_8s r 3 h19)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut10_5_z_up r 2 8)
    (cut4_3_10_5s r h8)
    (cut4_2_10_us r 3 h16)
    (cut4_10_z_us r 10 2 h22)
    (cut4_8_10_us r 4 h11)
    (cut4_5_10_8s r h7)
    (cut8_3_z_us r 4 5 h27)
    (cut8_2_z_us r 4 3 h28)
    (cut8_10_z_up r 4 2 h30)
    (cut8_4_z_10p r 4 h29)
    (cut8_5_z_us r 4 8 h26)
    (cut5_3_8_us r 5 h12)
    (cut5_2_8_us r 3 h18)
    (cut5_10_8_us r 2 h10)
    (cut5_4_8_10s r h6)
    (cut5_8_z_us r 8 4 h24)

theorem seed30120 (r : Model) : Yes (asgn r) (seeds 30120) :=
  moveClause r 30120 (sparseMask 0xc903d104d9052705d806f3079108a108e3099d09b509d00ab30ad10b6b3113311731a931ad32053209324b324f3273327532ff33f536c136c338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7536 r) rfl
  let h7 := neg h (eq7535 r) rfl
  let h8 := neg h (eq7309 r) rfl
  let h9 := neg h (eq7308 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6704 r) rfl
  let h17 := neg h (eq6702 r) rfl
  let h18 := neg h (eq6658 r) rfl
  let h19 := neg h (eq6656 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 2 10 4 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h20)
    (cut3_10_6_us r 2 h14)
    (cut3_4_6_10s r h9)
    (cut3_8_6_us r 4 h15)
    (cut3_6_z_8s r 6 h13)
    (cut2_3_z_6s r 3 h21)
    (cut2_10_z_us r 3 2 h23)
    (cut2_4_z_10s r 3 h17)
    (cut2_8_z_us r 3 4 h25)
    (cut2_6_z_8s r 3 h19)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut10_6_z_up r 2 8)
    (cut4_3_10_6s r h8)
    (cut4_2_10_us r 3 h16)
    (cut4_10_z_us r 10 2 h22)
    (cut4_8_10_us r 4 h11)
    (cut4_6_10_8s r h7)
    (cut8_3_z_us r 4 6 h27)
    (cut8_2_z_us r 4 3 h28)
    (cut8_10_z_up r 4 2 h30)
    (cut8_4_z_10p r 4 h29)
    (cut8_6_z_us r 4 8 h26)
    (cut6_3_8_us r 6 h12)
    (cut6_2_8_us r 3 h18)
    (cut6_10_8_us r 2 h10)
    (cut6_4_8_10s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed30121 (r : Model) : Yes (asgn r) (seeds 30121) :=
  moveClause r 30121 (sparseMask 0xc503e204ea0527061b06d0092f0957099d09b50ab30ad10b7130d130d531d931dd320532093239323b328732893301338735c335c538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7578 r) rfl
  let h7 := neg h (eq7577 r) rfl
  let h8 := neg h (eq7182 r) rfl
  let h9 := neg h (eq7181 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6704 r) rfl
  let h17 := neg h (eq6702 r) rfl
  let h18 := neg h (eq6682 r) rfl
  let h19 := neg h (eq6680 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 3 2 10 4 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_5_us r 3 h20)
    (cut3_10_5_us r 2 h14)
    (cut3_4_5_10s r h9)
    (cut3_9_5_us r 4 h15)
    (cut3_5_z_9s r 5 h13)
    (cut2_3_z_5s r 3 h21)
    (cut2_10_z_us r 3 2 h23)
    (cut2_4_z_10s r 3 h17)
    (cut2_9_z_us r 3 4 h25)
    (cut2_5_z_9s r 3 h19)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_5_z_up r 2 9)
    (cut4_3_10_5s r h8)
    (cut4_2_10_us r 3 h16)
    (cut4_10_z_us r 10 2 h22)
    (cut4_9_10_us r 4 h11)
    (cut4_5_10_9s r h7)
    (cut9_3_z_up r 4 5 h27)
    (cut9_2_z_up r 4 3 h26)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h28)
    (cut5_3_9_us r 5 h12)
    (cut5_2_9_us r 3 h18)
    (cut5_10_9_us r 2 h10)
    (cut5_4_9_10s r h6)
    (cut5_9_z_us r 9 4 h24)

theorem seed30122 (r : Model) : Yes (asgn r) (seeds 30122) :=
  moveClause r 30122 (sparseMask 0xc903e204ea052706f9079e092f0961099d09b50ab30ad10b713113311731e131e532053209324d324f328b328d3301340336c136c338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7309 r) rfl
  let h9 := neg h (eq7308 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6704 r) rfl
  let h17 := neg h (eq6702 r) rfl
  let h18 := neg h (eq6686 r) rfl
  let h19 := neg h (eq6684 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1202 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 3 2 10 4 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_6_us r 3 h20)
    (cut3_10_6_us r 2 h14)
    (cut3_4_6_10s r h9)
    (cut3_9_6_us r 4 h15)
    (cut3_6_z_9s r 6 h13)
    (cut2_3_z_6s r 3 h21)
    (cut2_10_z_us r 3 2 h23)
    (cut2_4_z_10s r 3 h17)
    (cut2_9_z_us r 3 4 h25)
    (cut2_6_z_9s r 3 h19)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_6_z_up r 2 9)
    (cut4_3_10_6s r h8)
    (cut4_2_10_us r 3 h16)
    (cut4_10_z_us r 10 2 h22)
    (cut4_9_10_us r 4 h11)
    (cut4_6_10_9s r h7)
    (cut9_3_z_up r 4 6 h27)
    (cut9_2_z_up r 4 3 h26)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h28)
    (cut6_3_9_us r 6 h12)
    (cut6_2_9_us r 3 h18)
    (cut6_10_9_us r 2 h10)
    (cut6_4_9_10s r h6)
    (cut6_9_z_us r 9 4 h24)

theorem seed30123 (r : Model) : Yes (asgn r) (seeds 30123) :=
  moveClause r 30123 (sparseMask 0xcd03e204ea052705c207c10856092f0969099d09b509ca0ab30ad10b713153315731e931ed3205320932633265328f3291330137b337b538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7430 r) rfl
  let h8 := neg h (eq7429 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6704 r) rfl
  let h15 := neg h (eq6702 r) rfl
  let h16 := neg h (eq6690 r) rfl
  let h17 := neg h (eq6688 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 3 2 10 4 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_2_7_us r 3 h18)
    (cut3_10_7_us r 2 h12)
    (cut3_4_7_10s r h8)
    (cut3_9_7_us r 4 h13)
    (cut3_7_z_9s r 7 h11)
    (cut2_3_z_7s r 3 h19)
    (cut2_10_z_us r 3 2 h21)
    (cut2_4_z_10s r 3 h15)
    (cut2_9_z_us r 3 4 h23)
    (cut2_7_z_9s r 3 h17)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_7_z_up r 2 9)
    (cut4_3_10_7s r h7)
    (cut4_2_10_us r 3 h14)
    (cut4_10_z_us r 10 2 h20)
    (cut4_9_10_us r 4 h9)
    (cut4_7_10_9s r h6)
    (cut9_3_z_up r 4 7 h25)
    (cut9_2_z_up r 4 3 h24)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h27)
    (cut7_3_9_us r 7 h10)
    (cut7_2_9_us r 3 h16)
    (cut7_10_9_up r 2 h28)
    (cut7_4_9_10p r h26)
    (cut7_9_z_us r 9 4 h22)

theorem seed30124 (r : Model) : Yes (asgn r) (seeds 30124) :=
  moveClause r 30124 (sparseMask 0xc901170145052b05990625068506ff097109bf09c709fd0adf0b81307f308531093147314f324132433245324732a332a532b732f732f9338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6611 r) rfl
  let h19 := neg h (eq6607 r) rfl
  let h20 := neg h (eq6576 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq718 r) rfl
  let h28 := neg h (eq663 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 4 0 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_6_us r 3 h17)
    (cut3_0_6_us r 4 h21)
    (cut3_5_6_us r 0 h15)
    (cut3_10_6_5s r h6)
    (cut3_6_z_10s r 6 h13)
    (cut4_3_z_6s r 3 h16)
    (cut4_0_z_us r 3 4 h30)
    (cut4_5_z_us r 3 0 h25)
    (cut4_10_z_5s r 3 h11)
    (cut4_6_z_10s r 3 h10)
    (cut0_3_z_6s r 4 h22)
    (cut0_4_z_us r 4 3 h28)
    (cut0_5_z_us r 4 0 h26)
    (cut0_10_z_5s r 4 h20)
    (cut0_6_z_10s r 4 h19)
    (cut5_3_z_6s r 0 h14)
    (cut5_4_z_us r 0 3 h27)
    (cut5_0_z_us r 0 4 h29)
    (cut5_10_z_us r 0 5 h24)
    (cut5_6_z_10s r 0 h8)
    (cut10_3_z_up r 5 6)
    (cut10_4_z_up r 5 3)
    (cut10_0_z_up r 5 4)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut6_3_10_us r 6 h12)
    (cut6_4_10_us r 3 h9)
    (cut6_0_10_us r 4 h18)
    (cut6_5_10_us r 0 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed30125 (r : Model) : Yes (asgn r) (seeds 30125) :=
  moveClause r 30125 (sparseMask 0xd90117016d01ab04d6052b05b105db0703075b0791086908e3097d09d009fd0adf0bc730af30b5313531c1327d329b329d32a332a532bf32e133f536cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7313 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6762 r) rfl
  let h15 := neg h (eq6668 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6531 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq899 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq663 r) rfl
  let h26 := neg h (eq215 r) rfl
  let h27 := neg h (eq184 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq620 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 4 0 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_4_10_us r 3 h13)
    (cut3_0_10_us r 4 h17)
    (cut3_6_10_us r 0 h11)
    (cut3_8_10_6s r h6)
    (cut3_10_z_8s r 10 h14)
    (cut4_3_z_10s r 3 h12)
    (cut4_0_z_us r 3 4 h28)
    (cut4_6_z_us r 3 0 h21)
    (cut4_8_z_6s r 3 h9)
    (cut4_10_z_8s r 3 h8)
    (cut0_3_z_10s r 4 h18)
    (cut0_4_z_us r 4 3 h25)
    (cut0_6_z_us r 4 0 h22)
    (cut0_8_z_6s r 4 h16)
    (cut0_10_z_8s r 4 h15)
    (cut6_3_z_10s r 0 h10)
    (cut6_4_z_us r 0 3 h24)
    (cut6_0_z_us r 0 4 h27)
    (cut6_8_z_us r 0 6 h19)
    (cut6_10_z_8s r 0 h7)
    (cut8_3_z_10p r 6 h29)
    (cut8_4_z_us r 6 3 h23)
    (cut8_0_z_us r 6 4 h26)
    (cut8_6_z_us r 6 0 h20)
    (cut8_10_z_up r 6 8 h30)
    (cut10_3_z_up r 8 10)
    (cut10_4_z_up r 8 3)
    (cut10_0_z_up r 8 4)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)

theorem seed30126 (r : Model) : Yes (asgn r) (seeds 30126) :=
  moveClause r 30126 (sparseMask 0xcd0117016d01c004ea052b05b105ec0703075b079e07c1085609010961096909fd0adf0bc7308b3091313f317b318332553257325d325f328f329132c132eb32ed33f933fb36a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6743 r) rfl
  let h17 := neg h (eq6742 r) rfl
  let h18 := neg h (eq6637 r) rfl
  let h19 := neg h (eq6633 r) rfl
  let h20 := neg h (eq6603 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1202 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq663 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq141 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 4 0 6 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h17)
    (cut3_0_7_us r 4 h21)
    (cut3_6_7_us r 0 h15)
    (cut3_9_7_6s r h6)
    (cut3_7_z_9s r 7 h13)
    (cut4_3_z_7s r 3 h16)
    (cut4_0_z_us r 3 4 h30)
    (cut4_6_z_us r 3 0 h25)
    (cut4_9_z_6s r 3 h11)
    (cut4_7_z_9s r 3 h10)
    (cut0_3_z_7s r 4 h22)
    (cut0_4_z_us r 4 3 h28)
    (cut0_6_z_us r 4 0 h26)
    (cut0_9_z_6s r 4 h20)
    (cut0_7_z_9s r 4 h19)
    (cut6_3_z_7s r 0 h14)
    (cut6_4_z_us r 0 3 h27)
    (cut6_0_z_us r 0 4 h29)
    (cut6_9_z_us r 0 6 h24)
    (cut6_7_z_9s r 0 h8)
    (cut9_3_z_up r 6 7 h32)
    (cut9_4_z_up r 6 3 h33)
    (cut9_0_z_up r 6 4 h31)
    (cut9_6_z_up r 6 0 h34)
    (cut9_7_z_up r 6 9 h35)
    (cut7_3_9_us r 7 h12)
    (cut7_4_9_us r 3 h9)
    (cut7_0_9_us r 4 h18)
    (cut7_6_9_us r 0 h7)
    (cut7_9_z_us r 9 6 h23)

theorem seed30127 (r : Model) : Yes (asgn r) (seeds 30127) :=
  moveClause r 30127 (sparseMask 0xcd0117016d052b05b10703075b07c7097509c709cd09fd0adf0bc7308b309131493185318d32553257325d325f32a732a932c332fb32fd3407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6743 r) rfl
  let h17 := neg h (eq6742 r) rfl
  let h18 := neg h (eq6642 r) rfl
  let h19 := neg h (eq6638 r) rfl
  let h20 := neg h (eq6608 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq663 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 4 0 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h17)
    (cut3_0_7_us r 4 h21)
    (cut3_6_7_us r 0 h15)
    (cut3_10_7_6s r h6)
    (cut3_7_z_10s r 7 h13)
    (cut4_3_z_7s r 3 h16)
    (cut4_0_z_us r 3 4 h30)
    (cut4_6_z_us r 3 0 h25)
    (cut4_10_z_6s r 3 h11)
    (cut4_7_z_10s r 3 h10)
    (cut0_3_z_7s r 4 h22)
    (cut0_4_z_us r 4 3 h28)
    (cut0_6_z_us r 4 0 h26)
    (cut0_10_z_6s r 4 h20)
    (cut0_7_z_10s r 4 h19)
    (cut6_3_z_7s r 0 h14)
    (cut6_4_z_us r 0 3 h27)
    (cut6_0_z_us r 0 4 h29)
    (cut6_10_z_us r 0 6 h24)
    (cut6_7_z_10s r 0 h8)
    (cut10_3_z_up r 6 7)
    (cut10_4_z_up r 6 3)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut7_3_10_us r 7 h12)
    (cut7_4_10_us r 3 h9)
    (cut7_0_10_us r 4 h18)
    (cut7_6_10_us r 0 h7)
    (cut7_10_z_us r 10 6 h23)

theorem seed30128 (r : Model) : Yes (asgn r) (seeds 30128) :=
  moveClause r 30128 (sparseMask 0xd10117016d01a604d6052b05b105d80703075b078e0879097509c709d009fd0adf0bc73097309d314931bf326b326d3273327532ab32c332ff340d36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6754 r) rfl
  let h14 := neg h (eq6753 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6522 r) rfl
  let h18 := neg h (eq6519 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq184 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 4 0 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_8_us r 3 h14)
    (cut3_0_8_us r 4 h17)
    (cut3_6_8_us r 0 h12)
    (cut3_10_8_6s r h6)
    (cut3_8_z_10s r 8 h10)
    (cut4_3_z_8s r 3 h13)
    (cut4_0_z_us r 3 4 h25)
    (cut4_6_z_us r 3 0 h20)
    (cut4_10_z_6s r 3 h9)
    (cut4_8_z_10s r 3 h8)
    (cut0_3_z_8s r 4 h18)
    (cut0_4_z_us r 4 3 h23)
    (cut0_6_z_us r 4 0 h21)
    (cut0_10_z_6s r 4 h16)
    (cut0_8_z_10s r 4 h15)
    (cut6_3_z_8s r 0 h11)
    (cut6_4_z_us r 0 3 h22)
    (cut6_0_z_us r 0 4 h24)
    (cut6_10_z_us r 0 6 h19)
    (cut6_8_z_10s r 0 h7)
    (cut10_3_z_up r 6 8)
    (cut10_4_z_up r 6 3)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut8_3_10_up r 8 h27)
    (cut8_4_10_up r 3 h28)
    (cut8_0_10_up r 4 h26)
    (cut8_6_10_up r 0 h29)
    (cut8_10_z_up r 10 6 h30)

theorem seed30129 (r : Model) : Yes (asgn r) (seeds 30129) :=
  moveClause r 30129 (sparseMask 0xc90117018f01c004c504ea052b05c705ec06f9079e07cb081b08560905096909fd0adf0c0b307f3085313d3145317d324132433249328b328d32cf32e732e933e333f933fb36a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6634 r) rfl
  let h19 := neg h (eq6606 r) rfl
  let h20 := neg h (eq6602 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq141 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 4 0 7 9 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_6_us r 3 h17)
    (cut3_0_6_us r 4 h21)
    (cut3_7_6_us r 0 h15)
    (cut3_9_6_7s r h6)
    (cut3_6_z_9s r 6 h14)
    (cut4_3_z_6s r 3 h16)
    (cut4_0_z_us r 3 4 h30)
    (cut4_7_z_us r 3 0 h24)
    (cut4_9_z_7s r 3 h12)
    (cut4_6_z_9s r 3 h11)
    (cut0_3_z_6s r 4 h22)
    (cut0_4_z_us r 4 3 h27)
    (cut0_7_z_us r 4 0 h25)
    (cut0_9_z_7s r 4 h18)
    (cut0_6_z_9s r 4 h20)
    (cut7_3_z_us r 0 6 h28)
    (cut7_4_z_us r 0 3 h26)
    (cut7_0_z_us r 0 4 h29)
    (cut7_9_z_us r 0 7 h23)
    (cut7_6_z_9s r 0 h7)
    (cut9_3_z_up r 7 6 h32)
    (cut9_4_z_up r 7 3 h33)
    (cut9_0_z_up r 7 4 h31)
    (cut9_7_z_up r 7 0 h35)
    (cut9_6_z_up r 7 9 h34)
    (cut6_3_9_us r 6 h13)
    (cut6_4_9_us r 3 h10)
    (cut6_0_9_us r 4 h19)
    (cut6_7_9_us r 0 h8)
    (cut6_9_z_7s r 9 h9)

theorem seed30130 (r : Model) : Yes (asgn r) (seeds 30130) :=
  moveClause r 30130 (sparseMask 0xcd011701ab01c004d904ea052b05db05ec07c1084a0856087d08c508ee08f609090968096e09fd0adf0c4d308b3091317b318331b9325532573261328f329132df32eb32ed379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6664 r) rfl
  let h16 := neg h (eq6637 r) rfl
  let h17 := neg h (eq6633 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 0 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_0_7_us r 4 h18)
    (cut3_8_7_us r 0 h12)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h11)
    (cut4_3_z_7s r 3 h13)
    (cut4_0_z_us r 3 4 h26)
    (cut4_8_z_us r 3 0 h20)
    (cut4_9_z_8s r 3 h9)
    (cut4_7_z_9s r 3 h8)
    (cut0_3_z_7s r 4 h19)
    (cut0_4_z_us r 4 3 h23)
    (cut0_8_z_us r 4 0 h21)
    (cut0_9_z_8s r 4 h15)
    (cut0_7_z_9s r 4 h17)
    (cut8_3_z_us r 0 7 h24)
    (cut8_4_z_us r 0 3 h22)
    (cut8_0_z_us r 0 4 h25)
    (cut8_9_z_up r 0 8 h35)
    (cut8_7_z_9p r 0 h30)
    (cut9_3_z_up r 8 7 h28)
    (cut9_4_z_up r 8 3 h29)
    (cut9_0_z_up r 8 4 h27)
    (cut9_8_z_up r 8 0 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_3_9_us r 7 h10)
    (cut7_4_9_us r 3 h7)
    (cut7_0_9_us r 4 h16)
    (cut7_8_9_up r 0 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed30131 (r : Model) : Yes (asgn r) (seeds 30131) :=
  moveClause r 30131 (sparseMask 0xcd011701ab04d9052b05db07c70848087d08c508ec097d09cc09d009fd0adf0c4d308b30913185318d31c132553257326132a732a932e132fb32fd37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6668 r) rfl
  let h16 := neg h (eq6642 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 4 0 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_0_7_us r 4 h18)
    (cut3_8_7_us r 0 h12)
    (cut3_10_7_8s r h6)
    (cut3_7_z_10s r 7 h11)
    (cut4_3_z_7s r 3 h13)
    (cut4_0_z_us r 3 4 h26)
    (cut4_8_z_us r 3 0 h20)
    (cut4_10_z_8s r 3 h9)
    (cut4_7_z_10s r 3 h8)
    (cut0_3_z_7s r 4 h19)
    (cut0_4_z_us r 4 3 h23)
    (cut0_8_z_us r 4 0 h21)
    (cut0_10_z_8s r 4 h15)
    (cut0_7_z_10s r 4 h17)
    (cut8_3_z_us r 0 7 h24)
    (cut8_4_z_us r 0 3 h22)
    (cut8_0_z_us r 0 4 h25)
    (cut8_10_z_up r 0 8 h30)
    (cut8_7_z_10p r 0 h27)
    (cut10_3_z_up r 8 7)
    (cut10_4_z_up r 8 3)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h10)
    (cut7_4_10_us r 3 h7)
    (cut7_0_10_us r 4 h16)
    (cut7_8_10_up r 0 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed30132 (r : Model) : Yes (asgn r) (seeds 30132) :=
  moveClause r 30132 (sparseMask 0xcd011701aa01c004d804ea052b05da05ec07bb084a0856087308ee08f60913094b0968096e09fd0adf0c8d308b30913171317931b73255325732633277327932db32dd32ef37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6632 r) rfl
  let h17 := neg h (eq6628 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq750 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 0 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_0_7_us r 4 h18)
    (cut3_9_7_us r 0 h12)
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h11)
    (cut4_3_z_7s r 3 h13)
    (cut4_0_z_us r 3 4 h23)
    (cut4_9_z_us r 3 0 h20)
    (cut4_8_z_9s r 3 h7)
    (cut4_7_z_8s r 3 h9)
    (cut0_3_z_7s r 4 h19)
    (cut0_4_z_us r 4 3 h22)
    (cut0_9_z_us r 4 0 h21)
    (cut0_8_z_9s r 4 h15)
    (cut0_7_z_8s r 4 h17)
    (cut9_3_z_up r 0 7 h27)
    (cut9_4_z_up r 0 3 h29)
    (cut9_0_z_up r 0 4 h25)
    (cut9_8_z_up r 0 9 h33)
    (cut9_7_z_up r 0 8 h31)
    (cut8_3_9_up r 7 h26)
    (cut8_4_9_up r 3 h28)
    (cut8_0_9_up r 4 h24)
    (cut8_9_z_up r 9 0 h35)
    (cut8_7_9_up r 8 h30)
    (cut7_3_8_us r 7 h10)
    (cut7_4_8_us r 3 h8)
    (cut7_0_8_us r 4 h16)
    (cut7_9_8_up r 0 h34)
    (cut7_8_z_9p r 8 h32)

theorem seed30133 (r : Model) : Yes (asgn r) (seeds 30133) :=
  moveClause r 30133 (sparseMask 0xc90117052b06ed07c7098509b509cd09fd0adf0ccb307f3085312931313185318d32413243324f325d325f32a932c932cb32fb32fd33e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7312 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6801 r) rfl
  let h13 := neg h (eq6800 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6739 r) rfl
  let h18 := neg h (eq6733 r) rfl
  let h19 := neg h (eq6732 r) rfl
  let h20 := neg h (eq6642 r) rfl
  let h21 := neg h (eq6638 r) rfl
  let h22 := neg h (eq6596 r) rfl
  let h23 := neg h (eq6592 r) rfl
  let h24 := neg h (eq6510 r) rfl
  let h25 := neg h (eq6507 r) rfl
  let h26 := neg h (eq1256 r) rfl
  let h27 := neg h (eq1244 r) rfl
  let h28 := neg h (eq1220 r) rfl
  let h29 := neg h (eq663 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 4 0 10 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_6_us r 3 h19)
    (cut3_0_6_us r 4 h24)
    (cut3_10_6_us r 0 h17)
    (cut3_7_6_10s r h6)
    (cut3_6_z_7s r 6 h16)
    (cut4_3_z_6s r 3 h18)
    (cut4_0_z_us r 3 4 h30)
    (cut4_10_z_us r 3 0 h27)
    (cut4_7_z_10s r 3 h11)
    (cut4_6_z_7s r 3 h13)
    (cut0_3_z_6s r 4 h25)
    (cut0_4_z_us r 4 3 h29)
    (cut0_10_z_us r 4 0 h28)
    (cut0_7_z_10s r 4 h21)
    (cut0_6_z_7s r 4 h23)
    (cut10_3_z_up r 0 6)
    (cut10_4_z_up r 0 3)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut7_3_10_us r 6 h14)
    (cut7_4_10_us r 3 h10)
    (cut7_0_10_us r 4 h20)
    (cut7_10_z_us r 10 0 h26)
    (cut7_6_10_us r 7 h7)
    (cut6_3_7_us r 6 h15)
    (cut6_4_7_us r 3 h12)
    (cut6_0_7_us r 4 h22)
    (cut6_10_7_us r 0 h9)
    (cut6_7_z_10s r 7 h8)

theorem seed30134 (r : Model) : Yes (asgn r) (seeds 30134) :=
  moveClause r 30134 (sparseMask 0xd1026702af02c004d6054705c705d807df081b0848087908ec097909cd09d00a370adf0b253189318f31933223326b326d3277327932ab32d132ff37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6645 r) rfl
  let h16 := neg h (eq6643 r) rfl
  let h17 := neg h (eq6640 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq677 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq309 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 4 1 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_8_us r 3 h13)
    (cut3_1_8_us r 4 h15)
    (cut3_7_8_us r 1 h11)
    (cut3_10_8_7s r h6)
    (cut3_8_z_10s r 8 h9)
    (cut4_3_z_8s r 3 h12)
    (cut4_1_z_us r 3 4 h24)
    (cut4_7_z_us r 3 1 h19)
    (cut4_10_z_7s r 3 h8)
    (cut4_8_z_10s r 3 h7)
    (cut1_3_z_8s r 4 h16)
    (cut1_4_z_us r 4 3 h22)
    (cut1_7_z_us r 4 1 h20)
    (cut1_10_z_7s r 4 h17)
    (cut1_8_z_10s r 4 h14)
    (cut7_3_z_8s r 1 h10)
    (cut7_4_z_us r 1 3 h21)
    (cut7_1_z_us r 1 4 h23)
    (cut7_10_z_us r 1 7 h18)
    (cut7_8_z_10p r 1 h29)
    (cut10_3_z_up r 7 8)
    (cut10_4_z_up r 7 3)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h26)
    (cut8_4_10_up r 3 h27)
    (cut8_1_10_up r 4 h25)
    (cut8_7_10_up r 1 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed30135 (r : Model) : Yes (asgn r) (seeds 30135) :=
  moveClause r 30135 (sparseMask 0xcd026702c302d404d904ea054705db05ec07c1084a0856088f08c508ee08f609090968096e0a410adf0b253151315531bb31e731eb325532573261328f329132df32eb32ed379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6689 r) rfl
  let h16 := neg h (eq6687 r) rfl
  let h17 := neg h (eq6665 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1097 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq677 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq309 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 1 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_1_7_us r 4 h18)
    (cut3_8_7_us r 1 h12)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h11)
    (cut4_3_z_7s r 3 h13)
    (cut4_1_z_us r 3 4 h26)
    (cut4_8_z_us r 3 1 h20)
    (cut4_9_z_8s r 3 h9)
    (cut4_7_z_9s r 3 h8)
    (cut1_3_z_7s r 4 h19)
    (cut1_4_z_us r 4 3 h23)
    (cut1_8_z_us r 4 1 h21)
    (cut1_9_z_8s r 4 h17)
    (cut1_7_z_9s r 4 h16)
    (cut8_3_z_us r 1 7 h24)
    (cut8_4_z_us r 1 3 h22)
    (cut8_1_z_us r 1 4 h25)
    (cut8_9_z_up r 1 8 h35)
    (cut8_7_z_9p r 1 h30)
    (cut9_3_z_up r 8 7 h28)
    (cut9_4_z_up r 8 3 h29)
    (cut9_1_z_up r 8 4 h27)
    (cut9_8_z_up r 8 1 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_3_9_us r 7 h10)
    (cut7_4_9_us r 3 h7)
    (cut7_1_9_us r 4 h15)
    (cut7_8_9_up r 1 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed30136 (r : Model) : Yes (asgn r) (seeds 30136) :=
  moveClause r 30136 (sparseMask 0xcd026702c304d9054705db07c70848088f08c508ec097d09cc09d00a410adf0b253151315531c3321b321f32553257326132a732a932e132fb32fd37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6713 r) rfl
  let h17 := neg h (eq6669 r) rfl
  let h18 := neg h (eq6614 r) rfl
  let h19 := neg h (eq6612 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1097 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq677 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq309 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 4 1 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h14)
    (cut3_1_7_us r 4 h18)
    (cut3_8_7_us r 1 h12)
    (cut3_10_7_8s r h6)
    (cut3_7_z_10s r 7 h11)
    (cut4_3_z_7s r 3 h13)
    (cut4_1_z_us r 3 4 h26)
    (cut4_8_z_us r 3 1 h20)
    (cut4_10_z_8s r 3 h9)
    (cut4_7_z_10s r 3 h8)
    (cut1_3_z_7s r 4 h19)
    (cut1_4_z_us r 4 3 h23)
    (cut1_8_z_us r 4 1 h21)
    (cut1_10_z_8s r 4 h17)
    (cut1_7_z_10s r 4 h16)
    (cut8_3_z_us r 1 7 h24)
    (cut8_4_z_us r 1 3 h22)
    (cut8_1_z_us r 1 4 h25)
    (cut8_10_z_up r 1 8 h30)
    (cut8_7_z_10p r 1 h27)
    (cut10_3_z_up r 8 7)
    (cut10_4_z_up r 8 3)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h10)
    (cut7_4_10_us r 3 h7)
    (cut7_1_10_us r 4 h15)
    (cut7_8_10_up r 1 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed30137 (r : Model) : Yes (asgn r) (seeds 30137) :=
  moveClause r 30137 (sparseMask 0xc5037503d003e204d804ea056305da05ec061506c006d0087308f6092f094b096e0aaf0adf0b3330d130d531a131a531f1322f32313239326f327132d332d532ef336f338335bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6692 r) rfl
  let h18 := neg h (eq6654 r) rfl
  let h19 := neg h (eq6652 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 2 9 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_5_us r 3 h16)
    (cut3_2_5_us r 4 h20)
    (cut3_9_5_us r 2 h14)
    (cut3_8_5_9s r h6)
    (cut3_5_z_8s r 5 h13)
    (cut4_3_z_5s r 3 h15)
    (cut4_2_z_us r 3 4 h25)
    (cut4_9_z_us r 3 2 h22)
    (cut4_8_z_9s r 3 h9)
    (cut4_5_z_8s r 3 h11)
    (cut2_3_z_5s r 4 h21)
    (cut2_4_z_us r 4 3 h24)
    (cut2_9_z_us r 4 2 h23)
    (cut2_8_z_9s r 4 h17)
    (cut2_5_z_8s r 4 h19)
    (cut9_3_z_up r 2 5 h29)
    (cut9_4_z_up r 2 3 h31)
    (cut9_2_z_up r 2 4 h27)
    (cut9_8_z_up r 2 9 h34)
    (cut9_5_z_up r 2 8 h33)
    (cut8_3_9_up r 5 h28)
    (cut8_4_9_up r 3 h30)
    (cut8_2_9_up r 4 h26)
    (cut8_9_z_up r 9 2 h35)
    (cut8_5_9_up r 8 h32)
    (cut5_3_8_us r 5 h12)
    (cut5_4_8_us r 3 h10)
    (cut5_2_8_us r 4 h18)
    (cut5_9_8_us r 2 h8)
    (cut5_8_z_9s r 8 h7)

theorem seed30138 (r : Model) : Yes (asgn r) (seeds 30138) :=
  moveClause r 30138 (sparseMask 0xc503750563061b090f099d09b50ab30adf0b3330d130d531d931dd3229322f3231323b3287328932e332e533013387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6720 r) rfl
  let h18 := neg h (eq6682 r) rfl
  let h19 := neg h (eq6680 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  sixTest r.q 3 4 2 10 9 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_5_us r 3 h16)
    (cut3_2_5_us r 4 h20)
    (cut3_10_5_us r 2 h14)
    (cut3_9_5_10s r h6)
    (cut3_5_z_9s r 5 h13)
    (cut4_3_z_5s r 3 h15)
    (cut4_2_z_us r 3 4 h25)
    (cut4_10_z_us r 3 2 h22)
    (cut4_9_z_10s r 3 h9)
    (cut4_5_z_9s r 3 h11)
    (cut2_3_z_5s r 4 h21)
    (cut2_4_z_us r 4 3 h24)
    (cut2_10_z_us r 4 2 h23)
    (cut2_9_z_10s r 4 h17)
    (cut2_5_z_9s r 4 h19)
    (cut10_3_z_up r 2 5)
    (cut10_4_z_up r 2 3)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut9_3_10_up r 5)
    (cut9_4_10_up r 3)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut5_3_9_us r 5 h12)
    (cut5_4_9_us r 3 h10)
    (cut5_2_9_us r 4 h18)
    (cut5_10_9_us r 2 h8)
    (cut5_9_z_10s r 9 h7)

theorem seed30139 (r : Model) : Yes (asgn r) (seeds 30139) :=
  moveClause r 30139 (sparseMask 0xc9030503d104c504d905c705db06ed07810791081b083d084b08a108c508ef0aa10adf0b6b3199319d31b131b5324132433249324b325d325f32c932cb33df3661366337633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq7261 r) rfl
  let h9 := neg h (eq7260 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6736 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq6662 r) rfl
  let h20 := neg h (eq6660 r) rfl
  let h21 := neg h (eq6650 r) rfl
  let h22 := neg h (eq6648 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq1056 r) rfl
  let h28 := neg h (eq1039 r) rfl
  let h29 := neg h (eq970 r) rfl
  let h30 := neg h (eq962 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq741 r) rfl
  let h33 := neg h (eq622 r) rfl
  let h34 := neg h (eq612 r) rfl
  let h35 := neg h (eq490 r) rfl
  sixTest r.q 3 4 8 2 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_6_us r 3 h18)
    (cut3_8_6_us r 4 h15)
    (cut3_2_6_8s r h8)
    (cut3_7_6_us r 2 h16)
    (cut3_6_z_7s r 6 h14)
    (cut4_3_z_6s r 3 h17)
    (cut4_8_z_us r 3 4 h24)
    (cut4_2_z_8s r 3 h21)
    (cut4_7_z_us r 3 2 h28)
    (cut4_6_z_7s r 3 h12)
    (cut8_3_z_us r 4 6 h33)
    (cut8_4_z_us r 4 3 h31)
    (cut8_2_z_us r 4 8 h35)
    (cut8_7_z_us r 4 2 h26)
    (cut8_6_z_us r 4 7 h29)
    (cut2_3_8_6s r h9)
    (cut2_4_8_us r 3 h22)
    (cut2_8_z_us r 8 4 h25)
    (cut2_7_8_us r 2 h20)
    (cut2_6_8_7s r h7)
    (cut7_3_z_us r 2 6 h34)
    (cut7_4_z_us r 2 3 h32)
    (cut7_8_z_us r 2 4 h23)
    (cut7_2_z_8s r 2 h19)
    (cut7_6_z_us r 2 7 h30)
    (cut6_3_7_us r 6 h13)
    (cut6_4_7_us r 3 h11)
    (cut6_8_7_us r 4 h10)
    (cut6_2_7_8s r h6)
    (cut6_7_z_us r 7 2 h27)

theorem seed30140 (r : Model) : Yes (asgn r) (seeds 30140) :=
  moveClause r 30140 (sparseMask 0xc5030503d103e204d904ea05db05ec061b06c006d008a108c508f6094b0957096e0aaf0adf0b6b3199319d31bd322f3231323732393287328932e332e533833563356538373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq7134 r) rfl
  let h9 := neg h (eq7133 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq6727 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6666 r) rfl
  let h20 := neg h (eq6650 r) rfl
  let h21 := neg h (eq6648 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1106 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 8 2 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_5_us r 3 h18)
    (cut3_8_5_us r 4 h16)
    (cut3_2_5_8s r h8)
    (cut3_9_5_us r 2 h15)
    (cut3_5_z_9s r 5 h14)
    (cut4_3_z_5s r 3 h17)
    (cut4_8_z_us r 3 4 h24)
    (cut4_2_z_8s r 3 h20)
    (cut4_9_z_us r 3 2 h23)
    (cut4_5_z_9s r 3 h12)
    (cut8_3_z_us r 4 5 h27)
    (cut8_4_z_us r 4 3 h26)
    (cut8_2_z_us r 4 8 h28)
    (cut8_9_z_up r 4 2 h35)
    (cut8_5_z_9p r 4 h32)
    (cut2_3_8_5s r h9)
    (cut2_4_8_us r 3 h21)
    (cut2_8_z_us r 8 4 h25)
    (cut2_9_8_us r 2 h19)
    (cut2_5_8_9s r h7)
    (cut9_3_z_up r 2 5 h30)
    (cut9_4_z_up r 2 3 h31)
    (cut9_8_z_up r 2 4 h34)
    (cut9_2_z_up r 2 8 h29)
    (cut9_5_z_up r 2 9 h33)
    (cut5_3_9_us r 5 h13)
    (cut5_4_9_us r 3 h11)
    (cut5_8_9_us r 4 h10)
    (cut5_2_9_8s r h6)
    (cut5_9_z_us r 9 2 h22)

theorem seed30141 (r : Model) : Yes (asgn r) (seeds 30141) :=
  moveClause r 30141 (sparseMask 0xcd030b03bc03d003e204d904ea05db05ec07bb084b085608c508ef08f6092f094b0968096e0aa90adf0b7131d131d531f132553257326132633277327932db32dd376b376d383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq7394 r) rfl
  let h8 := neg h (eq7393 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6748 r) rfl
  let h15 := neg h (eq6743 r) rfl
  let h16 := neg h (eq6742 r) rfl
  let h17 := neg h (eq6692 r) rfl
  let h18 := neg h (eq6678 r) rfl
  let h19 := neg h (eq6676 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq489 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 4 9 2 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_4_7_us r 3 h16)
    (cut3_9_7_us r 4 h13)
    (cut3_2_7_9s r h7)
    (cut3_8_7_us r 2 h14)
    (cut3_7_z_8s r 7 h12)
    (cut4_3_z_7s r 3 h15)
    (cut4_9_z_us r 3 4 h20)
    (cut4_2_z_9s r 3 h18)
    (cut4_8_z_us r 3 2 h23)
    (cut4_7_z_8s r 3 h10)
    (cut9_3_z_up r 4 7 h30)
    (cut9_4_z_up r 4 3 h31)
    (cut9_2_z_up r 4 9 h29)
    (cut9_8_z_up r 4 2 h33)
    (cut9_7_z_up r 4 8 h32)
    (cut2_3_9_7s r h8)
    (cut2_4_9_us r 3 h19)
    (cut2_9_z_us r 9 4 h21)
    (cut2_8_9_us r 2 h17)
    (cut2_7_9_8s r h6)
    (cut8_3_z_us r 2 7 h26)
    (cut8_4_z_us r 2 3 h25)
    (cut8_9_z_up r 2 4 h35)
    (cut8_2_z_9p r 2 h28)
    (cut8_7_z_us r 2 8 h24)
    (cut7_3_8_us r 7 h11)
    (cut7_4_8_us r 3 h9)
    (cut7_9_8_up r 4 h34)
    (cut7_2_8_9p r h27)
    (cut7_8_z_us r 8 2 h22)

theorem seed30142 (r : Model) : Yes (asgn r) (seeds 30142) :=
  moveClause r 30142 (sparseMask 0x6901030145020102810625063d06ff097109bf09c709e109fd0a1d30bb30bd3109310b3119311d3147314f3213321732b932bb32f732f9338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6607 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq6577 r) rfl
  let h20 := neg h (eq6576 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq800 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq322 r) rfl
  let h28 := neg h (eq258 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq54 r) rfl
  sixTest r.q 4 0 1 5 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h21)
    (cut4_1_6_us r 0 h17)
    (cut4_5_6_us r 1 h12)
    (cut4_10_6_5s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut0_4_z_6s r 4 h22)
    (cut0_1_z_us r 4 0 h28)
    (cut0_5_z_us r 4 1 h26)
    (cut0_10_z_5s r 4 h20)
    (cut0_6_z_10s r 4 h16)
    (cut1_4_z_6s r 0 h18)
    (cut1_0_z_us r 0 4 h30)
    (cut1_5_z_us r 0 1 h25)
    (cut1_10_z_5s r 0 h19)
    (cut1_6_z_10s r 0 h14)
    (cut5_4_z_6s r 1 h11)
    (cut5_0_z_us r 1 4 h29)
    (cut5_1_z_us r 1 0 h27)
    (cut5_10_z_us r 1 5 h24)
    (cut5_6_z_10s r 1 h8)
    (cut10_4_z_up r 5 6)
    (cut10_0_z_up r 5 4)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut6_4_10_us r 6 h9)
    (cut6_0_10_us r 4 h15)
    (cut6_1_10_us r 0 h13)
    (cut6_5_10_us r 1 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed30143 (r : Model) : Yes (asgn r) (seeds 30143) :=
  moveClause r 30143 (sparseMask 0x6900ff016d018f0201029902af05b105c7060f06af07030719078107b5083d09e109fd0a2b30b730b930d730db30e930f1312b312d3161316532af32c532c733413351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7187 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6564 r) rfl
  let h18 := neg h (eq6560 r) rfl
  let h19 := neg h (eq6553 r) rfl
  let h20 := neg h (eq6551 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 0 1 6 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_1_5_us r 0 h19)
    (cut4_6_5_us r 1 h12)
    (cut4_7_5_6s r h6)
    (cut4_5_z_7s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_1_z_us r 4 0 h32)
    (cut0_6_z_us r 4 1 h26)
    (cut0_7_z_6s r 4 h16)
    (cut0_5_z_7s r 4 h18)
    (cut1_4_z_5s r 0 h20)
    (cut1_0_z_us r 0 4 h35)
    (cut1_6_z_us r 0 1 h25)
    (cut1_7_z_6s r 0 h15)
    (cut1_5_z_7s r 0 h14)
    (cut6_4_z_us r 1 5 h29)
    (cut6_0_z_us r 1 4 h34)
    (cut6_1_z_us r 1 0 h31)
    (cut6_7_z_us r 1 6 h23)
    (cut6_5_z_7s r 1 h7)
    (cut7_4_z_us r 6 5 h28)
    (cut7_0_z_us r 6 4 h33)
    (cut7_1_z_us r 6 0 h30)
    (cut7_6_z_us r 6 1 h24)
    (cut7_5_z_us r 6 7 h27)
    (cut5_4_7_us r 5 h10)
    (cut5_0_7_us r 4 h17)
    (cut5_1_7_us r 0 h13)
    (cut5_6_7_us r 1 h8)
    (cut5_7_z_6s r 7 h9)

theorem seed30144 (r : Model) : Yes (asgn r) (seeds 30144) :=
  moveClause r 30144 (sparseMask 0x6900ff016d01ab0201029902c305b105db061506c1070307190791086908e309e109fd0a2b30b730b930d730db30f330fb31353137319f31a332af32d332d533453363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7188 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6569 r) rfl
  let h18 := neg h (eq6565 r) rfl
  let h19 := neg h (eq6553 r) rfl
  let h20 := neg h (eq6551 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 0 1 6 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_1_5_us r 0 h19)
    (cut4_6_5_us r 1 h12)
    (cut4_8_5_6s r h6)
    (cut4_5_z_8s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_1_z_us r 4 0 h32)
    (cut0_6_z_us r 4 1 h26)
    (cut0_8_z_6s r 4 h16)
    (cut0_5_z_8s r 4 h18)
    (cut1_4_z_5s r 0 h20)
    (cut1_0_z_us r 0 4 h35)
    (cut1_6_z_us r 0 1 h25)
    (cut1_8_z_6s r 0 h15)
    (cut1_5_z_8s r 0 h14)
    (cut6_4_z_us r 1 5 h29)
    (cut6_0_z_us r 1 4 h34)
    (cut6_1_z_us r 1 0 h31)
    (cut6_8_z_us r 1 6 h23)
    (cut6_5_z_8s r 1 h7)
    (cut8_4_z_us r 6 5 h28)
    (cut8_0_z_us r 6 4 h33)
    (cut8_1_z_us r 6 0 h30)
    (cut8_6_z_us r 6 1 h24)
    (cut8_5_z_us r 6 8 h27)
    (cut5_4_8_us r 5 h10)
    (cut5_0_8_us r 4 h17)
    (cut5_1_8_us r 0 h13)
    (cut5_6_8_us r 1 h8)
    (cut5_8_z_6s r 8 h9)

theorem seed30145 (r : Model) : Yes (asgn r) (seeds 30145) :=
  moveClause r 30145 (sparseMask 0x6900ff01aa01c0020102c202d405da05ec061506c006d0087308f609130921096e09e109fd0a4930b730b930d730db30f330fb319f31a331b731ef32b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6663 r) rfl
  let h14 := neg h (eq6653 r) rfl
  let h15 := neg h (eq6651 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6553 r) rfl
  let h19 := neg h (eq6551 r) rfl
  let h20 := neg h (eq6536 r) rfl
  let h21 := neg h (eq6535 r) rfl
  let h22 := neg h (eq1170 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq258 r) rfl
  let h25 := neg h (eq54 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq354 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 4 0 1 9 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h20)
    (cut4_1_5_us r 0 h18)
    (cut4_9_5_us r 1 h11)
    (cut4_8_5_9s r h6)
    (cut4_5_z_8s r 5 h10)
    (cut0_4_z_5s r 4 h21)
    (cut0_1_z_us r 4 0 h24)
    (cut0_9_z_us r 4 1 h23)
    (cut0_8_z_9s r 4 h13)
    (cut0_5_z_8s r 4 h17)
    (cut1_4_z_5s r 0 h19)
    (cut1_0_z_us r 0 4 h25)
    (cut1_9_z_us r 0 1 h22)
    (cut1_8_z_9s r 0 h12)
    (cut1_5_z_8s r 0 h15)
    (cut9_4_z_up r 1 5 h31)
    (cut9_0_z_up r 1 4 h27)
    (cut9_1_z_up r 1 0 h29)
    (cut9_8_z_up r 1 9 h34)
    (cut9_5_z_up r 1 8 h33)
    (cut8_4_9_up r 5 h30)
    (cut8_0_9_up r 4 h26)
    (cut8_1_9_up r 0 h28)
    (cut8_9_z_up r 9 1 h35)
    (cut8_5_9_up r 8 h32)
    (cut5_4_8_us r 5 h9)
    (cut5_0_8_us r 4 h16)
    (cut5_1_8_us r 0 h14)
    (cut5_9_8_us r 1 h8)
    (cut5_8_z_9s r 8 h7)

theorem seed30146 (r : Model) : Yes (asgn r) (seeds 30146) :=
  moveClause r 30146 (sparseMask 0xa3010301450315038f0625065506ff097109bf09c709fd0a5d0a8b30bb30bd3109310d311b311f3147314f3215321932b932bb32f732f9338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6607 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq6578 r) rfl
  let h20 := neg h (eq6576 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq812 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 4 0 2 5 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h21)
    (cut4_2_6_us r 0 h17)
    (cut4_5_6_us r 2 h12)
    (cut4_10_6_5s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut0_4_z_6s r 4 h22)
    (cut0_2_z_us r 4 0 h28)
    (cut0_5_z_us r 4 2 h26)
    (cut0_10_z_5s r 4 h20)
    (cut0_6_z_10s r 4 h16)
    (cut2_4_z_6s r 0 h18)
    (cut2_0_z_us r 0 4 h30)
    (cut2_5_z_us r 0 2 h25)
    (cut2_10_z_5s r 0 h19)
    (cut2_6_z_10s r 0 h14)
    (cut5_4_z_6s r 2 h11)
    (cut5_0_z_us r 2 4 h29)
    (cut5_2_z_us r 2 0 h27)
    (cut5_10_z_us r 2 5 h24)
    (cut5_6_z_10s r 2 h8)
    (cut10_4_z_up r 5 6)
    (cut10_0_z_up r 5 4)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut6_4_10_us r 6 h9)
    (cut6_0_10_us r 4 h15)
    (cut6_2_10_us r 0 h13)
    (cut6_5_10_us r 2 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed30147 (r : Model) : Yes (asgn r) (seeds 30147) :=
  moveClause r 30147 (sparseMask 0xa300ff016d01c0031503a703e205b105ec061b06d00703072f079e0901096109fd0a5d0a9730b730b930d930dd30fd3105313f314331d931dd32af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6574 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq921 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 0 2 6 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_2_5_us r 0 h19)
    (cut4_6_5_us r 2 h12)
    (cut4_9_5_6s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_2_z_us r 4 0 h28)
    (cut0_6_z_us r 4 2 h25)
    (cut0_9_z_6s r 4 h16)
    (cut0_5_z_9s r 4 h18)
    (cut2_4_z_5s r 0 h20)
    (cut2_0_z_us r 0 4 h30)
    (cut2_6_z_us r 0 2 h24)
    (cut2_9_z_6s r 0 h15)
    (cut2_5_z_9s r 0 h14)
    (cut6_4_z_us r 2 5 h26)
    (cut6_0_z_us r 2 4 h29)
    (cut6_2_z_us r 2 0 h27)
    (cut6_9_z_us r 2 6 h23)
    (cut6_5_z_9s r 2 h7)
    (cut9_4_z_up r 6 5 h33)
    (cut9_0_z_up r 6 4 h31)
    (cut9_2_z_up r 6 0 h32)
    (cut9_6_z_up r 6 2 h35)
    (cut9_5_z_up r 6 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_0_9_us r 4 h17)
    (cut5_2_9_us r 0 h13)
    (cut5_6_9_us r 2 h8)
    (cut5_9_z_6s r 9 h9)

theorem seed30148 (r : Model) : Yes (asgn r) (seeds 30148) :=
  moveClause r 30148 (sparseMask 0xdd0103014501c00423049704ea05ec0625066d06d006f9079e08fd0957096109fd0ac10aed30bb30bd30ff313d3145323932413243328b328d32b932bb32e732e93377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6728 r) rfl
  let h18 := neg h (eq6606 r) rfl
  let h19 := neg h (eq6602 r) rfl
  let h20 := neg h (eq6571 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq589 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 0 3 5 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h21)
    (cut4_3_6_us r 0 h15)
    (cut4_5_6_us r 3 h12)
    (cut4_9_6_5s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut0_4_z_6s r 4 h22)
    (cut0_3_z_us r 4 0 h28)
    (cut0_5_z_us r 4 3 h26)
    (cut0_9_z_5s r 4 h20)
    (cut0_6_z_9s r 4 h19)
    (cut3_4_z_6s r 0 h16)
    (cut3_0_z_us r 0 4 h30)
    (cut3_5_z_us r 0 3 h25)
    (cut3_9_z_5s r 0 h17)
    (cut3_6_z_9s r 0 h14)
    (cut5_4_z_6s r 3 h11)
    (cut5_0_z_us r 3 4 h29)
    (cut5_3_z_us r 3 0 h27)
    (cut5_9_z_us r 3 5 h24)
    (cut5_6_z_9s r 3 h8)
    (cut9_4_z_up r 5 6 h33)
    (cut9_0_z_up r 5 4 h31)
    (cut9_3_z_up r 5 0 h32)
    (cut9_5_z_up r 5 3 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut6_4_9_us r 6 h9)
    (cut6_0_9_us r 4 h18)
    (cut6_3_9_us r 0 h13)
    (cut6_5_9_us r 3 h7)
    (cut6_9_z_us r 9 5 h23)

theorem seed30149 (r : Model) : Yes (asgn r) (seeds 30149) :=
  moveClause r 30149 (sparseMask 0xdd01030145042304970625066d06ff097109bf09c709fd0ac10aed30bb30bd31093147314f323b3241324332a332a532b932bb32f732f9338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6729 r) rfl
  let h18 := neg h (eq6611 r) rfl
  let h19 := neg h (eq6607 r) rfl
  let h20 := neg h (eq6576 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq589 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 5 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h21)
    (cut4_3_6_us r 0 h15)
    (cut4_5_6_us r 3 h12)
    (cut4_10_6_5s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut0_4_z_6s r 4 h22)
    (cut0_3_z_us r 4 0 h28)
    (cut0_5_z_us r 4 3 h26)
    (cut0_10_z_5s r 4 h20)
    (cut0_6_z_10s r 4 h19)
    (cut3_4_z_6s r 0 h16)
    (cut3_0_z_us r 0 4 h30)
    (cut3_5_z_us r 0 3 h25)
    (cut3_10_z_5s r 0 h17)
    (cut3_6_z_10s r 0 h14)
    (cut5_4_z_6s r 3 h11)
    (cut5_0_z_us r 3 4 h29)
    (cut5_3_z_us r 3 0 h27)
    (cut5_10_z_us r 3 5 h24)
    (cut5_6_z_10s r 3 h8)
    (cut10_4_z_up r 5 6)
    (cut10_0_z_up r 5 4)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut6_4_10_us r 6 h9)
    (cut6_0_10_us r 4 h18)
    (cut6_3_10_us r 0 h13)
    (cut6_5_10_us r 3 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed30150 (r : Model) : Yes (asgn r) (seeds 30150) :=
  moveClause r 30150 (sparseMask 0xdd00ff016d01ab042304af04d905b105db061506c1070307450791086908e309fd0ac10af930b730b930f330fb3135322f3231324b326f327132af32d332d533453363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7188 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6756 r) rfl
  let h14 := neg h (eq6755 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6569 r) rfl
  let h20 := neg h (eq6565 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq622 r) rfl
  let h31 := neg h (eq601 r) rfl
  let h32 := neg h (eq531 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 6 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_3_5_us r 0 h16)
    (cut4_6_5_us r 3 h12)
    (cut4_8_5_6s r h6)
    (cut4_5_z_8s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_3_z_us r 4 0 h32)
    (cut0_6_z_us r 4 3 h26)
    (cut0_8_z_6s r 4 h18)
    (cut0_5_z_8s r 4 h20)
    (cut3_4_z_5s r 0 h17)
    (cut3_0_z_us r 0 4 h35)
    (cut3_6_z_us r 0 3 h25)
    (cut3_8_z_6s r 0 h15)
    (cut3_5_z_8s r 0 h14)
    (cut6_4_z_us r 3 5 h29)
    (cut6_0_z_us r 3 4 h34)
    (cut6_3_z_us r 3 0 h31)
    (cut6_8_z_us r 3 6 h23)
    (cut6_5_z_8s r 3 h7)
    (cut8_4_z_us r 6 5 h28)
    (cut8_0_z_us r 6 4 h33)
    (cut8_3_z_us r 6 0 h30)
    (cut8_6_z_us r 6 3 h24)
    (cut8_5_z_us r 6 8 h27)
    (cut5_4_8_us r 5 h10)
    (cut5_0_8_us r 4 h19)
    (cut5_3_8_us r 0 h13)
    (cut5_6_8_us r 3 h8)
    (cut5_8_z_6s r 8 h9)

theorem seed30151 (r : Model) : Yes (asgn r) (seeds 30151) :=
  moveClause r 30151 (sparseMask 0xdd00ff016d01c0042304af04ea05b105ec061b06d007030745079e0901096109fd0ac10af930b730b930fd3105313f322f3231324d3287328932af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6603 r) rfl
  let h19 := neg h (eq6574 r) rfl
  let h20 := neg h (eq6570 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 0 3 6 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_3_5_us r 0 h16)
    (cut4_6_5_us r 3 h12)
    (cut4_9_5_6s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_3_z_us r 4 0 h28)
    (cut0_6_z_us r 4 3 h25)
    (cut0_9_z_6s r 4 h18)
    (cut0_5_z_9s r 4 h20)
    (cut3_4_z_5s r 0 h17)
    (cut3_0_z_us r 0 4 h30)
    (cut3_6_z_us r 0 3 h24)
    (cut3_9_z_6s r 0 h15)
    (cut3_5_z_9s r 0 h14)
    (cut6_4_z_us r 3 5 h26)
    (cut6_0_z_us r 3 4 h29)
    (cut6_3_z_us r 3 0 h27)
    (cut6_9_z_us r 3 6 h23)
    (cut6_5_z_9s r 3 h7)
    (cut9_4_z_up r 6 5 h33)
    (cut9_0_z_up r 6 4 h31)
    (cut9_3_z_up r 6 0 h32)
    (cut9_6_z_up r 6 3 h35)
    (cut9_5_z_up r 6 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_0_9_us r 4 h19)
    (cut5_3_9_us r 0 h13)
    (cut5_6_9_us r 3 h8)
    (cut5_9_z_6s r 9 h9)

theorem seed30152 (r : Model) : Yes (asgn r) (seeds 30152) :=
  moveClause r 30152 (sparseMask 0xdd00ff016d042304af05b1062107030745097509c709fd0ac10af930b730b93107310f3149322f3231324f329f32a132af32f332f5334d338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6608 r) rfl
  let h19 := neg h (eq6579 r) rfl
  let h20 := neg h (eq6575 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 6 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h21)
    (cut4_3_5_us r 0 h16)
    (cut4_6_5_us r 3 h12)
    (cut4_10_5_6s r h6)
    (cut4_5_z_10s r 5 h11)
    (cut0_4_z_5s r 4 h22)
    (cut0_3_z_us r 4 0 h28)
    (cut0_6_z_us r 4 3 h25)
    (cut0_10_z_6s r 4 h18)
    (cut0_5_z_10s r 4 h20)
    (cut3_4_z_5s r 0 h17)
    (cut3_0_z_us r 0 4 h30)
    (cut3_6_z_us r 0 3 h24)
    (cut3_10_z_6s r 0 h15)
    (cut3_5_z_10s r 0 h14)
    (cut6_4_z_us r 3 5 h26)
    (cut6_0_z_us r 3 4 h29)
    (cut6_3_z_us r 3 0 h27)
    (cut6_10_z_us r 3 6 h23)
    (cut6_5_z_10s r 3 h7)
    (cut10_4_z_up r 6 5)
    (cut10_0_z_up r 6 4)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h10)
    (cut5_0_10_us r 4 h19)
    (cut5_3_10_us r 0 h13)
    (cut5_6_10_us r 3 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed30153 (r : Model) : Yes (asgn r) (seeds 30153) :=
  moveClause r 30153 (sparseMask 0xdd0103018f01c0042304c504ea05c705ec06f9079e07cb080708560905096909fd0ac10b0330bb30bd313d3145317d324132433263328b328d32bd32e732e933e333f933fb36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6634 r) rfl
  let h19 := neg h (eq6606 r) rfl
  let h20 := neg h (eq6602 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 0 3 7 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h21)
    (cut4_3_6_us r 0 h16)
    (cut4_7_6_us r 3 h12)
    (cut4_9_6_7s r h6)
    (cut4_6_z_9s r 6 h11)
    (cut0_4_z_6s r 4 h22)
    (cut0_3_z_us r 4 0 h28)
    (cut0_7_z_us r 4 3 h25)
    (cut0_9_z_7s r 4 h18)
    (cut0_6_z_9s r 4 h20)
    (cut3_4_z_6s r 0 h17)
    (cut3_0_z_us r 0 4 h30)
    (cut3_7_z_us r 0 3 h24)
    (cut3_9_z_7s r 0 h15)
    (cut3_6_z_9s r 0 h14)
    (cut7_4_z_us r 3 6 h26)
    (cut7_0_z_us r 3 4 h29)
    (cut7_3_z_us r 3 0 h27)
    (cut7_9_z_us r 3 7 h23)
    (cut7_6_z_9s r 3 h7)
    (cut9_4_z_up r 7 6 h33)
    (cut9_0_z_up r 7 4 h31)
    (cut9_3_z_up r 7 0 h32)
    (cut9_7_z_up r 7 3 h35)
    (cut9_6_z_up r 7 9 h34)
    (cut6_4_9_us r 6 h10)
    (cut6_0_9_us r 4 h19)
    (cut6_3_9_us r 0 h13)
    (cut6_7_9_us r 3 h8)
    (cut6_9_z_7s r 9 h9)

theorem seed30154 (r : Model) : Yes (asgn r) (seeds 30154) :=
  moveClause r 30154 (sparseMask 0xdd00ff01ab042304d905db060906c106f30791087d08b308e309fd0ac10b0b30b730b930df30e73133313b322f3231324532473273327532b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7195 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6758 r) rfl
  let h15 := neg h (eq6757 r) rfl
  let h16 := neg h (eq6735 r) rfl
  let h17 := neg h (eq6734 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6601 r) rfl
  let h21 := neg h (eq6597 r) rfl
  let h22 := neg h (eq6559 r) rfl
  let h23 := neg h (eq6555 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1139 r) rfl
  let h27 := neg h (eq1115 r) rfl
  let h28 := neg h (eq1088 r) rfl
  let h29 := neg h (eq970 r) rfl
  let h30 := neg h (eq866 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq622 r) rfl
  let h33 := neg h (eq531 r) rfl
  let h34 := neg h (eq215 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 8 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h24)
    (cut4_3_5_us r 0 h18)
    (cut4_8_5_us r 3 h13)
    (cut4_6_5_8s r h6)
    (cut4_5_z_6s r 5 h12)
    (cut0_4_z_5s r 4 h25)
    (cut0_3_z_us r 4 0 h33)
    (cut0_8_z_us r 4 3 h28)
    (cut0_6_z_8s r 4 h21)
    (cut0_5_z_6s r 4 h23)
    (cut3_4_z_5s r 0 h19)
    (cut3_0_z_us r 0 4 h35)
    (cut3_8_z_us r 0 3 h27)
    (cut3_6_z_8s r 0 h15)
    (cut3_5_z_6s r 0 h17)
    (cut8_4_z_us r 3 5 h31)
    (cut8_0_z_us r 3 4 h34)
    (cut8_3_z_us r 3 0 h32)
    (cut8_6_z_us r 3 8 h29)
    (cut8_5_z_us r 3 6 h30)
    (cut6_4_8_us r 5 h10)
    (cut6_0_8_us r 4 h20)
    (cut6_3_8_us r 0 h14)
    (cut6_8_z_us r 8 3 h26)
    (cut6_5_8_us r 6 h7)
    (cut5_4_6_us r 5 h11)
    (cut5_0_6_us r 4 h22)
    (cut5_3_6_us r 0 h16)
    (cut5_8_6_us r 3 h9)
    (cut5_6_z_8s r 6 h8)

theorem seed30155 (r : Model) : Yes (asgn r) (seeds 30155) :=
  moveClause r 30155 (sparseMask 0xdd00ff01c0042304ea05ec060f06d007c108560913093d096909fd0ac10b1130b730b930e930f1317b3183322f32313259325b328f329132b532c532c732ed335b337d337f35e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6771 r) rfl
  let h16 := neg h (eq6745 r) rfl
  let h17 := neg h (eq6744 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6637 r) rfl
  let h21 := neg h (eq6633 r) rfl
  let h22 := neg h (eq6564 r) rfl
  let h23 := neg h (eq6560 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1206 r) rfl
  let h27 := neg h (eq1184 r) rfl
  let h28 := neg h (eq1163 r) rfl
  let h29 := neg h (eq531 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 0 3 9 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h24)
    (cut4_3_5_us r 0 h18)
    (cut4_9_5_us r 3 h13)
    (cut4_7_5_9s r h6)
    (cut4_5_z_7s r 5 h12)
    (cut0_4_z_5s r 4 h25)
    (cut0_3_z_us r 4 0 h29)
    (cut0_9_z_us r 4 3 h28)
    (cut0_7_z_9s r 4 h21)
    (cut0_5_z_7s r 4 h23)
    (cut3_4_z_5s r 0 h19)
    (cut3_0_z_us r 0 4 h30)
    (cut3_9_z_us r 0 3 h27)
    (cut3_7_z_9s r 0 h15)
    (cut3_5_z_7s r 0 h17)
    (cut9_4_z_up r 3 5 h33)
    (cut9_0_z_up r 3 4 h31)
    (cut9_3_z_up r 3 0 h32)
    (cut9_7_z_up r 3 9 h35)
    (cut9_5_z_up r 3 7 h34)
    (cut7_4_9_us r 5 h10)
    (cut7_0_9_us r 4 h20)
    (cut7_3_9_us r 0 h14)
    (cut7_9_z_us r 9 3 h26)
    (cut7_5_9_us r 7 h7)
    (cut5_4_7_us r 5 h11)
    (cut5_0_7_us r 4 h22)
    (cut5_3_7_us r 0 h16)
    (cut5_9_7_us r 3 h9)
    (cut5_7_z_9s r 7 h8)

theorem seed30156 (r : Model) : Yes (asgn r) (seeds 30156) :=
  moveClause r 30156 (sparseMask 0xdd00ff01aa01c0042304d804ea05da05ec061506c006d0087308f60913093d096e09fd0ac10b1130b730b930f330fb31b7322f3231326f3271329332b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6773 r) rfl
  let h13 := neg h (eq6756 r) rfl
  let h14 := neg h (eq6755 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6663 r) rfl
  let h18 := neg h (eq6569 r) rfl
  let h19 := neg h (eq6565 r) rfl
  let h20 := neg h (eq6536 r) rfl
  let h21 := neg h (eq6535 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 4 0 3 9 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h20)
    (cut4_3_5_us r 0 h15)
    (cut4_9_5_us r 3 h11)
    (cut4_8_5_9s r h6)
    (cut4_5_z_8s r 5 h10)
    (cut0_4_z_5s r 4 h21)
    (cut0_3_z_us r 4 0 h24)
    (cut0_9_z_us r 4 3 h23)
    (cut0_8_z_9s r 4 h17)
    (cut0_5_z_8s r 4 h19)
    (cut3_4_z_5s r 0 h16)
    (cut3_0_z_us r 0 4 h25)
    (cut3_9_z_us r 0 3 h22)
    (cut3_8_z_9s r 0 h12)
    (cut3_5_z_8s r 0 h14)
    (cut9_4_z_up r 3 5 h31)
    (cut9_0_z_up r 3 4 h27)
    (cut9_3_z_up r 3 0 h29)
    (cut9_8_z_up r 3 9 h34)
    (cut9_5_z_up r 3 8 h33)
    (cut8_4_9_up r 5 h30)
    (cut8_0_9_up r 4 h26)
    (cut8_3_9_up r 0 h28)
    (cut8_9_z_up r 9 3 h35)
    (cut8_5_9_up r 8 h32)
    (cut5_4_8_us r 5 h9)
    (cut5_0_8_us r 4 h18)
    (cut5_3_8_us r 0 h13)
    (cut5_9_8_us r 3 h8)
    (cut5_8_z_9s r 8 h7)

theorem seed30157 (r : Model) : Yes (asgn r) (seeds 30157) :=
  moveClause r 30157 (sparseMask 0xdd00ff01a6042304d605d8061506be0879098509a909d009fd0ac10b1530b730b930f330fb31bf322f3231326f327132ab32b732d332d53373339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6785 r) rfl
  let h13 := neg h (eq6756 r) rfl
  let h14 := neg h (eq6755 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6667 r) rfl
  let h18 := neg h (eq6569 r) rfl
  let h19 := neg h (eq6565 r) rfl
  let h20 := neg h (eq6536 r) rfl
  let h21 := neg h (eq6535 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 4 0 3 10 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h20)
    (cut4_3_5_us r 0 h15)
    (cut4_10_5_us r 3 h11)
    (cut4_8_5_10s r h6)
    (cut4_5_z_8s r 5 h10)
    (cut0_4_z_5s r 4 h21)
    (cut0_3_z_us r 4 0 h24)
    (cut0_10_z_us r 4 3 h23)
    (cut0_8_z_10s r 4 h17)
    (cut0_5_z_8s r 4 h19)
    (cut3_4_z_5s r 0 h16)
    (cut3_0_z_us r 0 4 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_8_z_10s r 0 h12)
    (cut3_5_z_8s r 0 h14)
    (cut10_4_z_up r 3 5)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut8_4_10_up r 5 h28)
    (cut8_0_10_up r 4 h26)
    (cut8_3_10_up r 0 h27)
    (cut8_10_z_up r 10 3 h30)
    (cut8_5_10_up r 8 h29)
    (cut5_4_8_us r 5 h9)
    (cut5_0_8_us r 4 h18)
    (cut5_3_8_us r 0 h13)
    (cut5_10_8_us r 3 h8)
    (cut5_8_z_10s r 8 h7)

theorem seed30158 (r : Model) : Yes (asgn r) (seeds 30158) :=
  moveClause r 30158 (sparseMask 0xdd010701a6042304d605d807bb0848087908ec098509a909cc09d009fd0ac10b1530bf30c13171317931bf325532573277327932ab32d132db32dd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7453 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6632 r) rfl
  let h17 := neg h (eq6628 r) rfl
  let h18 := neg h (eq6540 r) rfl
  let h19 := neg h (eq6539 r) rfl
  let h20 := neg h (eq1238 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := pos h (eq212 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq749 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 4 0 3 10 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_7_us r 4 h18)
    (cut4_3_7_us r 0 h13)
    (cut4_10_7_us r 3 h9)
    (cut4_8_7_10s r h6)
    (cut4_7_z_8s r 7 h8)
    (cut0_4_z_7s r 4 h19)
    (cut0_3_z_us r 4 0 h22)
    (cut0_10_z_us r 4 3 h21)
    (cut0_8_z_10s r 4 h15)
    (cut0_7_z_8s r 4 h17)
    (cut3_4_z_7s r 0 h14)
    (cut3_0_z_us r 0 4 h23)
    (cut3_10_z_us r 0 3 h20)
    (cut3_8_z_10s r 0 h10)
    (cut3_7_z_8s r 0 h12)
    (cut10_4_z_up r 3 7)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_8_z_up r 3 10)
    (cut10_7_z_up r 3 8)
    (cut8_4_10_up r 7 h26)
    (cut8_0_10_up r 4 h24)
    (cut8_3_10_up r 0 h25)
    (cut8_10_z_up r 10 3 h30)
    (cut8_7_10_up r 8 h27)
    (cut7_4_8_us r 7 h7)
    (cut7_0_8_us r 4 h16)
    (cut7_3_8_us r 0 h11)
    (cut7_10_8_up r 3 h29)
    (cut7_8_z_10p r 8 h28)

theorem seed30159 (r : Model) : Yes (asgn r) (seeds 30159) :=
  moveClause r 30159 (sparseMask 0xdd00ff0423061b090f098509a909fd0ac10b1530b730b930fd310531f3322f32313287328932ad32b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6693 r) rfl
  let h18 := neg h (eq6574 r) rfl
  let h19 := neg h (eq6570 r) rfl
  let h20 := neg h (eq6536 r) rfl
  let h21 := neg h (eq6535 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 10 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h20)
    (cut4_3_5_us r 0 h15)
    (cut4_10_5_us r 3 h11)
    (cut4_9_5_10s r h6)
    (cut4_5_z_9s r 5 h10)
    (cut0_4_z_5s r 4 h21)
    (cut0_3_z_us r 4 0 h24)
    (cut0_10_z_us r 4 3 h23)
    (cut0_9_z_10s r 4 h17)
    (cut0_5_z_9s r 4 h19)
    (cut3_4_z_5s r 0 h16)
    (cut3_0_z_us r 0 4 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_9_z_10s r 0 h12)
    (cut3_5_z_9s r 0 h14)
    (cut10_4_z_up r 3 5)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut9_4_10_up r 5)
    (cut9_0_10_up r 4)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_5_10_up r 9)
    (cut5_4_9_us r 5 h9)
    (cut5_0_9_us r 4 h18)
    (cut5_3_9_us r 0 h13)
    (cut5_10_9_us r 3 h8)
    (cut5_9_z_10s r 9 h7)

theorem seed30160 (r : Model) : Yes (asgn r) (seeds 30160) :=
  moveClause r 30160 (sparseMask 0xdd0103042306f9090f098509a909fd0ac10b1530bb30bd313d314531f332413243328b328d32ad32c332e732e93403341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7334 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6693 r) rfl
  let h18 := neg h (eq6606 r) rfl
  let h19 := neg h (eq6602 r) rfl
  let h20 := neg h (eq6538 r) rfl
  let h21 := neg h (eq6537 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq531 r) rfl
  let h25 := neg h (eq112 r) rfl
  sixTest r.q 4 0 3 10 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h20)
    (cut4_3_6_us r 0 h15)
    (cut4_10_6_us r 3 h11)
    (cut4_9_6_10s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut0_4_z_6s r 4 h21)
    (cut0_3_z_us r 4 0 h24)
    (cut0_10_z_us r 4 3 h23)
    (cut0_9_z_10s r 4 h17)
    (cut0_6_z_9s r 4 h19)
    (cut3_4_z_6s r 0 h16)
    (cut3_0_z_us r 0 4 h25)
    (cut3_10_z_us r 0 3 h22)
    (cut3_9_z_10s r 0 h12)
    (cut3_6_z_9s r 0 h14)
    (cut10_4_z_up r 3 6)
    (cut10_0_z_up r 3 4)
    (cut10_3_z_up r 3 0)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut9_4_10_up r 6)
    (cut9_0_10_up r 4)
    (cut9_3_10_up r 0)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut6_4_9_us r 6 h9)
    (cut6_0_9_us r 4 h18)
    (cut6_3_9_us r 0 h13)
    (cut6_10_9_us r 3 h8)
    (cut6_9_z_10s r 9 h7)

theorem seed30161 (r : Model) : Yes (asgn r) (seeds 30161) :=
  moveClause r 30161 (sparseMask 0x103014501df02810625063d06ff098509bf09c709fd0a4d0b81306f307530bb30bd310b3147314f321732b932bb32c332f732f9338b338d34e734e9353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq7072 r) rfl
  let h8 := neg h (eq7071 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6824 r) rfl
  let h12 := neg h (eq6823 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6711 r) rfl
  let h17 := neg h (eq6611 r) rfl
  let h18 := neg h (eq6607 r) rfl
  let h19 := neg h (eq6577 r) rfl
  let h20 := neg h (eq6538 r) rfl
  let h21 := neg h (eq6537 r) rfl
  let h22 := neg h (eq6502 r) rfl
  let h23 := neg h (eq6499 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq1249 r) rfl
  let h26 := neg h (eq1220 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq322 r) rfl
  let h30 := neg h (eq164 r) rfl
  sixTest r.q 4 0 5 1 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_6_us r 4 h20)
    (cut4_5_6_us r 0 h15)
    (cut4_1_6_5s r h7)
    (cut4_10_6_us r 1 h13)
    (cut4_6_z_10s r 6 h12)
    (cut0_4_z_6s r 4 h21)
    (cut0_5_z_us r 4 0 h28)
    (cut0_1_z_5s r 4 h23)
    (cut0_10_z_us r 4 1 h26)
    (cut0_6_z_10s r 4 h18)
    (cut5_4_z_6s r 0 h14)
    (cut5_0_z_us r 0 4 h30)
    (cut5_1_z_us r 0 5 h29)
    (cut5_10_z_us r 0 1 h25)
    (cut5_6_z_10s r 0 h10)
    (cut1_4_5_6s r h8)
    (cut1_0_5_us r 4 h22)
    (cut1_5_z_us r 5 0 h27)
    (cut1_10_5_us r 1 h19)
    (cut1_6_5_10s r h6)
    (cut10_4_z_up r 1 6)
    (cut10_0_z_up r 1 4)
    (cut10_5_z_up r 1 0)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut6_4_10_us r 6 h11)
    (cut6_0_10_us r 4 h17)
    (cut6_5_10_us r 0 h9)
    (cut6_1_10_us r 5 h16)
    (cut6_10_z_us r 10 1 h24)

theorem seed30162 (r : Model) : Yes (asgn r) (seeds 30162) :=
  moveClause r 30162 (sparseMask 0xff018f01c0040d04c504ea05c705ec061b06d007cb0807085609130957096909fd0b110c0b308b309130b730b930fd3105326332b132b532e332e5337d337f359f35a137a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7164 r) rfl
  let h9 := neg h (eq7163 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6788 r) rfl
  let h16 := neg h (eq6749 r) rfl
  let h17 := neg h (eq6574 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6536 r) rfl
  let h20 := neg h (eq6535 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := neg h (eq1029 r) rfl
  let h27 := neg h (eq999 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq201 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 0 7 3 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h19)
    (cut4_7_5_us r 0 h15)
    (cut4_3_5_7s r h8)
    (cut4_9_5_us r 3 h14)
    (cut4_5_z_9s r 5 h13)
    (cut0_4_z_5s r 4 h20)
    (cut0_7_z_us r 4 0 h27)
    (cut0_3_z_7s r 4 h22)
    (cut0_9_z_us r 4 3 h25)
    (cut0_5_z_9s r 4 h18)
    (cut7_4_z_us r 0 5 h28)
    (cut7_0_z_us r 0 4 h30)
    (cut7_3_z_us r 0 7 h29)
    (cut7_9_z_us r 0 3 h23)
    (cut7_5_z_9s r 0 h10)
    (cut3_4_7_5s r h9)
    (cut3_0_7_us r 4 h21)
    (cut3_7_z_us r 7 0 h26)
    (cut3_9_7_us r 3 h16)
    (cut3_5_7_9s r h7)
    (cut9_4_z_up r 3 5 h33)
    (cut9_0_z_up r 3 4 h31)
    (cut9_7_z_up r 3 0 h35)
    (cut9_3_z_up r 3 7 h32)
    (cut9_5_z_up r 3 9 h34)
    (cut5_4_9_us r 5 h12)
    (cut5_0_9_us r 4 h17)
    (cut5_7_9_us r 0 h11)
    (cut5_3_9_7s r h6)
    (cut5_9_z_us r 9 3 h24)

theorem seed30163 (r : Model) : Yes (asgn r) (seeds 30163) :=
  moveClause r 30163 (sparseMask 0xff016d01c0041904ea05b105ec0609069b06d00703076f079e0913093d096109fd0af90c8d30a330a930b730b930df30e7328b328d32af32b532b932bb334935b735b936b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7304 r) rfl
  let h7 := neg h (eq7303 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6770 r) rfl
  let h16 := neg h (eq6769 r) rfl
  let h17 := neg h (eq6559 r) rfl
  let h18 := neg h (eq6555 r) rfl
  let h19 := neg h (eq6536 r) rfl
  let h20 := neg h (eq6535 r) rfl
  let h21 := neg h (eq6528 r) rfl
  let h22 := neg h (eq6525 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq899 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq184 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 0 9 3 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_0_5_us r 4 h19)
    (cut4_9_5_us r 0 h13)
    (cut4_3_5_9s r h8)
    (cut4_6_5_us r 3 h14)
    (cut4_5_z_6s r 5 h12)
    (cut0_4_z_5s r 4 h20)
    (cut0_9_z_us r 4 0 h25)
    (cut0_3_z_9s r 4 h22)
    (cut0_6_z_us r 4 3 h27)
    (cut0_5_z_6s r 4 h18)
    (cut9_4_z_up r 0 5 h33)
    (cut9_0_z_up r 0 4 h31)
    (cut9_3_z_up r 0 9 h32)
    (cut9_6_z_up r 0 3 h35)
    (cut9_5_z_up r 0 6 h34)
    (cut3_4_9_5s r h9)
    (cut3_0_9_us r 4 h21)
    (cut3_9_z_us r 9 0 h24)
    (cut3_6_9_us r 3 h16)
    (cut3_5_9_6s r h7)
    (cut6_4_z_us r 3 5 h29)
    (cut6_0_z_us r 3 4 h30)
    (cut6_9_z_us r 3 0 h23)
    (cut6_3_z_9s r 3 h15)
    (cut6_5_z_us r 3 6 h28)
    (cut5_4_6_us r 5 h11)
    (cut5_0_6_us r 4 h17)
    (cut5_9_6_us r 0 h10)
    (cut5_3_6_9s r h6)
    (cut5_6_z_us r 6 3 h26)

theorem seed30164 (r : Model) : Yes (asgn r) (seeds 30164) :=
  moveClause r 30164 (sparseMask 0x6901030145018f0201028102af05c70625063d06af06ed078107b1082d083d0a4f0b250b8130bb30bd30eb30ed3119311d312931313169316d32b932bb32c932cb3351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7187 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq6562 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq322 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 1 0 5 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_6_us r 4 h17)
    (cut4_0_6_us r 1 h21)
    (cut4_5_6_us r 0 h12)
    (cut4_7_6_5s r h6)
    (cut4_6_z_7s r 6 h10)
    (cut1_4_z_6s r 4 h18)
    (cut1_0_z_us r 4 1 h35)
    (cut1_5_z_us r 4 0 h27)
    (cut1_7_z_5s r 4 h19)
    (cut1_6_z_7s r 4 h14)
    (cut0_4_z_6s r 1 h22)
    (cut0_1_z_us r 1 4 h32)
    (cut0_5_z_us r 1 0 h28)
    (cut0_7_z_5s r 1 h20)
    (cut0_6_z_7s r 1 h16)
    (cut5_4_z_6s r 0 h11)
    (cut5_1_z_us r 0 4 h31)
    (cut5_0_z_us r 0 1 h34)
    (cut5_7_z_us r 0 5 h24)
    (cut5_6_z_7s r 0 h8)
    (cut7_4_z_us r 5 6 h29)
    (cut7_1_z_us r 5 4 h30)
    (cut7_0_z_us r 5 1 h33)
    (cut7_5_z_us r 5 0 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_4_7_us r 6 h9)
    (cut6_1_7_us r 4 h13)
    (cut6_0_7_us r 1 h15)
    (cut6_5_7_us r 0 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed30165 (r : Model) : Yes (asgn r) (seeds 30165) :=
  moveClause r 30165 (sparseMask 0x690103014501ab0201028102c305db0625063d06c106f30791086508d508e30a4f0b250b8130bb30bd30f530f73119311d3133313b31a731ab32b932bb32d732d93363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7188 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6601 r) rfl
  let h16 := neg h (eq6597 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq6567 r) rfl
  let h20 := neg h (eq6566 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq970 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq751 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq322 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 1 0 5 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_6_us r 4 h17)
    (cut4_0_6_us r 1 h21)
    (cut4_5_6_us r 0 h12)
    (cut4_8_6_5s r h6)
    (cut4_6_z_8s r 6 h10)
    (cut1_4_z_6s r 4 h18)
    (cut1_0_z_us r 4 1 h35)
    (cut1_5_z_us r 4 0 h27)
    (cut1_8_z_5s r 4 h19)
    (cut1_6_z_8s r 4 h14)
    (cut0_4_z_6s r 1 h22)
    (cut0_1_z_us r 1 4 h32)
    (cut0_5_z_us r 1 0 h28)
    (cut0_8_z_5s r 1 h20)
    (cut0_6_z_8s r 1 h16)
    (cut5_4_z_6s r 0 h11)
    (cut5_1_z_us r 0 4 h31)
    (cut5_0_z_us r 0 1 h34)
    (cut5_8_z_us r 0 5 h24)
    (cut5_6_z_8s r 0 h8)
    (cut8_4_z_us r 5 6 h29)
    (cut8_1_z_us r 5 4 h30)
    (cut8_0_z_us r 5 1 h33)
    (cut8_5_z_us r 5 0 h26)
    (cut8_6_z_us r 5 8 h25)
    (cut6_4_8_us r 6 h9)
    (cut6_1_8_us r 4 h13)
    (cut6_0_8_us r 1 h15)
    (cut6_5_8_us r 0 h7)
    (cut6_8_z_us r 8 5 h23)

theorem seed30166 (r : Model) : Yes (asgn r) (seeds 30166) :=
  moveClause r 30166 (sparseMask 0x6900ff016d018f0201029902af05b105c7060f06af07030719078107b5083d0a4f0b250bc730b730b930d730db30e930f1312b312d3161316532af32c532c733413351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7187 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6564 r) rfl
  let h18 := neg h (eq6560 r) rfl
  let h19 := neg h (eq6553 r) rfl
  let h20 := neg h (eq6551 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 1 0 6 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_5_us r 4 h19)
    (cut4_0_5_us r 1 h21)
    (cut4_6_5_us r 0 h12)
    (cut4_7_5_6s r h6)
    (cut4_5_z_7s r 5 h11)
    (cut1_4_z_5s r 4 h20)
    (cut1_0_z_us r 4 1 h35)
    (cut1_6_z_us r 4 0 h25)
    (cut1_7_z_6s r 4 h15)
    (cut1_5_z_7s r 4 h14)
    (cut0_4_z_5s r 1 h22)
    (cut0_1_z_us r 1 4 h32)
    (cut0_6_z_us r 1 0 h26)
    (cut0_7_z_6s r 1 h16)
    (cut0_5_z_7s r 1 h18)
    (cut6_4_z_us r 0 5 h29)
    (cut6_1_z_us r 0 4 h31)
    (cut6_0_z_us r 0 1 h34)
    (cut6_7_z_us r 0 6 h23)
    (cut6_5_z_7s r 0 h7)
    (cut7_4_z_us r 6 5 h28)
    (cut7_1_z_us r 6 4 h30)
    (cut7_0_z_us r 6 1 h33)
    (cut7_6_z_us r 6 0 h24)
    (cut7_5_z_us r 6 7 h27)
    (cut5_4_7_us r 5 h10)
    (cut5_1_7_us r 4 h13)
    (cut5_0_7_us r 1 h17)
    (cut5_6_7_us r 0 h8)
    (cut5_7_z_6s r 7 h9)

theorem seed30167 (r : Model) : Yes (asgn r) (seeds 30167) :=
  moveClause r 30167 (sparseMask 0x690103018f01ab020102af02c305c705db06f3079107cb07df084b086d08ef0a4f0b250c0b30bb30bd3119311d3133313b3173317531a731ab32bd32d732d933df33eb33ed36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7317 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6601 r) rfl
  let h18 := neg h (eq6597 r) rfl
  let h19 := neg h (eq6586 r) rfl
  let h20 := neg h (eq6584 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 1 0 7 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_6_us r 4 h19)
    (cut4_0_6_us r 1 h21)
    (cut4_7_6_us r 0 h12)
    (cut4_8_6_7s r h6)
    (cut4_6_z_8s r 6 h11)
    (cut1_4_z_6s r 4 h20)
    (cut1_0_z_us r 4 1 h35)
    (cut1_7_z_us r 4 0 h25)
    (cut1_8_z_7s r 4 h15)
    (cut1_6_z_8s r 4 h14)
    (cut0_4_z_6s r 1 h22)
    (cut0_1_z_us r 1 4 h32)
    (cut0_7_z_us r 1 0 h26)
    (cut0_8_z_7s r 1 h16)
    (cut0_6_z_8s r 1 h18)
    (cut7_4_z_us r 0 6 h29)
    (cut7_1_z_us r 0 4 h31)
    (cut7_0_z_us r 0 1 h34)
    (cut7_8_z_us r 0 7 h23)
    (cut7_6_z_8s r 0 h7)
    (cut8_4_z_us r 7 6 h28)
    (cut8_1_z_us r 7 4 h30)
    (cut8_0_z_us r 7 1 h33)
    (cut8_7_z_us r 7 0 h24)
    (cut8_6_z_us r 7 8 h27)
    (cut6_4_8_us r 6 h10)
    (cut6_1_8_us r 4 h13)
    (cut6_0_8_us r 1 h17)
    (cut6_7_8_us r 0 h8)
    (cut6_8_z_7s r 8 h9)

theorem seed30168 (r : Model) : Yes (asgn r) (seeds 30168) :=
  moveClause r 30168 (sparseMask 0x6900ff01ab020102c305db060f06c107bb084b087d088f08ef0a4f0b250c4d30b730b930d730db30e930f1316131653171317931af31b332b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq6632 r) rfl
  let h17 := neg h (eq6628 r) rfl
  let h18 := neg h (eq6622 r) rfl
  let h19 := neg h (eq6620 r) rfl
  let h20 := neg h (eq6564 r) rfl
  let h21 := neg h (eq6560 r) rfl
  let h22 := neg h (eq6553 r) rfl
  let h23 := neg h (eq6551 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1145 r) rfl
  let h27 := neg h (eq1097 r) rfl
  let h28 := neg h (eq1088 r) rfl
  let h29 := neg h (eq1063 r) rfl
  let h30 := neg h (eq866 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq258 r) rfl
  let h34 := neg h (eq215 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 4 1 0 8 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_5_us r 4 h22)
    (cut4_0_5_us r 1 h24)
    (cut4_8_5_us r 0 h13)
    (cut4_7_5_8s r h6)
    (cut4_5_z_7s r 5 h12)
    (cut1_4_z_5s r 4 h23)
    (cut1_0_z_us r 4 1 h35)
    (cut1_8_z_us r 4 0 h27)
    (cut1_7_z_8s r 4 h15)
    (cut1_5_z_7s r 4 h19)
    (cut0_4_z_5s r 1 h25)
    (cut0_1_z_us r 1 4 h33)
    (cut0_8_z_us r 1 0 h28)
    (cut0_7_z_8s r 1 h17)
    (cut0_5_z_7s r 1 h21)
    (cut8_4_z_us r 0 5 h31)
    (cut8_1_z_us r 0 4 h32)
    (cut8_0_z_us r 0 1 h34)
    (cut8_7_z_us r 0 8 h29)
    (cut8_5_z_us r 0 7 h30)
    (cut7_4_8_us r 5 h10)
    (cut7_1_8_us r 4 h14)
    (cut7_0_8_us r 1 h16)
    (cut7_8_z_us r 8 0 h26)
    (cut7_5_8_us r 7 h7)
    (cut5_4_7_us r 5 h11)
    (cut5_1_7_us r 4 h18)
    (cut5_0_7_us r 1 h20)
    (cut5_8_7_us r 0 h9)
    (cut5_7_z_8s r 7 h8)

theorem seed30169 (r : Model) : Yes (asgn r) (seeds 30169) :=
  moveClause r 30169 (sparseMask 0x1030245028102d4043f049704ea05ec063d066d06d006f9079e08fd0957096109f90aed0b2531013119311d31df31e3323932413243328b328d32b932bb32e732e93377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6728 r) rfl
  let h18 := neg h (eq6685 r) rfl
  let h19 := neg h (eq6683 r) rfl
  let h20 := neg h (eq6586 r) rfl
  let h21 := neg h (eq6584 r) rfl
  let h22 := neg h (eq6572 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq800 r) rfl
  let h27 := neg h (eq589 r) rfl
  let h28 := neg h (eq545 r) rfl
  let h29 := neg h (eq322 r) rfl
  let h30 := neg h (eq292 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 1 3 5 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_6_us r 4 h20)
    (cut4_3_6_us r 1 h15)
    (cut4_5_6_us r 3 h12)
    (cut4_9_6_5s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut1_4_z_6s r 4 h21)
    (cut1_3_z_us r 4 1 h28)
    (cut1_5_z_us r 4 3 h26)
    (cut1_9_z_5s r 4 h22)
    (cut1_6_z_9s r 4 h19)
    (cut3_4_z_6s r 1 h16)
    (cut3_1_z_us r 1 4 h30)
    (cut3_5_z_us r 1 3 h25)
    (cut3_9_z_5s r 1 h17)
    (cut3_6_z_9s r 1 h14)
    (cut5_4_z_6s r 3 h11)
    (cut5_1_z_us r 3 4 h29)
    (cut5_3_z_us r 3 1 h27)
    (cut5_9_z_us r 3 5 h24)
    (cut5_6_z_9s r 3 h8)
    (cut9_4_z_up r 5 6 h33)
    (cut9_1_z_up r 5 4 h31)
    (cut9_3_z_up r 5 1 h32)
    (cut9_5_z_up r 5 3 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut6_4_9_us r 6 h9)
    (cut6_1_9_us r 4 h18)
    (cut6_3_9_us r 1 h13)
    (cut6_5_9_us r 3 h7)
    (cut6_9_z_us r 9 5 h23)

theorem seed30170 (r : Model) : Yes (asgn r) (seeds 30170) :=
  moveClause r 30170 (sparseMask 0xff0245029902d4043f04af04ea05b105ec061b06d007190745079e0901096109f90af90b2530d730db314131d731db322f3231324d3287328932af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6681 r) rfl
  let h19 := neg h (eq6679 r) rfl
  let h20 := neg h (eq6604 r) rfl
  let h21 := neg h (eq6553 r) rfl
  let h22 := neg h (eq6551 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq545 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq292 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 1 3 6 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_5_us r 4 h21)
    (cut4_3_5_us r 1 h16)
    (cut4_6_5_us r 3 h12)
    (cut4_9_5_6s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut1_4_z_5s r 4 h22)
    (cut1_3_z_us r 4 1 h28)
    (cut1_6_z_us r 4 3 h25)
    (cut1_9_z_6s r 4 h20)
    (cut1_5_z_9s r 4 h19)
    (cut3_4_z_5s r 1 h17)
    (cut3_1_z_us r 1 4 h30)
    (cut3_6_z_us r 1 3 h24)
    (cut3_9_z_6s r 1 h15)
    (cut3_5_z_9s r 1 h14)
    (cut6_4_z_us r 3 5 h26)
    (cut6_1_z_us r 3 4 h29)
    (cut6_3_z_us r 3 1 h27)
    (cut6_9_z_us r 3 6 h23)
    (cut6_5_z_9s r 3 h7)
    (cut9_4_z_up r 6 5 h33)
    (cut9_1_z_up r 6 4 h31)
    (cut9_3_z_up r 6 1 h32)
    (cut9_6_z_up r 6 3 h35)
    (cut9_5_z_up r 6 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_1_9_us r 4 h18)
    (cut5_3_9_us r 1 h13)
    (cut5_6_9_us r 3 h8)
    (cut5_9_z_6s r 9 h9)

theorem seed30171 (r : Model) : Yes (asgn r) (seeds 30171) :=
  moveClause r 30171 (sparseMask 0x1030245043f06f9090f099109a909f90b150b253119311d31df31e3322732413243328b328d32ad32c332e732e93403341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7334 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6719 r) rfl
  let h18 := neg h (eq6685 r) rfl
  let h19 := neg h (eq6683 r) rfl
  let h20 := neg h (eq6586 r) rfl
  let h21 := neg h (eq6584 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  sixTest r.q 4 1 3 10 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_6_us r 4 h20)
    (cut4_3_6_us r 1 h15)
    (cut4_10_6_us r 3 h11)
    (cut4_9_6_10s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut1_4_z_6s r 4 h21)
    (cut1_3_z_us r 4 1 h24)
    (cut1_10_z_us r 4 3 h23)
    (cut1_9_z_10s r 4 h17)
    (cut1_6_z_9s r 4 h19)
    (cut3_4_z_6s r 1 h16)
    (cut3_1_z_us r 1 4 h25)
    (cut3_10_z_us r 1 3 h22)
    (cut3_9_z_10s r 1 h12)
    (cut3_6_z_9s r 1 h14)
    (cut10_4_z_up r 3 6)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut9_4_10_up r 6)
    (cut9_1_10_up r 4)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut6_4_9_us r 6 h9)
    (cut6_1_9_us r 4 h18)
    (cut6_3_9_us r 1 h13)
    (cut6_10_9_us r 3 h8)
    (cut6_9_z_10s r 9 h7)

theorem seed30172 (r : Model) : Yes (asgn r) (seeds 30172) :=
  moveClause r 30172 (sparseMask 0xff029902af02f903a703bd05b105c7060f06af0719072f078107df082d083d0a2b0aa10b2530d730db312f31613165323d323f32af32b132c532c7335133533547354936573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq7120 r) rfl
  let h9 := neg h (eq7119 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6787 r) rfl
  let h16 := neg h (eq6731 r) rfl
  let h17 := neg h (eq6730 r) rfl
  let h18 := neg h (eq6622 r) rfl
  let h19 := neg h (eq6620 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6553 r) rfl
  let h22 := neg h (eq6551 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq921 r) rfl
  let h28 := neg h (eq910 r) rfl
  let h29 := neg h (eq857 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq730 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq469 r) rfl
  let h34 := neg h (eq345 r) rfl
  let h35 := neg h (eq334 r) rfl
  sixTest r.q 4 1 6 2 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_5_us r 4 h21)
    (cut4_6_5_us r 1 h15)
    (cut4_2_5_6s r h8)
    (cut4_7_5_us r 2 h14)
    (cut4_5_z_7s r 5 h13)
    (cut1_4_z_5s r 4 h22)
    (cut1_6_z_us r 4 1 h28)
    (cut1_2_z_6s r 4 h17)
    (cut1_7_z_us r 4 2 h25)
    (cut1_5_z_7s r 4 h19)
    (cut6_4_z_us r 1 5 h31)
    (cut6_1_z_us r 1 4 h35)
    (cut6_2_z_us r 1 6 h33)
    (cut6_7_z_us r 1 2 h23)
    (cut6_5_z_7s r 1 h10)
    (cut2_4_6_5s r h9)
    (cut2_1_6_us r 4 h16)
    (cut2_6_z_us r 6 1 h27)
    (cut2_7_6_us r 2 h20)
    (cut2_5_6_7s r h7)
    (cut7_4_z_us r 2 5 h30)
    (cut7_1_z_us r 2 4 h34)
    (cut7_6_z_us r 2 1 h26)
    (cut7_2_z_us r 2 6 h32)
    (cut7_5_z_us r 2 7 h29)
    (cut5_4_7_us r 5 h12)
    (cut5_1_7_us r 4 h18)
    (cut5_6_7_us r 1 h11)
    (cut5_2_7_6s r h6)
    (cut5_7_z_us r 7 2 h24)

theorem seed30173 (r : Model) : Yes (asgn r) (seeds 30173) :=
  moveClause r 30173 (sparseMask 0xff0299031105b10609069b0719076f0991099d09c70a4d0a970b2530d730db31213125321532193297329932af32b732b932bb334d35873589368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7283 r) rfl
  let h7 := neg h (eq7282 r) rfl
  let h8 := neg h (eq7152 r) rfl
  let h9 := neg h (eq7151 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6776 r) rfl
  let h16 := neg h (eq6775 r) rfl
  let h17 := neg h (eq6712 r) rfl
  let h18 := neg h (eq6710 r) rfl
  let h19 := neg h (eq6590 r) rfl
  let h20 := neg h (eq6588 r) rfl
  let h21 := neg h (eq6553 r) rfl
  let h22 := neg h (eq6551 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1232 r) rfl
  let h25 := neg h (eq1226 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq910 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq334 r) rfl
  sixTest r.q 4 1 10 2 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_1_5_us r 4 h21)
    (cut4_10_5_us r 1 h13)
    (cut4_2_5_10s r h8)
    (cut4_6_5_us r 2 h14)
    (cut4_5_z_6s r 5 h12)
    (cut1_4_z_5s r 4 h22)
    (cut1_10_z_us r 4 1 h25)
    (cut1_2_z_10s r 4 h16)
    (cut1_6_z_us r 4 2 h27)
    (cut1_5_z_6s r 4 h20)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_5_z_up r 1 6)
    (cut2_4_10_5s r h9)
    (cut2_1_10_us r 4 h15)
    (cut2_10_z_us r 10 1 h24)
    (cut2_6_10_us r 2 h18)
    (cut2_5_10_6s r h7)
    (cut6_4_z_us r 2 5 h29)
    (cut6_1_z_us r 2 4 h30)
    (cut6_10_z_us r 2 1 h23)
    (cut6_2_z_10s r 2 h17)
    (cut6_5_z_us r 2 6 h28)
    (cut5_4_6_us r 5 h11)
    (cut5_1_6_us r 4 h19)
    (cut5_10_6_us r 1 h10)
    (cut5_2_6_10s r h6)
    (cut5_6_z_us r 6 2 h26)

theorem seed30174 (r : Model) : Yes (asgn r) (seeds 30174) :=
  moveClause r 30174 (sparseMask 0xa30103014501c00315038f03e205ec0625065506d006f9079e08fd0957096109d10b330b8130bb30bd30ff3103311b311f313d314531e131e532b932bb32e732e93377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6602 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6571 r) rfl
  let h21 := neg h (eq6538 r) rfl
  let h22 := neg h (eq6537 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq812 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 2 0 5 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_6_us r 4 h17)
    (cut4_0_6_us r 2 h21)
    (cut4_5_6_us r 0 h12)
    (cut4_9_6_5s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut2_4_z_6s r 4 h18)
    (cut2_0_z_us r 4 2 h30)
    (cut2_5_z_us r 4 0 h25)
    (cut2_9_z_5s r 4 h19)
    (cut2_6_z_9s r 4 h14)
    (cut0_4_z_6s r 2 h22)
    (cut0_2_z_us r 2 4 h28)
    (cut0_5_z_us r 2 0 h26)
    (cut0_9_z_5s r 2 h20)
    (cut0_6_z_9s r 2 h16)
    (cut5_4_z_6s r 0 h11)
    (cut5_2_z_us r 0 4 h27)
    (cut5_0_z_us r 0 2 h29)
    (cut5_9_z_us r 0 5 h24)
    (cut5_6_z_9s r 0 h8)
    (cut9_4_z_up r 5 6 h33)
    (cut9_2_z_up r 5 4 h32)
    (cut9_0_z_up r 5 2 h31)
    (cut9_5_z_up r 5 0 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut6_4_9_us r 6 h9)
    (cut6_2_9_us r 4 h13)
    (cut6_0_9_us r 2 h15)
    (cut6_5_9_us r 0 h7)
    (cut6_9_z_us r 9 5 h23)

theorem seed30175 (r : Model) : Yes (asgn r) (seeds 30175) :=
  moveClause r 30175 (sparseMask 0xa300ff016d018f031503a703bd05b105c7060f06af0703072f078107b5083d09d10b330bc730b730b930d930dd30e930f1312b312f3163316732af32c532c733413351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7187 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6564 r) rfl
  let h18 := neg h (eq6560 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 4 2 0 6 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h19)
    (cut4_0_5_us r 2 h21)
    (cut4_6_5_us r 0 h12)
    (cut4_7_5_6s r h6)
    (cut4_5_z_7s r 5 h11)
    (cut2_4_z_5s r 4 h20)
    (cut2_0_z_us r 4 2 h35)
    (cut2_6_z_us r 4 0 h25)
    (cut2_7_z_6s r 4 h15)
    (cut2_5_z_7s r 4 h14)
    (cut0_4_z_5s r 2 h22)
    (cut0_2_z_us r 2 4 h32)
    (cut0_6_z_us r 2 0 h26)
    (cut0_7_z_6s r 2 h16)
    (cut0_5_z_7s r 2 h18)
    (cut6_4_z_us r 0 5 h29)
    (cut6_2_z_us r 0 4 h31)
    (cut6_0_z_us r 0 2 h34)
    (cut6_7_z_us r 0 6 h23)
    (cut6_5_z_7s r 0 h7)
    (cut7_4_z_us r 6 5 h28)
    (cut7_2_z_us r 6 4 h30)
    (cut7_0_z_us r 6 2 h33)
    (cut7_6_z_us r 6 0 h24)
    (cut7_5_z_us r 6 7 h27)
    (cut5_4_7_us r 5 h10)
    (cut5_2_7_us r 4 h13)
    (cut5_0_7_us r 2 h17)
    (cut5_6_7_us r 0 h8)
    (cut5_7_z_6s r 7 h9)

theorem seed30176 (r : Model) : Yes (asgn r) (seeds 30176) :=
  moveClause r 30176 (sparseMask 0xa300ff016d01c0031503a703e205b105ec061b06d00703072f079e0901096109d10b330bc730b730b930d930dd30fd3105313f314331d931dd32af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6574 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq921 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 2 0 6 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h19)
    (cut4_0_5_us r 2 h21)
    (cut4_6_5_us r 0 h12)
    (cut4_9_5_6s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut2_4_z_5s r 4 h20)
    (cut2_0_z_us r 4 2 h30)
    (cut2_6_z_us r 4 0 h24)
    (cut2_9_z_6s r 4 h15)
    (cut2_5_z_9s r 4 h14)
    (cut0_4_z_5s r 2 h22)
    (cut0_2_z_us r 2 4 h28)
    (cut0_6_z_us r 2 0 h25)
    (cut0_9_z_6s r 2 h16)
    (cut0_5_z_9s r 2 h18)
    (cut6_4_z_us r 0 5 h26)
    (cut6_2_z_us r 0 4 h27)
    (cut6_0_z_us r 0 2 h29)
    (cut6_9_z_us r 0 6 h23)
    (cut6_5_z_9s r 0 h7)
    (cut9_4_z_up r 6 5 h33)
    (cut9_2_z_up r 6 4 h32)
    (cut9_0_z_up r 6 2 h31)
    (cut9_6_z_up r 6 0 h35)
    (cut9_5_z_up r 6 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_2_9_us r 4 h13)
    (cut5_0_9_us r 2 h17)
    (cut5_6_9_us r 0 h8)
    (cut5_9_z_6s r 9 h9)

theorem seed30177 (r : Model) : Yes (asgn r) (seeds 30177) :=
  moveClause r 30177 (sparseMask 0xa300ff016d031503a705b106210703072f097509c709d10b330bc730b730b930d930dd3107310f3149314d320d321132af32f332f5334d338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6708 r) rfl
  let h14 := neg h (eq6706 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6579 r) rfl
  let h18 := neg h (eq6575 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq921 r) rfl
  let h25 := neg h (eq899 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 4 2 0 6 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h19)
    (cut4_0_5_us r 2 h21)
    (cut4_6_5_us r 0 h12)
    (cut4_10_5_6s r h6)
    (cut4_5_z_10s r 5 h11)
    (cut2_4_z_5s r 4 h20)
    (cut2_0_z_us r 4 2 h30)
    (cut2_6_z_us r 4 0 h24)
    (cut2_10_z_6s r 4 h15)
    (cut2_5_z_10s r 4 h14)
    (cut0_4_z_5s r 2 h22)
    (cut0_2_z_us r 2 4 h28)
    (cut0_6_z_us r 2 0 h25)
    (cut0_10_z_6s r 2 h16)
    (cut0_5_z_10s r 2 h18)
    (cut6_4_z_us r 0 5 h26)
    (cut6_2_z_us r 0 4 h27)
    (cut6_0_z_us r 0 2 h29)
    (cut6_10_z_us r 0 6 h23)
    (cut6_5_z_10s r 0 h7)
    (cut10_4_z_up r 6 5)
    (cut10_2_z_up r 6 4)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h10)
    (cut5_2_10_us r 4 h13)
    (cut5_0_10_us r 2 h17)
    (cut5_6_10_us r 0 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed30178 (r : Model) : Yes (asgn r) (seeds 30178) :=
  moveClause r 30178 (sparseMask 0xa300ff01ab031503d105db060906c106f30791087d08a108e309d10b330c4d30b730b930d930dd30df30e7312331273133313b31a931ad32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7195 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6658 r) rfl
  let h15 := neg h (eq6656 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6591 r) rfl
  let h19 := neg h (eq6589 r) rfl
  let h20 := neg h (eq6559 r) rfl
  let h21 := neg h (eq6555 r) rfl
  let h22 := neg h (eq6554 r) rfl
  let h23 := neg h (eq6552 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1139 r) rfl
  let h27 := neg h (eq1106 r) rfl
  let h28 := neg h (eq1088 r) rfl
  let h29 := neg h (eq970 r) rfl
  let h30 := neg h (eq866 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq490 r) rfl
  let h33 := neg h (eq396 r) rfl
  let h34 := neg h (eq215 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 4 2 0 8 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h22)
    (cut4_0_5_us r 2 h24)
    (cut4_8_5_us r 0 h13)
    (cut4_6_5_8s r h6)
    (cut4_5_z_6s r 5 h12)
    (cut2_4_z_5s r 4 h23)
    (cut2_0_z_us r 4 2 h35)
    (cut2_8_z_us r 4 0 h27)
    (cut2_6_z_8s r 4 h15)
    (cut2_5_z_6s r 4 h19)
    (cut0_4_z_5s r 2 h25)
    (cut0_2_z_us r 2 4 h33)
    (cut0_8_z_us r 2 0 h28)
    (cut0_6_z_8s r 2 h17)
    (cut0_5_z_6s r 2 h21)
    (cut8_4_z_us r 0 5 h31)
    (cut8_2_z_us r 0 4 h32)
    (cut8_0_z_us r 0 2 h34)
    (cut8_6_z_us r 0 8 h29)
    (cut8_5_z_us r 0 6 h30)
    (cut6_4_8_us r 5 h10)
    (cut6_2_8_us r 4 h14)
    (cut6_0_8_us r 2 h16)
    (cut6_8_z_us r 8 0 h26)
    (cut6_5_8_us r 6 h7)
    (cut5_4_6_us r 5 h11)
    (cut5_2_6_us r 4 h18)
    (cut5_0_6_us r 2 h20)
    (cut5_8_6_us r 0 h9)
    (cut5_6_z_8s r 6 h8)

theorem seed30179 (r : Model) : Yes (asgn r) (seeds 30179) :=
  moveClause r 30179 (sparseMask 0xff035303a7045b04af05b10621072f0745097509c70a6d0af90b3330d930dd314d320d3211322f3231324f329f32a132af32f332f5334d338b338d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6739 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6708 r) rfl
  let h19 := neg h (eq6706 r) rfl
  let h20 := neg h (eq6610 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq559 r) rfl
  let h29 := neg h (eq469 r) rfl
  let h30 := neg h (eq427 r) rfl
  sixTest r.q 4 2 3 6 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h21)
    (cut4_3_5_us r 2 h16)
    (cut4_6_5_us r 3 h12)
    (cut4_10_5_6s r h6)
    (cut4_5_z_10s r 5 h11)
    (cut2_4_z_5s r 4 h22)
    (cut2_3_z_us r 4 2 h28)
    (cut2_6_z_us r 4 3 h25)
    (cut2_10_z_6s r 4 h20)
    (cut2_5_z_10s r 4 h19)
    (cut3_4_z_5s r 2 h17)
    (cut3_2_z_us r 2 4 h30)
    (cut3_6_z_us r 2 3 h24)
    (cut3_10_z_6s r 2 h15)
    (cut3_5_z_10s r 2 h14)
    (cut6_4_z_us r 3 5 h26)
    (cut6_2_z_us r 3 4 h29)
    (cut6_3_z_us r 3 2 h27)
    (cut6_10_z_us r 3 6 h23)
    (cut6_5_z_10s r 3 h7)
    (cut10_4_z_up r 6 5)
    (cut10_2_z_up r 6 4)
    (cut10_3_z_up r 6 2)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h10)
    (cut5_2_10_us r 4 h18)
    (cut5_3_10_us r 2 h13)
    (cut5_6_10_us r 3 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed30180 (r : Model) : Yes (asgn r) (seeds 30180) :=
  moveClause r 30180 (sparseMask 0xff035303bd03e2045b04c504ea05c705ec061b06d007f308070856090509690a6d0b030b3330d930dd318131d931dd322f323132633287328932b132e332e5335b337d337f35db) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7193 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6682 r) rfl
  let h19 := neg h (eq6680 r) rfl
  let h20 := neg h (eq6636 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1019 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq559 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq427 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 2 3 7 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h21)
    (cut4_3_5_us r 2 h16)
    (cut4_7_5_us r 3 h12)
    (cut4_9_5_7s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut2_4_z_5s r 4 h22)
    (cut2_3_z_us r 4 2 h28)
    (cut2_7_z_us r 4 3 h25)
    (cut2_9_z_7s r 4 h20)
    (cut2_5_z_9s r 4 h19)
    (cut3_4_z_5s r 2 h17)
    (cut3_2_z_us r 2 4 h30)
    (cut3_7_z_us r 2 3 h24)
    (cut3_9_z_7s r 2 h15)
    (cut3_5_z_9s r 2 h14)
    (cut7_4_z_us r 3 5 h26)
    (cut7_2_z_us r 3 4 h29)
    (cut7_3_z_us r 3 2 h27)
    (cut7_9_z_us r 3 7 h23)
    (cut7_5_z_9s r 3 h7)
    (cut9_4_z_up r 7 5 h33)
    (cut9_2_z_up r 7 4 h31)
    (cut9_3_z_up r 7 2 h32)
    (cut9_7_z_up r 7 3 h35)
    (cut9_5_z_up r 7 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_2_9_us r 4 h18)
    (cut5_3_9_us r 2 h13)
    (cut5_7_9_us r 3 h8)
    (cut5_9_z_7s r 9 h9)

theorem seed30181 (r : Model) : Yes (asgn r) (seeds 30181) :=
  moveClause r 30181 (sparseMask 0x103035303bd03e2045b04c504ea05c705ec06f9079e07f308070856090509690a6d0b030b33311b311f318131e131e5324132433263328b328d32bd32e732e933e333f933fb36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6686 r) rfl
  let h19 := neg h (eq6684 r) rfl
  let h20 := neg h (eq6636 r) rfl
  let h21 := neg h (eq6587 r) rfl
  let h22 := neg h (eq6585 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1019 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq559 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq427 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 2 3 7 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_6_us r 4 h21)
    (cut4_3_6_us r 2 h16)
    (cut4_7_6_us r 3 h12)
    (cut4_9_6_7s r h6)
    (cut4_6_z_9s r 6 h11)
    (cut2_4_z_6s r 4 h22)
    (cut2_3_z_us r 4 2 h28)
    (cut2_7_z_us r 4 3 h25)
    (cut2_9_z_7s r 4 h20)
    (cut2_6_z_9s r 4 h19)
    (cut3_4_z_6s r 2 h17)
    (cut3_2_z_us r 2 4 h30)
    (cut3_7_z_us r 2 3 h24)
    (cut3_9_z_7s r 2 h15)
    (cut3_6_z_9s r 2 h14)
    (cut7_4_z_us r 3 6 h26)
    (cut7_2_z_us r 3 4 h29)
    (cut7_3_z_us r 3 2 h27)
    (cut7_9_z_us r 3 7 h23)
    (cut7_6_z_9s r 3 h7)
    (cut9_4_z_up r 7 6 h33)
    (cut9_2_z_up r 7 4 h31)
    (cut9_3_z_up r 7 2 h32)
    (cut9_7_z_up r 7 3 h35)
    (cut9_6_z_up r 7 9 h34)
    (cut6_4_9_us r 6 h10)
    (cut6_2_9_us r 4 h18)
    (cut6_3_9_us r 2 h13)
    (cut6_7_9_us r 3 h8)
    (cut6_9_z_7s r 9 h9)

theorem seed30182 (r : Model) : Yes (asgn r) (seeds 30182) :=
  moveClause r 30182 (sparseMask 0x103035303d103e2045b04d904ea05db05ec06f90790079e08a108b308f60909096e0a6d0b0b0b33311b311f31bd31e131e532413243327b328b328d32bf32e732e933f133ff36df) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7323 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6761 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6686 r) rfl
  let h18 := neg h (eq6684 r) rfl
  let h19 := neg h (eq6666 r) rfl
  let h20 := neg h (eq6587 r) rfl
  let h21 := neg h (eq6585 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq559 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq427 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 4 2 3 8 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_6_us r 4 h20)
    (cut4_3_6_us r 2 h15)
    (cut4_8_6_us r 3 h11)
    (cut4_9_6_8s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut2_4_z_6s r 4 h21)
    (cut2_3_z_us r 4 2 h26)
    (cut2_8_z_us r 4 3 h23)
    (cut2_9_z_8s r 4 h19)
    (cut2_6_z_9s r 4 h18)
    (cut3_4_z_6s r 2 h16)
    (cut3_2_z_us r 2 4 h28)
    (cut3_8_z_us r 2 3 h22)
    (cut3_9_z_8s r 2 h14)
    (cut3_6_z_9s r 2 h13)
    (cut8_4_z_us r 3 6 h24)
    (cut8_2_z_us r 3 4 h27)
    (cut8_3_z_us r 3 2 h25)
    (cut8_9_z_up r 3 8 h35)
    (cut8_6_z_9p r 3 h32)
    (cut9_4_z_up r 8 6 h31)
    (cut9_2_z_up r 8 4 h29)
    (cut9_3_z_up r 8 2 h30)
    (cut9_8_z_up r 8 3 h34)
    (cut9_6_z_up r 8 9 h33)
    (cut6_4_9_us r 6 h9)
    (cut6_2_9_us r 4 h17)
    (cut6_3_9_us r 2 h12)
    (cut6_8_9_us r 3 h7)
    (cut6_9_z_8s r 9 h8)

theorem seed30183 (r : Model) : Yes (asgn r) (seeds 30183) :=
  moveClause r 30183 (sparseMask 0x4700ff018f01c003bd03e205c705ec061b06d007cb07f30856092f095709690aa10b330c8d3089308f30d930dd317d31d931dd32b132b532e332e5332f3331337d337f343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6852 r) rfl
  let h11 := neg h (eq6851 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6788 r) rfl
  let h16 := neg h (eq6682 r) rfl
  let h17 := neg h (eq6680 r) rfl
  let h18 := neg h (eq6634 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6515 r) rfl
  let h22 := neg h (eq6512 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := neg h (eq1019 r) rfl
  let h27 := neg h (eq999 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq201 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 2 7 0 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h19)
    (cut4_7_5_us r 2 h15)
    (cut4_0_5_7s r h10)
    (cut4_9_5_us r 0 h14)
    (cut4_5_z_9s r 5 h13)
    (cut2_4_z_5s r 4 h20)
    (cut2_7_z_us r 4 2 h26)
    (cut2_0_z_7s r 4 h21)
    (cut2_9_z_us r 4 0 h25)
    (cut2_5_z_9s r 4 h17)
    (cut7_4_z_us r 2 5 h28)
    (cut7_2_z_us r 2 4 h29)
    (cut7_0_z_us r 2 7 h30)
    (cut7_9_z_us r 2 0 h23)
    (cut7_5_z_9s r 2 h8)
    (cut0_4_7_5s r h11)
    (cut0_2_7_us r 4 h22)
    (cut0_7_z_us r 7 2 h27)
    (cut0_9_7_us r 0 h18)
    (cut0_5_7_9s r h7)
    (cut9_4_z_up r 0 5 h33)
    (cut9_2_z_up r 0 4 h32)
    (cut9_7_z_up r 0 2 h35)
    (cut9_0_z_up r 0 7 h31)
    (cut9_5_z_up r 0 9 h34)
    (cut5_4_9_us r 5 h12)
    (cut5_2_9_us r 4 h16)
    (cut5_7_9_us r 2 h9)
    (cut5_0_9_7s r h6)
    (cut5_9_z_us r 9 0 h24)

theorem seed30184 (r : Model) : Yes (asgn r) (seeds 30184) :=
  moveClause r 30184 (sparseMask 0xff03e2041904ea05ec0621092f093d099d09bf0aaf0b150b3330d930dd31c931cd320d3211329532b532b732f332f5339b35b735b938cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7572 r) rfl
  let h7 := neg h (eq7571 r) rfl
  let h8 := neg h (eq7176 r) rfl
  let h9 := neg h (eq7175 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6774 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6674 r) rfl
  let h19 := neg h (eq6672 r) rfl
  let h20 := neg h (eq6554 r) rfl
  let h21 := neg h (eq6552 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 4 2 9 3 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h20)
    (cut4_9_5_us r 2 h14)
    (cut4_3_5_9s r h8)
    (cut4_10_5_us r 3 h13)
    (cut4_5_z_10s r 5 h12)
    (cut2_4_z_5s r 4 h21)
    (cut2_9_z_us r 4 2 h25)
    (cut2_3_z_9s r 4 h19)
    (cut2_10_z_us r 4 3 h23)
    (cut2_5_z_10s r 4 h17)
    (cut9_4_z_up r 2 5 h28)
    (cut9_2_z_up r 2 4 h26)
    (cut9_3_z_up r 2 9 h27)
    (cut9_10_z_up r 2 3)
    (cut9_5_z_10p r 2)
    (cut3_4_9_5s r h9)
    (cut3_2_9_us r 4 h18)
    (cut3_9_z_us r 9 2 h24)
    (cut3_10_9_us r 3 h15)
    (cut3_5_9_10s r h7)
    (cut10_4_z_up r 3 5)
    (cut10_2_z_up r 3 4)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_us r 5 h11)
    (cut5_2_10_us r 4 h16)
    (cut5_9_10_us r 2 h10)
    (cut5_3_10_9s r h6)
    (cut5_10_z_us r 10 3 h22)

theorem seed30185 (r : Model) : Yes (asgn r) (seeds 30185) :=
  moveClause r 30185 (sparseMask 0xff01fd03bd05c7060f06af07f3082d0991099d09cd0a370ab30b3330d930dd31633167321b321f3297329932b132b732c532c7335f35373539374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq7112 r) rfl
  let h9 := neg h (eq7111 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6776 r) rfl
  let h16 := neg h (eq6775 r) rfl
  let h17 := neg h (eq6715 r) rfl
  let h18 := neg h (eq6713 r) rfl
  let h19 := neg h (eq6623 r) rfl
  let h20 := neg h (eq6621 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1232 r) rfl
  let h25 := neg h (eq1226 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq1019 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 4 2 10 1 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_5_us r 4 h21)
    (cut4_10_5_us r 2 h13)
    (cut4_1_5_10s r h8)
    (cut4_7_5_us r 1 h14)
    (cut4_5_z_7s r 5 h12)
    (cut2_4_z_5s r 4 h22)
    (cut2_10_z_us r 4 2 h24)
    (cut2_1_z_10s r 4 h15)
    (cut2_7_z_us r 4 1 h27)
    (cut2_5_z_7s r 4 h20)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_5_z_up r 2 7)
    (cut1_4_10_5s r h9)
    (cut1_2_10_us r 4 h16)
    (cut1_10_z_us r 10 2 h25)
    (cut1_7_10_us r 1 h18)
    (cut1_5_10_7s r h7)
    (cut7_4_z_us r 1 5 h29)
    (cut7_2_z_us r 1 4 h30)
    (cut7_10_z_us r 1 2 h23)
    (cut7_1_z_10s r 1 h17)
    (cut7_5_z_us r 1 7 h28)
    (cut5_4_7_us r 5 h11)
    (cut5_2_7_us r 4 h19)
    (cut5_10_7_us r 2 h10)
    (cut5_1_7_10s r h6)
    (cut5_7_z_us r 7 1 h26)

theorem seed30186 (r : Model) : Yes (asgn r) (seeds 30186) :=
  moveClause r 30186 (sparseMask 0x10701fd02ac02c003d105db07bb084b08a108ef0991099d09cc09d00a410ab30b33315b315f31b131b532233297329932cd32d132db32dd37473749382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7489 r) rfl
  let h7 := neg h (eq7376 r) rfl
  let h8 := neg h (eq7375 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6776 r) rfl
  let h14 := neg h (eq6775 r) rfl
  let h15 := neg h (eq6717 r) rfl
  let h16 := neg h (eq6662 r) rfl
  let h17 := neg h (eq6660 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1232 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq343 r) rfl
  let h28 := pos h (eq353 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 4 2 10 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_2_7_us r 4 h18)
    (cut4_10_7_us r 2 h11)
    (cut4_1_7_10s r h7)
    (cut4_8_7_us r 1 h12)
    (cut4_7_z_8s r 7 h10)
    (cut2_4_z_7s r 4 h19)
    (cut2_10_z_us r 4 2 h20)
    (cut2_1_z_10s r 4 h13)
    (cut2_8_z_us r 4 1 h23)
    (cut2_7_z_8s r 4 h17)
    (cut10_4_z_up r 2 7)
    (cut10_2_z_up r 2 4)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut10_7_z_up r 2 8)
    (cut1_4_10_7s r h8)
    (cut1_2_10_us r 4 h14)
    (cut1_10_z_us r 10 2 h21)
    (cut1_8_10_us r 1 h15)
    (cut1_7_10_8s r h6)
    (cut8_4_z_us r 1 7 h25)
    (cut8_2_z_us r 1 4 h26)
    (cut8_10_z_up r 1 2 h30)
    (cut8_1_z_10p r 1 h28)
    (cut8_7_z_us r 1 8 h24)
    (cut7_4_8_us r 7 h9)
    (cut7_2_8_us r 4 h16)
    (cut7_10_8_up r 2 h29)
    (cut7_1_8_10p r h27)
    (cut7_8_z_us r 8 1 h22)

theorem seed30187 (r : Model) : Yes (asgn r) (seeds 30187) :=
  moveClause r 30187 (sparseMask 0xdd00ff018f01c0042304c504ea05c705ec061b06d007cb080708560905096909e90b410c0b30b730b930fd3105317d322f323132633287328932b132e332e5335b337d337f35db) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7193 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6768 r) rfl
  let h14 := neg h (eq6767 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6634 r) rfl
  let h19 := neg h (eq6574 r) rfl
  let h20 := neg h (eq6570 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 3 0 7 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h16)
    (cut4_0_5_us r 3 h21)
    (cut4_7_5_us r 0 h12)
    (cut4_9_5_7s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut3_4_z_5s r 4 h17)
    (cut3_0_z_us r 4 3 h30)
    (cut3_7_z_us r 4 0 h24)
    (cut3_9_z_7s r 4 h15)
    (cut3_5_z_9s r 4 h14)
    (cut0_4_z_5s r 3 h22)
    (cut0_3_z_us r 3 4 h28)
    (cut0_7_z_us r 3 0 h25)
    (cut0_9_z_7s r 3 h18)
    (cut0_5_z_9s r 3 h20)
    (cut7_4_z_us r 0 5 h26)
    (cut7_3_z_us r 0 4 h27)
    (cut7_0_z_us r 0 3 h29)
    (cut7_9_z_us r 0 7 h23)
    (cut7_5_z_9s r 0 h7)
    (cut9_4_z_up r 7 5 h33)
    (cut9_3_z_up r 7 4 h32)
    (cut9_0_z_up r 7 3 h31)
    (cut9_7_z_up r 7 0 h35)
    (cut9_5_z_up r 7 9 h34)
    (cut5_4_9_us r 5 h10)
    (cut5_3_9_us r 4 h13)
    (cut5_0_9_us r 3 h19)
    (cut5_7_9_us r 0 h8)
    (cut5_9_z_7s r 9 h9)

theorem seed30188 (r : Model) : Yes (asgn r) (seeds 30188) :=
  moveClause r 30188 (sparseMask 0xdd00ff018f042304c505c7062107cb0807097909cd09e90b410c0b30b730b93107310f3187322f32313265329f32a132b132f332f5335f3391339335dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7194 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6750 r) rfl
  let h16 := neg h (eq6724 r) rfl
  let h17 := neg h (eq6723 r) rfl
  let h18 := neg h (eq6639 r) rfl
  let h19 := neg h (eq6579 r) rfl
  let h20 := neg h (eq6575 r) rfl
  let h21 := neg h (eq6536 r) rfl
  let h22 := neg h (eq6535 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq531 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 4 3 0 7 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h16)
    (cut4_0_5_us r 3 h21)
    (cut4_7_5_us r 0 h12)
    (cut4_10_5_7s r h6)
    (cut4_5_z_10s r 5 h11)
    (cut3_4_z_5s r 4 h17)
    (cut3_0_z_us r 4 3 h30)
    (cut3_7_z_us r 4 0 h24)
    (cut3_10_z_7s r 4 h15)
    (cut3_5_z_10s r 4 h14)
    (cut0_4_z_5s r 3 h22)
    (cut0_3_z_us r 3 4 h28)
    (cut0_7_z_us r 3 0 h25)
    (cut0_10_z_7s r 3 h18)
    (cut0_5_z_10s r 3 h20)
    (cut7_4_z_us r 0 5 h26)
    (cut7_3_z_us r 0 4 h27)
    (cut7_0_z_us r 0 3 h29)
    (cut7_10_z_us r 0 7 h23)
    (cut7_5_z_10s r 0 h7)
    (cut10_4_z_up r 7 5)
    (cut10_3_z_up r 7 4)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_5_z_up r 7 10)
    (cut5_4_10_us r 5 h10)
    (cut5_3_10_us r 4 h13)
    (cut5_0_10_us r 3 h19)
    (cut5_7_10_us r 0 h8)
    (cut5_10_z_7s r 10 h9)

theorem seed30189 (r : Model) : Yes (asgn r) (seeds 30189) :=
  moveClause r 30189 (sparseMask 0xdd00ff01c0042304ea05ec060906d006f9079e0913093d096109e90b410c8d30b730b930df30e7313d3145322f323132453247328b328d32b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7199 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6770 r) rfl
  let h15 := neg h (eq6769 r) rfl
  let h16 := neg h (eq6735 r) rfl
  let h17 := neg h (eq6734 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6606 r) rfl
  let h21 := neg h (eq6602 r) rfl
  let h22 := neg h (eq6559 r) rfl
  let h23 := neg h (eq6555 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1202 r) rfl
  let h27 := neg h (eq1184 r) rfl
  let h28 := neg h (eq1163 r) rfl
  let h29 := neg h (eq531 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 4 3 0 9 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h18)
    (cut4_0_5_us r 3 h24)
    (cut4_9_5_us r 0 h13)
    (cut4_6_5_9s r h6)
    (cut4_5_z_6s r 5 h12)
    (cut3_4_z_5s r 4 h19)
    (cut3_0_z_us r 4 3 h30)
    (cut3_9_z_us r 4 0 h27)
    (cut3_6_z_9s r 4 h15)
    (cut3_5_z_6s r 4 h17)
    (cut0_4_z_5s r 3 h25)
    (cut0_3_z_us r 3 4 h29)
    (cut0_9_z_us r 3 0 h28)
    (cut0_6_z_9s r 3 h21)
    (cut0_5_z_6s r 3 h23)
    (cut9_4_z_up r 0 5 h33)
    (cut9_3_z_up r 0 4 h32)
    (cut9_0_z_up r 0 3 h31)
    (cut9_6_z_up r 0 9 h35)
    (cut9_5_z_up r 0 6 h34)
    (cut6_4_9_us r 5 h10)
    (cut6_3_9_us r 4 h14)
    (cut6_0_9_us r 3 h20)
    (cut6_9_z_us r 9 0 h26)
    (cut6_5_9_us r 6 h7)
    (cut5_4_6_us r 5 h11)
    (cut5_3_6_us r 4 h16)
    (cut5_0_6_us r 3 h22)
    (cut5_9_6_us r 0 h9)
    (cut5_6_z_9s r 6 h8)

theorem seed30190 (r : Model) : Yes (asgn r) (seeds 30190) :=
  moveClause r 30190 (sparseMask 0xdd00ff0423060f07c7098509a909cd09e90b410ccb30b730b930e930f13185318d322f32313259325b32a732a932b732c532c732fd335f3391339335f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6783 r) rfl
  let h16 := neg h (eq6745 r) rfl
  let h17 := neg h (eq6744 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6642 r) rfl
  let h21 := neg h (eq6638 r) rfl
  let h22 := neg h (eq6564 r) rfl
  let h23 := neg h (eq6560 r) rfl
  let h24 := neg h (eq6536 r) rfl
  let h25 := neg h (eq6535 r) rfl
  let h26 := neg h (eq1256 r) rfl
  let h27 := neg h (eq1238 r) rfl
  let h28 := neg h (eq1220 r) rfl
  let h29 := neg h (eq531 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 4 3 0 10 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h18)
    (cut4_0_5_us r 3 h24)
    (cut4_10_5_us r 0 h13)
    (cut4_7_5_10s r h6)
    (cut4_5_z_7s r 5 h12)
    (cut3_4_z_5s r 4 h19)
    (cut3_0_z_us r 4 3 h30)
    (cut3_10_z_us r 4 0 h27)
    (cut3_7_z_10s r 4 h15)
    (cut3_5_z_7s r 4 h17)
    (cut0_4_z_5s r 3 h25)
    (cut0_3_z_us r 3 4 h29)
    (cut0_10_z_us r 3 0 h28)
    (cut0_7_z_10s r 3 h21)
    (cut0_5_z_7s r 3 h23)
    (cut10_4_z_up r 0 5)
    (cut10_3_z_up r 0 4)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut10_5_z_up r 0 7)
    (cut7_4_10_us r 5 h10)
    (cut7_3_10_us r 4 h14)
    (cut7_0_10_us r 3 h20)
    (cut7_10_z_us r 10 0 h26)
    (cut7_5_10_us r 7 h7)
    (cut5_4_7_us r 5 h11)
    (cut5_3_7_us r 4 h16)
    (cut5_0_7_us r 3 h22)
    (cut5_10_7_us r 0 h9)
    (cut5_7_z_10s r 7 h8)

theorem seed30191 (r : Model) : Yes (asgn r) (seeds 30191) :=
  moveClause r 30191 (sparseMask 0xdd0103042306ed07c7098509a909cd09e90b410ccb30bb30bd312931313185318d32413243325d325f32a732a932c332c932cb32fd33e73407340936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7332 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6783 r) rfl
  let h16 := neg h (eq6747 r) rfl
  let h17 := neg h (eq6746 r) rfl
  let h18 := neg h (eq6733 r) rfl
  let h19 := neg h (eq6732 r) rfl
  let h20 := neg h (eq6642 r) rfl
  let h21 := neg h (eq6638 r) rfl
  let h22 := neg h (eq6596 r) rfl
  let h23 := neg h (eq6592 r) rfl
  let h24 := neg h (eq6538 r) rfl
  let h25 := neg h (eq6537 r) rfl
  let h26 := neg h (eq1256 r) rfl
  let h27 := neg h (eq1238 r) rfl
  let h28 := neg h (eq1220 r) rfl
  let h29 := neg h (eq531 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 4 3 0 10 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_6_us r 4 h18)
    (cut4_0_6_us r 3 h24)
    (cut4_10_6_us r 0 h13)
    (cut4_7_6_10s r h6)
    (cut4_6_z_7s r 6 h12)
    (cut3_4_z_6s r 4 h19)
    (cut3_0_z_us r 4 3 h30)
    (cut3_10_z_us r 4 0 h27)
    (cut3_7_z_10s r 4 h15)
    (cut3_6_z_7s r 4 h17)
    (cut0_4_z_6s r 3 h25)
    (cut0_3_z_us r 3 4 h29)
    (cut0_10_z_us r 3 0 h28)
    (cut0_7_z_10s r 3 h21)
    (cut0_6_z_7s r 3 h23)
    (cut10_4_z_up r 0 6)
    (cut10_3_z_up r 0 4)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut7_4_10_us r 6 h10)
    (cut7_3_10_us r 4 h14)
    (cut7_0_10_us r 3 h20)
    (cut7_10_z_us r 10 0 h26)
    (cut7_6_10_us r 7 h7)
    (cut6_4_7_us r 6 h11)
    (cut6_3_7_us r 4 h16)
    (cut6_0_7_us r 3 h22)
    (cut6_10_7_us r 0 h9)
    (cut6_7_z_10s r 7 h8)

theorem seed30192 (r : Model) : Yes (asgn r) (seeds 30192) :=
  moveClause r 30192 (sparseMask 0xff024502d4043f04ea05ec060f06d007c108560921093d09690a490ac30b4130d730db3161316531e731eb322f32313259325b328f329132b532c532c732ed335b337d337f35e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6771 r) rfl
  let h16 := neg h (eq6745 r) rfl
  let h17 := neg h (eq6744 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6689 r) rfl
  let h21 := neg h (eq6687 r) rfl
  let h22 := neg h (eq6622 r) rfl
  let h23 := neg h (eq6620 r) rfl
  let h24 := neg h (eq6553 r) rfl
  let h25 := neg h (eq6551 r) rfl
  let h26 := neg h (eq1206 r) rfl
  let h27 := neg h (eq1184 r) rfl
  let h28 := neg h (eq1170 r) rfl
  let h29 := neg h (eq545 r) rfl
  let h30 := neg h (eq292 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 4 3 1 9 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h18)
    (cut4_1_5_us r 3 h24)
    (cut4_9_5_us r 1 h13)
    (cut4_7_5_9s r h6)
    (cut4_5_z_7s r 5 h12)
    (cut3_4_z_5s r 4 h19)
    (cut3_1_z_us r 4 3 h30)
    (cut3_9_z_us r 4 1 h27)
    (cut3_7_z_9s r 4 h15)
    (cut3_5_z_7s r 4 h17)
    (cut1_4_z_5s r 3 h25)
    (cut1_3_z_us r 3 4 h29)
    (cut1_9_z_us r 3 1 h28)
    (cut1_7_z_9s r 3 h21)
    (cut1_5_z_7s r 3 h23)
    (cut9_4_z_up r 1 5 h33)
    (cut9_3_z_up r 1 4 h32)
    (cut9_1_z_up r 1 3 h31)
    (cut9_7_z_up r 1 9 h35)
    (cut9_5_z_up r 1 7 h34)
    (cut7_4_9_us r 5 h10)
    (cut7_3_9_us r 4 h14)
    (cut7_1_9_us r 3 h20)
    (cut7_9_z_us r 9 1 h26)
    (cut7_5_9_us r 7 h7)
    (cut5_4_7_us r 5 h11)
    (cut5_3_7_us r 4 h16)
    (cut5_1_7_us r 3 h22)
    (cut5_9_7_us r 1 h9)
    (cut5_7_z_9s r 7 h8)

theorem seed30193 (r : Model) : Yes (asgn r) (seeds 30193) :=
  moveClause r 30193 (sparseMask 0xff0353045b060906ff099d09a909c70ab30ad10b4130d930dd3123312732153219322f32313245324732a332a532b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6782 r) rfl
  let h15 := neg h (eq6781 r) rfl
  let h16 := neg h (eq6735 r) rfl
  let h17 := neg h (eq6734 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6712 r) rfl
  let h21 := neg h (eq6710 r) rfl
  let h22 := neg h (eq6591 r) rfl
  let h23 := neg h (eq6589 r) rfl
  let h24 := neg h (eq6554 r) rfl
  let h25 := neg h (eq6552 r) rfl
  let h26 := neg h (eq1253 r) rfl
  let h27 := neg h (eq1238 r) rfl
  let h28 := neg h (eq1232 r) rfl
  let h29 := neg h (eq559 r) rfl
  let h30 := neg h (eq427 r) rfl
  sixTest r.q 4 3 2 10 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h18)
    (cut4_2_5_us r 3 h24)
    (cut4_10_5_us r 2 h13)
    (cut4_6_5_10s r h6)
    (cut4_5_z_6s r 5 h12)
    (cut3_4_z_5s r 4 h19)
    (cut3_2_z_us r 4 3 h30)
    (cut3_10_z_us r 4 2 h27)
    (cut3_6_z_10s r 4 h15)
    (cut3_5_z_6s r 4 h17)
    (cut2_4_z_5s r 3 h25)
    (cut2_3_z_us r 3 4 h29)
    (cut2_10_z_us r 3 2 h28)
    (cut2_6_z_10s r 3 h21)
    (cut2_5_z_6s r 3 h23)
    (cut10_4_z_up r 2 5)
    (cut10_3_z_up r 2 4)
    (cut10_2_z_up r 2 3)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut6_4_10_us r 5 h10)
    (cut6_3_10_us r 4 h14)
    (cut6_2_10_us r 3 h20)
    (cut6_10_z_us r 10 2 h26)
    (cut6_5_10_us r 6 h7)
    (cut5_4_6_us r 5 h11)
    (cut5_3_6_us r 4 h16)
    (cut5_2_6_us r 3 h22)
    (cut5_10_6_us r 2 h9)
    (cut5_6_z_10s r 6 h8)

theorem seed30194 (r : Model) : Yes (asgn r) (seeds 30194) :=
  moveClause r 30194 (sparseMask 0x3d00ff016d018f04af04c505b105c7060f06af0703074507810807082d083d0af90b410c0b307f3085312b322f32313259325b32af32b132c532c7332b332d3351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq6931 r) rfl
  let h7 := neg h (eq6930 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6850 r) rfl
  let h11 := neg h (eq6849 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6787 r) rfl
  let h16 := neg h (eq6745 r) rfl
  let h17 := neg h (eq6744 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6593 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq932 r) rfl
  let h28 := neg h (eq899 r) rfl
  let h29 := neg h (eq857 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq730 r) rfl
  let h32 := neg h (eq612 r) rfl
  let h33 := neg h (eq601 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq184 r) rfl
  sixTest r.q 4 3 6 0 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h18)
    (cut4_6_5_us r 3 h15)
    (cut4_0_5_6s r h10)
    (cut4_7_5_us r 0 h14)
    (cut4_5_z_7s r 5 h13)
    (cut3_4_z_5s r 4 h19)
    (cut3_6_z_us r 4 3 h27)
    (cut3_0_z_6s r 4 h21)
    (cut3_7_z_us r 4 0 h25)
    (cut3_5_z_7s r 4 h17)
    (cut6_4_z_us r 3 5 h31)
    (cut6_3_z_us r 3 4 h33)
    (cut6_0_z_us r 3 6 h35)
    (cut6_7_z_us r 3 0 h23)
    (cut6_5_z_7s r 3 h8)
    (cut0_4_6_5s r h11)
    (cut0_3_6_us r 4 h22)
    (cut0_6_z_us r 6 3 h28)
    (cut0_7_6_us r 0 h20)
    (cut0_5_6_7s r h7)
    (cut7_4_z_us r 0 5 h30)
    (cut7_3_z_us r 0 4 h32)
    (cut7_6_z_us r 0 3 h26)
    (cut7_0_z_us r 0 6 h34)
    (cut7_5_z_us r 0 7 h29)
    (cut5_4_7_us r 5 h12)
    (cut5_3_7_us r 4 h16)
    (cut5_6_7_us r 3 h9)
    (cut5_0_7_6s r h6)
    (cut5_7_z_us r 7 0 h24)

theorem seed30195 (r : Model) : Yes (asgn r) (seeds 30195) :=
  moveClause r 30195 (sparseMask 0x4700ff018f04af04c505b105c70609069b06af0745076f078107cb0807083d0b030b410bc7308b309131293131322f32313245324732af32b132b932bb332f3331334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq6931 r) rfl
  let h7 := neg h (eq6930 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6852 r) rfl
  let h10 := neg h (eq6851 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6596 r) rfl
  let h20 := neg h (eq6592 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq953 r) rfl
  let h28 := neg h (eq932 r) rfl
  let h29 := neg h (eq857 r) rfl
  let h30 := neg h (eq847 r) rfl
  let h31 := neg h (eq741 r) rfl
  let h32 := neg h (eq730 r) rfl
  let h33 := neg h (eq612 r) rfl
  let h34 := neg h (eq601 r) rfl
  let h35 := neg h (eq201 r) rfl
  sixTest r.q 4 3 7 0 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_7_5_us r 3 h13)
    (cut4_0_5_7s r h9)
    (cut4_6_5_us r 0 h14)
    (cut4_5_z_6s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_7_z_us r 4 3 h24)
    (cut3_0_z_7s r 4 h21)
    (cut3_6_z_us r 4 0 h28)
    (cut3_5_z_6s r 4 h16)
    (cut7_4_z_us r 3 5 h31)
    (cut7_3_z_us r 3 4 h33)
    (cut7_0_z_us r 3 7 h35)
    (cut7_6_z_us r 3 0 h26)
    (cut7_5_z_us r 3 6 h29)
    (cut0_4_7_5s r h10)
    (cut0_3_7_us r 4 h22)
    (cut0_7_z_us r 7 3 h25)
    (cut0_6_7_us r 0 h20)
    (cut0_5_7_6s r h7)
    (cut6_4_z_us r 0 5 h32)
    (cut6_3_z_us r 0 4 h34)
    (cut6_7_z_us r 0 3 h23)
    (cut6_0_z_7s r 0 h19)
    (cut6_5_z_us r 0 6 h30)
    (cut5_4_6_us r 5 h11)
    (cut5_3_6_us r 4 h15)
    (cut5_7_6_us r 3 h8)
    (cut5_0_6_7s r h6)
    (cut5_6_z_us r 6 0 h27)

theorem seed30196 (r : Model) : Yes (asgn r) (seeds 30196) :=
  moveClause r 30196 (sparseMask 0x5b00ff01aa01c004d904ea05db05ec061506c106d008b308d508f60913093d096e0b110b410c4d30a330a931b7322f3231326f327132b332b532d332d533373339336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6856 r) rfl
  let h10 := neg h (eq6855 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq6756 r) rfl
  let h16 := neg h (eq6755 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6663 r) rfl
  let h20 := neg h (eq6528 r) rfl
  let h21 := neg h (eq6525 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 4 3 9 0 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_9_5_us r 3 h13)
    (cut4_0_5_9s r h9)
    (cut4_8_5_us r 0 h14)
    (cut4_5_z_8s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_9_z_us r 4 3 h22)
    (cut3_0_z_9s r 4 h20)
    (cut3_8_z_us r 4 0 h25)
    (cut3_5_z_8s r 4 h16)
    (cut9_4_z_up r 3 5 h32)
    (cut9_3_z_up r 3 4 h31)
    (cut9_0_z_up r 3 9 h30)
    (cut9_8_z_up r 3 0 h34)
    (cut9_5_z_up r 3 8 h33)
    (cut0_4_9_5s r h10)
    (cut0_3_9_us r 4 h21)
    (cut0_9_z_us r 9 3 h23)
    (cut0_8_9_us r 0 h19)
    (cut0_5_9_8s r h7)
    (cut8_4_z_us r 0 5 h27)
    (cut8_3_z_us r 0 4 h28)
    (cut8_9_z_up r 0 3 h35)
    (cut8_0_z_9p r 0 h29)
    (cut8_5_z_us r 0 8 h26)
    (cut5_4_8_us r 5 h11)
    (cut5_3_8_us r 4 h15)
    (cut5_9_8_us r 3 h8)
    (cut5_0_8_9s r h6)
    (cut5_8_z_us r 8 0 h24)

theorem seed30197 (r : Model) : Yes (asgn r) (seeds 30197) :=
  moveClause r 30197 (sparseMask 0x5b00ff01c004ea05ec06210913093d09a909bf0b110b410ccb30a330a931f5322f3231329f32a132b532b732f332f533373339339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6856 r) rfl
  let h10 := neg h (eq6855 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6780 r) rfl
  let h16 := neg h (eq6779 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6694 r) rfl
  let h20 := neg h (eq6528 r) rfl
  let h21 := neg h (eq6525 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 4 3 9 0 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_9_5_us r 3 h14)
    (cut4_0_5_9s r h9)
    (cut4_10_5_us r 0 h13)
    (cut4_5_z_10s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_9_z_us r 4 3 h24)
    (cut3_0_z_9s r 4 h20)
    (cut3_10_z_us r 4 0 h23)
    (cut3_5_z_10s r 4 h16)
    (cut9_4_z_up r 3 5 h28)
    (cut9_3_z_up r 3 4 h27)
    (cut9_0_z_up r 3 9 h26)
    (cut9_10_z_up r 3 0)
    (cut9_5_z_10p r 3)
    (cut0_4_9_5s r h10)
    (cut0_3_9_us r 4 h21)
    (cut0_9_z_us r 9 3 h25)
    (cut0_10_9_us r 0 h19)
    (cut0_5_9_10s r h7)
    (cut10_4_z_up r 0 5)
    (cut10_3_z_up r 0 4)
    (cut10_9_z_up r 0 3)
    (cut10_0_z_up r 0 9)
    (cut10_5_z_up r 0 10)
    (cut5_4_10_us r 5 h11)
    (cut5_3_10_us r 4 h15)
    (cut5_9_10_us r 3 h8)
    (cut5_0_10_9s r h6)
    (cut5_10_z_us r 10 0 h22)

theorem seed30198 (r : Model) : Yes (asgn r) (seeds 30198) :=
  moveClause r 30198 (sparseMask 0xff030b03e204ea05ec0621092f093d09a909bf0ab30b110b4131c931cd31f9322f3231329f32a132b532b732f332f5339b3577357938bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7564 r) rfl
  let h7 := neg h (eq7563 r) rfl
  let h8 := neg h (eq7144 r) rfl
  let h9 := neg h (eq7143 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6780 r) rfl
  let h16 := neg h (eq6779 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6696 r) rfl
  let h20 := neg h (eq6674 r) rfl
  let h21 := neg h (eq6672 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1184 r) rfl
  let h25 := neg h (eq1177 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 4 3 9 2 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_9_5_us r 3 h14)
    (cut4_2_5_9s r h8)
    (cut4_10_5_us r 2 h13)
    (cut4_5_z_10s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_9_z_us r 4 3 h24)
    (cut3_2_z_9s r 4 h20)
    (cut3_10_z_us r 4 2 h23)
    (cut3_5_z_10s r 4 h16)
    (cut9_4_z_up r 3 5 h28)
    (cut9_3_z_up r 3 4 h27)
    (cut9_2_z_up r 3 9 h26)
    (cut9_10_z_up r 3 2)
    (cut9_5_z_10p r 3)
    (cut2_4_9_5s r h9)
    (cut2_3_9_us r 4 h21)
    (cut2_9_z_us r 9 3 h25)
    (cut2_10_9_us r 2 h19)
    (cut2_5_9_10s r h7)
    (cut10_4_z_up r 2 5)
    (cut10_3_z_up r 2 4)
    (cut10_9_z_up r 2 3)
    (cut10_2_z_up r 2 9)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_us r 5 h11)
    (cut5_3_10_us r 4 h15)
    (cut5_9_10_us r 3 h10)
    (cut5_2_10_9s r h6)
    (cut5_10_z_us r 10 2 h22)

theorem seed30199 (r : Model) : Yes (asgn r) (seeds 30199) :=
  moveClause r 30199 (sparseMask 0x6500ff04ea05ec061b06d0093d0957098509a90b150b410c8d30af30b531f3322f32313287328932b532b732e332e5333b333d338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq52 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6858 r) rfl
  let h10 := neg h (eq6857 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6768 r) rfl
  let h16 := neg h (eq6767 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6693 r) rfl
  let h20 := neg h (eq6534 r) rfl
  let h21 := neg h (eq6531 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 4 3 10 0 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h13)
    (cut4_0_5_10s r h9)
    (cut4_9_5_us r 0 h14)
    (cut4_5_z_9s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h22)
    (cut3_0_z_10s r 4 h20)
    (cut3_9_z_us r 4 0 h25)
    (cut3_5_z_9s r 4 h16)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_5_z_up r 3 9)
    (cut0_4_10_5s r h10)
    (cut0_3_10_us r 4 h21)
    (cut0_10_z_us r 10 3 h23)
    (cut0_9_10_us r 0 h19)
    (cut0_5_10_9s r h7)
    (cut9_4_z_up r 0 5 h27)
    (cut9_3_z_up r 0 4 h26)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h28)
    (cut5_4_9_us r 5 h11)
    (cut5_3_9_us r 4 h15)
    (cut5_10_9_us r 3 h8)
    (cut5_0_9_10s r h6)
    (cut5_9_z_us r 9 0 h24)

theorem seed30200 (r : Model) : Yes (asgn r) (seeds 30200) :=
  moveClause r 30200 (sparseMask 0xff031103ce04d905db061506c108b308d5099d09a909d00aa90b150b4131fd32013225322f3231326f327132b332b732d332d5337335873589384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq7152 r) rfl
  let h9 := neg h (eq7151 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq6756 r) rfl
  let h16 := neg h (eq6755 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6718 r) rfl
  let h20 := neg h (eq6700 r) rfl
  let h21 := neg h (eq6698 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := pos h (eq488 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 4 3 10 2 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h13)
    (cut4_2_5_10s r h8)
    (cut4_8_5_us r 2 h14)
    (cut4_5_z_8s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h22)
    (cut3_2_z_10s r 4 h20)
    (cut3_8_z_us r 4 2 h25)
    (cut3_5_z_8s r 4 h16)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_5_z_up r 3 8)
    (cut2_4_10_5s r h9)
    (cut2_3_10_us r 4 h21)
    (cut2_10_z_us r 10 3 h23)
    (cut2_8_10_us r 2 h19)
    (cut2_5_10_8s r h7)
    (cut8_4_z_us r 2 5 h27)
    (cut8_3_z_us r 2 4 h28)
    (cut8_10_z_up r 2 3 h30)
    (cut8_2_z_10p r 2 h29)
    (cut8_5_z_us r 2 8 h26)
    (cut5_4_8_us r 5 h11)
    (cut5_3_8_us r 4 h15)
    (cut5_10_8_us r 3 h10)
    (cut5_2_8_10s r h6)
    (cut5_8_z_us r 8 2 h24)

theorem seed30201 (r : Model) : Yes (asgn r) (seeds 30201) :=
  moveClause r 30201 (sparseMask 0xff031104ea05ec061b06d0093d0957099d09a90aaf0b150b4131fd32013229322f32313287328932b532b732e332e533873587358938bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7564 r) rfl
  let h7 := neg h (eq7563 r) rfl
  let h8 := neg h (eq7152 r) rfl
  let h9 := neg h (eq7151 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := neg h (eq6768 r) rfl
  let h16 := neg h (eq6767 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq6720 r) rfl
  let h20 := neg h (eq6700 r) rfl
  let h21 := neg h (eq6698 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 4 3 10 2 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h13)
    (cut4_2_5_10s r h8)
    (cut4_9_5_us r 2 h14)
    (cut4_5_z_9s r 5 h12)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h22)
    (cut3_2_z_10s r 4 h20)
    (cut3_9_z_us r 4 2 h25)
    (cut3_5_z_9s r 4 h16)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_5_z_up r 3 9)
    (cut2_4_10_5s r h9)
    (cut2_3_10_us r 4 h21)
    (cut2_10_z_us r 10 3 h23)
    (cut2_9_10_us r 2 h19)
    (cut2_5_10_9s r h7)
    (cut9_4_z_up r 2 5 h27)
    (cut9_3_z_up r 2 4 h26)
    (cut9_10_z_up r 2 3)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h28)
    (cut5_4_9_us r 5 h11)
    (cut5_3_9_us r 4 h15)
    (cut5_10_9_us r 3 h10)
    (cut5_2_9_10s r h6)
    (cut5_9_z_us r 9 2 h24)

end ElevenFiveSAT
