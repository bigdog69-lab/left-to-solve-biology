import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29440 (r : Model) : Yes (asgn r) (seeds 29440) :=
  moveClause r 29440 (sparseMask 0x9301a303d003e204d804ea07bb084a085608ee08f6093d0968096e0a6d0b1131533157318131b131b5327732793293377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h15)
    (cut8_3_9_up r 2 h17)
    (cut8_9_z_up r 9 3 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_2_8_us r 7 h9)
    (cut7_3_8_us r 2 h7)
    (cut7_9_8_up r 3 h23)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h10)
    (cut2_3_7_us r 2 h13)
    (cut2_9_7_us r 3 h11)
    (cut3_8_z_9s r 2 h6)
    (cut3_7_z_8s r 2 h8)
    (cut3_2_z_7s r 2 h12)
    (cut3_9_z_us r 2 3 h14)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h20)
    (cut9_2_z_up r 3 7 h16)
    (cut9_3_z_up r 3 2 h18)

theorem seed29441 (r : Model) : Yes (asgn r) (seeds 29441) :=
  moveClause r 29441 (sparseMask 0x9301a303d003e205da05ec07bb084a085608ee08f6094b0968096e0a7d0b71315b315f318131b131b532db32dd32ef377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 2 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h15)
    (cut8_4_9_up r 2 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_2_8_us r 7 h9)
    (cut7_4_8_us r 2 h7)
    (cut7_9_8_up r 4 h23)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h10)
    (cut2_4_7_us r 2 h13)
    (cut2_9_7_us r 4 h11)
    (cut4_8_z_9s r 2 h6)
    (cut4_7_z_8s r 2 h8)
    (cut4_2_z_7s r 2 h12)
    (cut4_9_z_us r 2 4 h14)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h20)
    (cut9_2_z_up r 4 7 h16)
    (cut9_4_z_up r 4 2 h18)

theorem seed29442 (r : Model) : Yes (asgn r) (seeds 29442) :=
  moveClause r 29442 (sparseMask 0x18301a702ff03ce05d8084808ec09b509cc09d00a7d0b75315b315f318b31b131b532db32dd32ff378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 7 2 4 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_4_10_up r 2 h16)
    (cut8_10_z_up r 10 4 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_2_8_us r 7 h9)
    (cut7_4_8_us r 2 h7)
    (cut7_10_8_up r 4 h19)
    (cut2_8_7_10s r h5)
    (cut2_7_z_8s r 7 h10)
    (cut2_4_7_us r 2 h13)
    (cut2_10_7_us r 4 h11)
    (cut4_8_z_10s r 2 h6)
    (cut4_7_z_8s r 2 h8)
    (cut4_2_z_7s r 2 h12)
    (cut4_10_z_us r 2 4 h14)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)

theorem seed29443 (r : Model) : Yes (asgn r) (seeds 29443) :=
  moveClause r 29443 (sparseMask 0x9301a303d003e206c006d007bb084a085608ee08f608fd09570968096e0a8b3163316731b131b53369336b3383355f377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7131 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 2 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h15)
    (cut8_5_9_up r 2 h17)
    (cut8_9_z_up r 9 5 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_2_8_us r 7 h10)
    (cut7_5_8_us r 2 h8)
    (cut7_9_8_up r 5 h23)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_9_7_5s r h6)
    (cut5_8_z_9s r 2 h7)
    (cut5_7_z_8s r 2 h9)
    (cut5_2_z_7s r 2 h12)
    (cut5_9_z_us r 2 5 h14)
    (cut9_8_z_up r 5 9 h22)
    (cut9_7_z_up r 5 8 h20)
    (cut9_2_z_up r 5 7 h16)
    (cut9_5_z_up r 5 2 h18)

theorem seed29444 (r : Model) : Yes (asgn r) (seeds 29444) :=
  moveClause r 29444 (sparseMask 0x9301a703ce06be07bb084808ec097109bf09cc09d00a8b3163316731b131b53369336b33973561378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 7 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h17)
    (cut8_2_10_up r 7 h15)
    (cut8_5_10_up r 2 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_2_8_us r 7 h10)
    (cut7_5_8_us r 2 h8)
    (cut7_10_8_up r 5 h19)
    (cut2_8_7_10s r h5)
    (cut2_7_z_8s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut5_8_z_10s r 2 h7)
    (cut5_7_z_8s r 2 h9)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)

theorem seed29445 (r : Model) : Yes (asgn r) (seeds 29445) :=
  moveClause r 29445 (sparseMask 0x9301a303d003e20790079e07bb084a085608ee08f6090109610968096e0a97316b316f31b131b533eb33ed33ff365d377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7258 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 2 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_2_9_up r 7 h15)
    (cut8_6_9_up r 2 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_2_8_us r 7 h10)
    (cut7_6_8_us r 2 h8)
    (cut7_9_8_up r 6 h23)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h11)
    (cut2_6_7_us r 2 h13)
    (cut2_9_7_6s r h6)
    (cut6_8_z_9s r 2 h7)
    (cut6_7_z_8s r 2 h9)
    (cut6_2_z_7s r 2 h12)
    (cut6_9_z_us r 2 6 h14)
    (cut9_8_z_up r 6 9 h22)
    (cut9_7_z_up r 6 8 h20)
    (cut9_2_z_up r 6 7 h16)
    (cut9_6_z_up r 6 2 h18)

theorem seed29446 (r : Model) : Yes (asgn r) (seeds 29446) :=
  moveClause r 29446 (sparseMask 0xcd01a301aa01c004d804ea07bb084a085608ee08f609130968096e09e90c8d308b30913171317931b732633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_0_9_up r 3 h15)
    (cut8_9_z_up r 9 0 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h6)
    (cut7_0_8_us r 3 h10)
    (cut7_9_8_up r 0 h23)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h8)
    (cut0_8_z_9s r 3 h9)
    (cut0_7_z_8s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_9_z_us r 3 0 h14)
    (cut9_8_z_up r 0 9 h22)
    (cut9_7_z_up r 0 8 h20)
    (cut9_3_z_up r 0 7 h18)
    (cut9_0_z_up r 0 3 h16)

theorem seed29447 (r : Model) : Yes (asgn r) (seeds 29447) :=
  moveClause r 29447 (sparseMask 0x18301a601a7040d04d6084808ec098509cc09d009e90ccb308b30913171317931bf32653277327937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 7 3 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h16)
    (cut8_0_10_up r 3 h15)
    (cut8_10_z_up r 10 0 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_3_8_us r 7 h6)
    (cut7_0_8_us r 3 h10)
    (cut7_10_8_up r 0 h19)
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_10_7_us r 0 h8)
    (cut0_8_z_10s r 3 h9)
    (cut0_7_z_8s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_10_z_us r 3 0 h14)
    (cut10_8_z_up r 0 10)
    (cut10_7_z_up r 0 8)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)

theorem seed29448 (r : Model) : Yes (asgn r) (seeds 29448) :=
  moveClause r 29448 (sparseMask 0xcd01a302c202d404d804ea07bb084a085608ee08f609210968096e0a490ac33151315531af31b331ef32633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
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
  fiveTestAlt r.q 8 7 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_1_9_up r 3 h15)
    (cut8_9_z_up r 9 1 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h6)
    (cut7_1_8_us r 3 h10)
    (cut7_9_8_up r 1 h23)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h7)
    (cut3_1_7_us r 3 h12)
    (cut3_9_7_us r 1 h8)
    (cut1_8_z_9s r 3 h9)
    (cut1_7_z_8s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut1_9_z_us r 3 1 h14)
    (cut9_8_z_up r 1 9 h22)
    (cut9_7_z_up r 1 8 h20)
    (cut9_3_z_up r 1 7 h18)
    (cut9_1_z_up r 1 3 h16)

theorem seed29449 (r : Model) : Yes (asgn r) (seeds 29449) :=
  moveClause r 29449 (sparseMask 0xcd01a303d003e204d804ea07bb084a085608ee08f6092f0968096e0aaf0ad13153315731b131b531f132633277327937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6760 r) rfl
  let h7 := neg h (eq6759 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 3 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h17)
    (cut8_2_9_up r 3 h15)
    (cut8_9_z_up r 9 2 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h6)
    (cut7_2_8_us r 3 h10)
    (cut7_9_8_up r 2 h23)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h7)
    (cut3_2_7_us r 3 h12)
    (cut3_9_7_us r 2 h8)
    (cut2_8_z_9s r 3 h9)
    (cut2_7_z_8s r 3 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_9_z_us r 3 2 h14)
    (cut9_8_z_up r 2 9 h22)
    (cut9_7_z_up r 2 8 h20)
    (cut9_3_z_up r 2 7 h18)
    (cut9_2_z_up r 2 3 h16)

theorem seed29450 (r : Model) : Yes (asgn r) (seeds 29450) :=
  moveClause r 29450 (sparseMask 0xcd01a304d804ea05da05ec07bb084a085608ee08f6094b0968096e0adf0b713255325732633277327932db32dd32ef37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h15)
    (cut8_4_9_up r 3 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h9)
    (cut7_4_8_us r 3 h7)
    (cut7_9_8_up r 4 h23)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_9_7_us r 4 h11)
    (cut4_8_z_9s r 3 h6)
    (cut4_7_z_8s r 3 h8)
    (cut4_3_z_7s r 3 h12)
    (cut4_9_z_us r 3 4 h14)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h20)
    (cut9_3_z_up r 4 7 h16)
    (cut9_4_z_up r 4 3 h18)

theorem seed29451 (r : Model) : Yes (asgn r) (seeds 29451) :=
  moveClause r 29451 (sparseMask 0xcd01a704d605d807bb084808ec09b509cc09d00adf0b753255325732653277327932db32dd32ff37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 7 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h15)
    (cut8_4_10_up r 3 h16)
    (cut8_10_z_up r 10 4 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_3_8_us r 7 h9)
    (cut7_4_8_us r 3 h7)
    (cut7_10_8_up r 4 h19)
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_10_7_us r 4 h11)
    (cut4_8_z_10s r 3 h6)
    (cut4_7_z_8s r 3 h8)
    (cut4_3_z_7s r 3 h12)
    (cut4_10_z_us r 3 4 h14)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)

theorem seed29452 (r : Model) : Yes (asgn r) (seeds 29452) :=
  moveClause r 29452 (sparseMask 0xcd01a304d804ea06c006d007bb084a085608ee08f608fd09570968096e0aed3259325b327732793369336b338335a737af) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7167 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 3 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h19)
    (cut8_3_9_up r 7 h15)
    (cut8_5_9_up r 3 h17)
    (cut8_9_z_up r 9 5 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_3_8_us r 7 h10)
    (cut7_5_8_us r 3 h8)
    (cut7_9_8_up r 5 h23)
    (cut3_8_7_9s r h5)
    (cut3_7_z_8s r 7 h11)
    (cut3_5_7_us r 3 h13)
    (cut3_9_7_5s r h6)
    (cut5_8_z_9s r 3 h7)
    (cut5_7_z_8s r 3 h9)
    (cut5_3_z_7s r 3 h12)
    (cut5_9_z_us r 3 5 h14)
    (cut9_8_z_up r 5 9 h22)
    (cut9_7_z_up r 5 8 h20)
    (cut9_3_z_up r 5 7 h16)
    (cut9_5_z_up r 5 3 h18)

theorem seed29453 (r : Model) : Yes (asgn r) (seeds 29453) :=
  moveClause r 29453 (sparseMask 0xcd01a704d606be07bb084808ec097109bf09cc09d00aed3259325b327732793369336b339735a937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7168 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 7 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h17)
    (cut8_3_10_up r 7 h15)
    (cut8_5_10_up r 3 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_3_8_us r 7 h10)
    (cut7_5_8_us r 3 h8)
    (cut7_10_8_up r 5 h19)
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h11)
    (cut3_5_7_us r 3 h13)
    (cut3_10_7_5s r h6)
    (cut5_8_z_10s r 3 h7)
    (cut5_7_z_8s r 3 h9)
    (cut5_3_z_7s r 3 h12)
    (cut5_10_z_us r 3 5 h14)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed29454 (r : Model) : Yes (asgn r) (seeds 29454) :=
  moveClause r 29454 (sparseMask 0xcd01a704d604ea07bb0848085608ec096809810b1132633277327937b137bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTestAlt r.q 8 7 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h12)
    (cut8_3_10_up r 7 h10)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut7_8_z_10p r 8 h14)
    (cut7_3_8_us r 7 h7)
    (cut7_9_8_up r 3 h15)
    (cut7_10_8_9p r )
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h8)
    (cut3_9_7_us r 3 h9)
    (cut3_10_7_9s r h6)
    (cut9_8_z_10p r 3)
    (cut9_7_z_up r 3 8 h13)
    (cut9_3_z_up r 3 7 h11)
    (cut9_10_z_up r 3 9)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed29455 (r : Model) : Yes (asgn r) (seeds 29455) :=
  moveClause r 29455 (sparseMask 0xcd01a304d807bb084a08ee090f09cc0b1532653277327937af37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 8 7 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_7_9_up r 8 h11)
    (cut8_3_9_up r 7 h10)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut7_8_z_9p r 8 h12)
    (cut7_3_8_us r 7 h7)
    (cut7_10_8_up r 3 h13)
    (cut7_9_8_10p r )
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h8)
    (cut3_10_7_us r 3 h9)
    (cut3_9_7_10s r h5)
    (cut10_8_z_up r 3 9)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)

theorem seed29456 (r : Model) : Yes (asgn r) (seeds 29456) :=
  moveClause r 29456 (sparseMask 0x18301a3051505da084a08ee090f09cc0b7532d132db32dd37d737e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7447 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := pos h (eq750 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAdj r.q 8 7 4 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut8_7_9_up r 8 h11)
    (cut8_4_9_up r 7 h10)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut7_8_z_9p r 8 h12)
    (cut7_4_8_us r 7 h7)
    (cut7_10_8_up r 4 h13)
    (cut7_9_8_10p r )
    (cut4_8_7_9s r h6)
    (cut4_7_z_8s r 7 h8)
    (cut4_10_7_us r 4 h9)
    (cut4_9_7_10s r h5)
    (cut10_8_z_up r 4 9)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)

theorem seed29457 (r : Model) : Yes (asgn r) (seeds 29457) :=
  moveClause r 29457 (sparseMask 0x18301a702f903ce06ed078e084808e008ec09cc09d00ab3314d316b316f31b533e733eb33ed366d3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7266 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1137 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 8 7 6 2 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_10_up r 8 h16)
    (cut8_6_10_up r 7 h15)
    (cut8_2_10_up r 6 h14)
    (cut8_10_z_up r 10 2 h20)
    (cut7_8_z_10p r 8 h18)
    (cut7_6_8_us r 7 h7)
    (cut7_2_8_us r 6 h10)
    (cut7_10_8_up r 2 h19)
    (cut6_8_7_10p r h17)
    (cut6_7_z_8s r 7 h8)
    (cut6_2_7_us r 6 h11)
    (cut6_10_7_us r 2 h9)
    (cut2_8_6_10s r h5)
    (cut2_7_6_8s r h6)
    (cut2_6_z_7s r 6 h12)
    (cut2_10_6_us r 2 h13)
    (cut10_8_z_up r 2 10)
    (cut10_7_z_up r 2 8)
    (cut10_6_z_up r 2 7)
    (cut10_2_z_up r 2 6)

theorem seed29458 (r : Model) : Yes (asgn r) (seeds 29458) :=
  moveClause r 29458 (sparseMask 0x15d01a3050f05da05ec0790079e07bb084a085608e208ee08f60968096e0b7132c132c932cb32dd33e333eb33ed36dd36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7322 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 7 6 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut8_4_9_up r 6 h14)
    (cut8_9_z_up r 9 4 h24)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut7_4_8_us r 6 h10)
    (cut7_9_8_up r 4 h23)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)
    (cut6_4_7_us r 6 h11)
    (cut6_9_7_us r 4 h9)
    (cut4_8_6_9s r h5)
    (cut4_7_6_8s r h6)
    (cut4_6_z_7s r 6 h12)
    (cut4_9_6_us r 4 h13)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h19)
    (cut9_6_z_up r 4 7 h17)
    (cut9_4_z_up r 4 6 h15)

theorem seed29459 (r : Model) : Yes (asgn r) (seeds 29459) :=
  moveClause r 29459 (sparseMask 0x5501a702d404d604ea090909a909d009f90b1531bb31c731cb31f7327b32ab38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 9 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_3_10_up r 1 h14)
    (cut8_10_z_up r 10 3 h16)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_3_z_up r 8 1 h15)
    (cut9_10_z_up r 8 3)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut1_3_9_us r 1 h10)
    (cut1_10_9_us r 3 h8)
    (cut3_8_z_10s r 1 h6)
    (cut3_9_z_8s r 1 h7)
    (cut3_1_z_9s r 1 h9)
    (cut3_10_z_us r 1 3 h12)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)

theorem seed29460 (r : Model) : Yes (asgn r) (seeds 29460) :=
  moveClause r 29460 (sparseMask 0x5501a702d405d805ec090909b509d00a0d0b7531bb31cf31d331f732df32ff38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 8 9 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_4_10_up r 1 h14)
    (cut8_10_z_up r 10 4 h16)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_4_z_up r 8 1 h15)
    (cut9_10_z_up r 8 4)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut1_4_9_us r 1 h10)
    (cut1_10_9_us r 4 h8)
    (cut4_8_z_10s r 1 h6)
    (cut4_9_z_8s r 1 h7)
    (cut4_1_z_9s r 1 h9)
    (cut4_10_z_us r 1 4 h12)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed29461 (r : Model) : Yes (asgn r) (seeds 29461) :=
  moveClause r 29461 (sparseMask 0x5501a702d406be06d00909097109bf09d00a1d31bb31d731db336f3397352d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7106 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 9 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_5_10_up r 1 h14)
    (cut8_10_z_up r 10 5 h16)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_5_z_up r 8 1 h15)
    (cut9_10_z_up r 8 5)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut1_5_9_us r 1 h10)
    (cut1_10_9_5s r h6)
    (cut5_8_z_10s r 1 h7)
    (cut5_9_z_8s r 1 h8)
    (cut5_1_z_9s r 1 h9)
    (cut5_10_z_us r 1 5 h12)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)

theorem seed29462 (r : Model) : Yes (asgn r) (seeds 29462) :=
  moveClause r 29462 (sparseMask 0x5501a702d4078e079e0909097509c709d00a2b31bb31df31e333f1340d363738b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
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
  fiveTestAlt r.q 8 9 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_6_10_up r 1 h14)
    (cut8_10_z_up r 10 6 h16)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h13)
    (cut9_6_z_up r 8 1 h15)
    (cut9_10_z_up r 8 6)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h11)
    (cut1_6_9_us r 1 h10)
    (cut1_10_9_6s r h6)
    (cut6_8_z_10s r 1 h7)
    (cut6_9_z_8s r 1 h8)
    (cut6_1_z_9s r 1 h9)
    (cut6_10_z_us r 1 6 h12)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)

theorem seed29463 (r : Model) : Yes (asgn r) (seeds 29463) :=
  moveClause r 29463 (sparseMask 0x5501a702d40848085608ec09090968097909cd09d00a3731bb31e731eb373d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 8 9 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_9_10_up r 8)
    (cut8_1_10_9p r )
    (cut8_7_10_up r 1 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut9_8_z_10p r 8)
    (cut9_1_z_up r 8 9 h11)
    (cut9_7_z_up r 8 1 h13)
    (cut9_10_z_up r 8 7)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h9)
    (cut1_7_9_us r 1 h8)
    (cut1_10_9_7s r h6)
    (cut7_8_z_10p r 1 h14)
    (cut7_9_z_8p r 1 h15)
    (cut7_1_z_9s r 1 h7)
    (cut7_10_z_us r 1 7 h10)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed29464 (r : Model) : Yes (asgn r) (seeds 29464) :=
  moveClause r 29464 (sparseMask 0x2501a303d003e208f6092f096e097d0a5d0aaf30ad30b331c131c531f131f334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_2_9_up r 0 h13)
    (cut8_9_z_up r 9 2 h16)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_9_z_up r 8 2)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut0_2_10_us r 0 h11)
    (cut0_9_10_us r 2 h6)
    (cut2_8_z_9s r 0 h7)
    (cut2_10_z_8s r 0 h8)
    (cut2_0_z_10s r 0 h10)
    (cut2_9_z_us r 0 2 h12)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h14)

theorem seed29465 (r : Model) : Yes (asgn r) (seeds 29465) :=
  moveClause r 29465 (sparseMask 0x2501a304d804ea08f6093d096e097d0ac10b1130af30b531c131f3327d329334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 0 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_3_9_up r 0 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_9_z_up r 8 3)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut0_3_10_us r 0 h11)
    (cut0_9_10_us r 3 h8)
    (cut3_8_z_9s r 0 h6)
    (cut3_10_z_8s r 0 h7)
    (cut3_0_z_10s r 0 h10)
    (cut3_9_z_us r 0 3 h12)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h14)

theorem seed29466 (r : Model) : Yes (asgn r) (seeds 29466) :=
  moveClause r 29466 (sparseMask 0x2501a305da05ec08f6094b096e097d0b230b7130cb30cd31c131f332e132ef34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_4_9_up r 0 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_9_z_up r 8 4)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut0_4_10_us r 0 h11)
    (cut0_9_10_us r 4 h8)
    (cut4_8_z_9s r 0 h6)
    (cut4_10_z_8s r 0 h7)
    (cut4_0_z_10s r 0 h10)
    (cut4_9_z_us r 0 4 h12)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h14)

theorem seed29467 (r : Model) : Yes (asgn r) (seeds 29467) :=
  moveClause r 29467 (sparseMask 0x2501a306c006d008f608fd0957096e097d0b813107310f31c133733383338534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6894 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_5_9_up r 0 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_9_z_up r 8 5)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut0_5_10_us r 0 h11)
    (cut0_9_10_5s r h6)
    (cut5_8_z_9s r 0 h7)
    (cut5_10_z_8s r 0 h8)
    (cut5_0_z_10s r 0 h10)
    (cut5_9_z_us r 0 5 h12)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h14)

theorem seed29468 (r : Model) : Yes (asgn r) (seeds 29468) :=
  moveClause r 29468 (sparseMask 0x2501a30790079e08f609010961096e097d0bc73147314f31c133f533ff340134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6956 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 0 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_6_9_up r 0 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_9_z_up r 8 6)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut0_6_10_us r 0 h11)
    (cut0_9_10_6s r h6)
    (cut6_8_z_9s r 0 h7)
    (cut6_10_z_8s r 0 h8)
    (cut6_0_z_10s r 0 h10)
    (cut6_9_z_us r 0 6 h12)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h14)

theorem seed29469 (r : Model) : Yes (asgn r) (seeds 29469) :=
  moveClause r 29469 (sparseMask 0x2501a3084a085608ee08f609050969096e097d09cc0c0b3185318d31c1345534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 8 10 0 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_0_9_10p r )
    (cut8_7_9_up r 0 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut10_8_z_up r 8 9)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_9_z_up r 8 7)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h7)
    (cut0_7_10_us r 0 h9)
    (cut0_9_10_7s r h6)
    (cut7_8_z_9p r 0 h13)
    (cut7_10_z_8p r 0 h16)
    (cut7_0_z_10s r 0 h8)
    (cut7_9_z_us r 0 7 h10)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h12)

theorem seed29470 (r : Model) : Yes (asgn r) (seeds 29470) :=
  moveClause r 29470 (sparseMask 0x5f01a301aa01c008f60913096e097d0a4f0c8d30ab30b131b731c131c3322738b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_0_9_up r 1 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_9_z_up r 8 0)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h7)
    (cut1_0_10_us r 1 h10)
    (cut1_9_10_us r 0 h6)
    (cut0_8_z_9s r 1 h9)
    (cut0_10_z_8s r 1 h8)
    (cut0_1_z_10s r 1 h11)
    (cut0_9_z_us r 1 0 h12)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h14)

theorem seed29471 (r : Model) : Yes (asgn r) (seeds 29471) :=
  moveClause r 29471 (sparseMask 0x5f01a304d804ea08f6093d096e097d09f90b1131c331fb31ff3227327d329338b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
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
  fiveTestAlt r.q 8 10 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_3_9_up r 1 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_9_z_up r 8 3)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut1_3_10_us r 1 h10)
    (cut1_9_10_us r 3 h8)
    (cut3_8_z_9s r 1 h6)
    (cut3_10_z_8s r 1 h7)
    (cut3_1_z_10s r 1 h9)
    (cut3_9_z_us r 1 3 h12)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h14)

theorem seed29472 (r : Model) : Yes (asgn r) (seeds 29472) :=
  moveClause r 29472 (sparseMask 0x5f01a305da05ec08f6094b096e097d0a0d0b7131c332033207322732e132ef38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTestAlt r.q 8 10 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_4_9_up r 1 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_9_z_up r 8 4)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut1_4_10_us r 1 h10)
    (cut1_9_10_us r 4 h8)
    (cut4_8_z_9s r 1 h6)
    (cut4_10_z_8s r 1 h7)
    (cut4_1_z_10s r 1 h9)
    (cut4_9_z_us r 1 4 h12)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h14)

theorem seed29473 (r : Model) : Yes (asgn r) (seeds 29473) :=
  moveClause r 29473 (sparseMask 0x5f01a306c006d008f608fd0957096e097d0a1d31c3320b320f33733383354138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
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
  fiveTestAlt r.q 8 10 1 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_5_9_up r 1 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_9_z_up r 8 5)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut1_5_10_us r 1 h10)
    (cut1_9_10_5s r h6)
    (cut5_8_z_9s r 1 h7)
    (cut5_10_z_8s r 1 h8)
    (cut5_1_z_10s r 1 h9)
    (cut5_9_z_us r 1 5 h12)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h14)

theorem seed29474 (r : Model) : Yes (asgn r) (seeds 29474) :=
  moveClause r 29474 (sparseMask 0x5f01a3084a085608ee08f609050969096e097d09cc0a3731c3321b321f375538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7382 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 8 10 1 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut8_7_9_up r 1 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_9_z_up r 8 7)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h9)
    (cut1_7_10_us r 1 h8)
    (cut1_9_10_7s r h6)
    (cut7_8_z_9p r 1 h13)
    (cut7_10_z_8p r 1 h16)
    (cut7_1_z_10s r 1 h7)
    (cut7_9_z_us r 1 7 h10)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h12)

theorem seed29475 (r : Model) : Yes (asgn r) (seeds 29475) :=
  moveClause r 29475 (sparseMask 0x9f01a301aa01c008f60913096e097d09d10c8d30ad30b331b731c131c5322938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_2_9_10p r )
    (cut8_0_9_up r 2 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut10_8_z_up r 8 9)
    (cut10_2_z_up r 8 10)
    (cut10_0_z_up r 8 2)
    (cut10_9_z_up r 8 0)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h7)
    (cut2_0_10_us r 2 h10)
    (cut2_9_10_us r 0 h6)
    (cut0_8_z_9s r 2 h9)
    (cut0_10_z_8s r 2 h8)
    (cut0_2_z_10s r 2 h11)
    (cut0_9_z_us r 2 0 h12)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_2_z_10p r 0)
    (cut9_0_z_up r 0 2 h14)

theorem seed29476 (r : Model) : Yes (asgn r) (seeds 29476) :=
  moveClause r 29476 (sparseMask 0x9f01a302c202d408f60921096e097d0a490a5f31c331c531ef32293297329938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_2_9_10p r )
    (cut8_1_9_up r 2 h13)
    (cut8_9_z_up r 9 1 h16)
    (cut10_8_z_up r 8 9)
    (cut10_2_z_up r 8 10)
    (cut10_1_z_up r 8 2)
    (cut10_9_z_up r 8 1)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h10)
    (cut2_1_10_us r 2 h6)
    (cut2_9_10_us r 1 h8)
    (cut1_8_z_9s r 2 h9)
    (cut1_10_z_8s r 2 h11)
    (cut1_2_z_10s r 2 h7)
    (cut1_9_z_us r 2 1 h12)
    (cut9_8_z_up r 1 9 h15)
    (cut9_10_z_up r 1 8)
    (cut9_2_z_10p r 1)
    (cut9_1_z_up r 1 2 h14)

theorem seed29477 (r : Model) : Yes (asgn r) (seeds 29477) :=
  moveClause r 29477 (sparseMask 0x9f01a305da05ec08f6094b096e097d0a7d0b7131c532053209322932e132ef38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_2_9_10p r )
    (cut8_4_9_up r 2 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut10_8_z_up r 8 9)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_9_z_up r 8 4)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h11)
    (cut2_4_10_us r 2 h10)
    (cut2_9_10_us r 4 h8)
    (cut4_8_z_9s r 2 h6)
    (cut4_10_z_8s r 2 h7)
    (cut4_2_z_10s r 2 h9)
    (cut4_9_z_us r 2 4 h12)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h14)

theorem seed29478 (r : Model) : Yes (asgn r) (seeds 29478) :=
  moveClause r 29478 (sparseMask 0xd901a305da05ec08f6094b096e097d0adf0b71327d329b329d32ad32e132ef38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_3_9_10p r )
    (cut8_4_9_up r 3 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut10_8_z_up r 8 9)
    (cut10_3_z_up r 8 10)
    (cut10_4_z_up r 8 3)
    (cut10_9_z_up r 8 4)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h11)
    (cut3_4_10_us r 3 h10)
    (cut3_9_10_us r 4 h8)
    (cut4_8_z_9s r 3 h6)
    (cut4_10_z_8s r 3 h7)
    (cut4_3_z_10s r 3 h9)
    (cut4_9_z_us r 3 4 h12)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h14)

theorem seed29479 (r : Model) : Yes (asgn r) (seeds 29479) :=
  moveClause r 29479 (sparseMask 0x16901a3050f05da05ec08de08f6096e097d0b7132c132f732f933f5341136e136e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 8 10 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut8_4_9_up r 6 h12)
    (cut8_9_z_up r 9 4 h16)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut10_4_z_up r 8 6)
    (cut10_9_z_up r 8 4)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h8)
    (cut6_4_10_us r 6 h9)
    (cut6_9_10_us r 4 h7)
    (cut4_8_6_9s r h5)
    (cut4_10_6_8s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut4_9_6_us r 4 h11)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h13)

theorem seed29480 (r : Model) : Yes (asgn r) (seeds 29480) :=
  moveClause r 29480 (sparseMask 0x18b01a3051505da05ec08f60966096e097d09cc0b7132cf32fb32fd37cd37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := pos h (eq750 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 8 10 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut8_4_9_up r 7 h10)
    (cut8_9_z_up r 9 4 h14)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut10_4_z_up r 8 7)
    (cut10_9_z_up r 8 4)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)
    (cut7_4_10_us r 7 h7)
    (cut7_9_10_up r 4 h13)
    (cut4_8_7_9s r h5)
    (cut4_10_7_8s r h6)
    (cut4_7_z_10s r 7 h8)
    (cut4_9_7_us r 4 h9)
    (cut9_8_z_up r 4 9 h12)
    (cut9_10_z_up r 4 8)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h11)

theorem seed29481 (r : Model) : Yes (asgn r) (seeds 29481) :=
  moveClause r 29481 (sparseMask 0x1f01bd022303310991099d09e109e30ab3309f30a130a530a731f331f532273229) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6720 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  fiveTestAdj r.q 9 0 1 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)
    (cut0_9_z_10s r 9 h8)
    (cut0_1_9_us r 0 h12)
    (cut0_2_9_us r 1 h11)
    (cut0_10_9_us r 2 h7)
    (cut1_9_z_10s r 0 h6)
    (cut1_0_z_9s r 0 h10)
    (cut1_2_z_us r 0 1 h15)
    (cut1_10_z_us r 0 2 h14)
    (cut2_9_z_10s r 1 h5)
    (cut2_0_z_9s r 1 h9)
    (cut2_1_z_us r 1 0 h16)
    (cut2_10_z_us r 1 2 h13)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)

theorem seed29482 (r : Model) : Yes (asgn r) (seeds 29482) :=
  moveClause r 29482 (sparseMask 0x1f01bd0245043f099109a909e109f90b15309f30a330a530a931f331f5322732ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTestAdj r.q 9 0 1 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut0_9_z_10s r 9 h8)
    (cut0_1_9_us r 0 h12)
    (cut0_3_9_us r 1 h11)
    (cut0_10_9_us r 3 h7)
    (cut1_9_z_10s r 0 h6)
    (cut1_0_z_9s r 0 h10)
    (cut1_3_z_us r 0 1 h15)
    (cut1_10_z_us r 0 3 h14)
    (cut3_9_z_10s r 1 h5)
    (cut3_0_z_9s r 1 h9)
    (cut3_1_z_us r 1 0 h16)
    (cut3_10_z_us r 1 3 h13)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)

theorem seed29483 (r : Model) : Yes (asgn r) (seeds 29483) :=
  moveClause r 29483 (sparseMask 0x1f01bd02670547099109b509e10a0d0b75309f30a530c730c931f331f532273301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  fiveTestAdj r.q 9 0 1 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10s r 9 h8)
    (cut0_1_9_us r 0 h12)
    (cut0_4_9_us r 1 h10)
    (cut0_10_9_us r 4 h7)
    (cut1_9_z_10s r 0 h6)
    (cut1_0_z_9s r 0 h11)
    (cut1_4_z_us r 0 1 h15)
    (cut1_10_z_us r 0 4 h14)
    (cut4_9_z_10s r 1 h5)
    (cut4_0_z_9s r 1 h9)
    (cut4_1_z_us r 1 0 h16)
    (cut4_10_z_us r 1 4 h13)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)

theorem seed29484 (r : Model) : Yes (asgn r) (seeds 29484) :=
  moveClause r 29484 (sparseMask 0x1f01bd0281063d097109bf09e10a1d309f30a530fd3105310b31f332273399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6577 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  fiveTestAdj r.q 9 0 1 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10s r 9 h8)
    (cut0_1_9_us r 0 h13)
    (cut0_5_9_us r 1 h11)
    (cut0_10_9_5s r h6)
    (cut1_9_z_10s r 0 h7)
    (cut1_0_z_9s r 0 h12)
    (cut1_5_z_us r 0 1 h15)
    (cut1_10_z_5s r 0 h9)
    (cut5_9_z_10s r 1 h5)
    (cut5_0_z_9s r 1 h10)
    (cut5_1_z_us r 1 0 h16)
    (cut5_10_z_us r 1 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_1_z_up r 5 0)
    (cut10_5_z_up r 5 1)

theorem seed29485 (r : Model) : Yes (asgn r) (seeds 29485) :=
  moveClause r 29485 (sparseMask 0x1f01bd02990719097509c709e10a2b309f30a5313d3145314b31f33227340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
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
  fiveTestAdj r.q 9 0 1 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h8)
    (cut0_1_9_us r 0 h13)
    (cut0_6_9_us r 1 h11)
    (cut0_10_9_6s r h6)
    (cut1_9_z_10s r 0 h7)
    (cut1_0_z_9s r 0 h12)
    (cut1_6_z_us r 0 1 h15)
    (cut1_10_z_6s r 0 h9)
    (cut6_9_z_10s r 1 h5)
    (cut6_0_z_9s r 1 h10)
    (cut6_1_z_us r 1 0 h16)
    (cut6_10_z_us r 1 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_1_z_up r 6 0)
    (cut10_6_z_up r 6 1)

theorem seed29486 (r : Model) : Yes (asgn r) (seeds 29486) :=
  moveClause r 29486 (sparseMask 0x1f01bd02af07df0966097909cd09e10a37309f30a5317b3183318931f332273459) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAdj r.q 9 0 1 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)
    (cut0_9_z_10s r 9 h7)
    (cut0_1_9_us r 0 h12)
    (cut0_7_9_us r 1 h10)
    (cut0_10_9_7s r h5)
    (cut1_9_z_10s r 0 h6)
    (cut1_0_z_9s r 0 h11)
    (cut1_7_z_us r 0 1 h14)
    (cut1_10_z_7s r 0 h8)
    (cut7_9_z_10p r 1 h16)
    (cut7_0_z_9s r 1 h9)
    (cut7_1_z_us r 1 0 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_0_z_up r 7 9)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)

theorem seed29487 (r : Model) : Yes (asgn r) (seeds 29487) :=
  moveClause r 29487 (sparseMask 0x1f01bd022303310991099d0a4d0a5d0a5f309f30a130a530a731f331f532273229) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6720 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  fiveTestAdj r.q 9 0 2 1 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut0_9_z_10s r 9 h8)
    (cut0_2_9_us r 0 h11)
    (cut0_1_9_us r 2 h12)
    (cut0_10_9_us r 1 h7)
    (cut2_9_z_10s r 0 h5)
    (cut2_0_z_9s r 0 h9)
    (cut2_1_z_us r 0 2 h16)
    (cut2_10_z_us r 0 1 h13)
    (cut1_9_z_10s r 2 h6)
    (cut1_0_z_9s r 2 h10)
    (cut1_2_z_us r 2 0 h15)
    (cut1_10_z_us r 2 1 h14)
    (cut10_9_z_up r 1 10)
    (cut10_0_z_up r 1 9)
    (cut10_2_z_up r 1 0)
    (cut10_1_z_up r 1 2)

theorem seed29488 (r : Model) : Yes (asgn r) (seeds 29488) :=
  moveClause r 29488 (sparseMask 0x1f01bd0353045b099d09a90a5d0a6d0b1530a130a330a730a931f331f5322932ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTestAdj r.q 9 0 2 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut0_9_z_10s r 9 h8)
    (cut0_2_9_us r 0 h12)
    (cut0_3_9_us r 2 h11)
    (cut0_10_9_us r 3 h7)
    (cut2_9_z_10s r 0 h6)
    (cut2_0_z_9s r 0 h10)
    (cut2_3_z_us r 0 2 h15)
    (cut2_10_z_us r 0 3 h14)
    (cut3_9_z_10s r 2 h5)
    (cut3_0_z_9s r 2 h9)
    (cut3_2_z_us r 2 0 h16)
    (cut3_10_z_us r 2 3 h13)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)

theorem seed29489 (r : Model) : Yes (asgn r) (seeds 29489) :=
  moveClause r 29489 (sparseMask 0x1f01bd03750563099d09b50a5d0a7d0b7530a130a730c730c931f331f532293301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTestAdj r.q 9 0 2 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10s r 9 h8)
    (cut0_2_9_us r 0 h12)
    (cut0_4_9_us r 2 h10)
    (cut0_10_9_us r 4 h7)
    (cut2_9_z_10s r 0 h6)
    (cut2_0_z_9s r 0 h11)
    (cut2_4_z_us r 0 2 h15)
    (cut2_10_z_us r 0 4 h14)
    (cut4_9_z_10s r 2 h5)
    (cut4_0_z_9s r 2 h9)
    (cut4_2_z_us r 2 0 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)

theorem seed29490 (r : Model) : Yes (asgn r) (seeds 29490) :=
  moveClause r 29490 (sparseMask 0x1f01bd038f0655097109bf0a5d0a8b30a130a730fd3105310d31f332293399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTestAdj r.q 9 0 2 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10s r 9 h8)
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h11)
    (cut0_10_9_5s r h6)
    (cut2_9_z_10s r 0 h7)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h15)
    (cut2_10_z_5s r 0 h9)
    (cut5_9_z_10s r 2 h5)
    (cut5_0_z_9s r 2 h10)
    (cut5_2_z_us r 2 0 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_2_z_up r 5 0)
    (cut10_5_z_up r 5 2)

theorem seed29491 (r : Model) : Yes (asgn r) (seeds 29491) :=
  moveClause r 29491 (sparseMask 0x1f01bd03a7072f097509c70a5d0a9730a130a7313d3145314d31f33229340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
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
  fiveTestAdj r.q 9 0 2 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h8)
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h11)
    (cut0_10_9_6s r h6)
    (cut2_9_z_10s r 0 h7)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h15)
    (cut2_10_z_6s r 0 h9)
    (cut6_9_z_10s r 2 h5)
    (cut6_0_z_9s r 2 h10)
    (cut6_2_z_us r 2 0 h16)
    (cut6_10_z_us r 2 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)

theorem seed29492 (r : Model) : Yes (asgn r) (seeds 29492) :=
  moveClause r 29492 (sparseMask 0x1f01aa01bd03d108a1097d09d00a5d0aa930a130a731b731c531f332293489) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 9 0 2 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_2_10_up r 0)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10s r 9 h7)
    (cut0_2_9_us r 0 h11)
    (cut0_8_9_us r 2 h9)
    (cut0_10_9_8s r h5)
    (cut2_9_z_10s r 0 h6)
    (cut2_0_z_9s r 0 h10)
    (cut2_8_z_us r 0 2 h12)
    (cut2_10_z_8s r 0 h8)
    (cut8_9_z_10p r 2)
    (cut8_0_z_9p r 2 h14)
    (cut8_2_z_us r 2 0 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_2_z_up r 8 0)
    (cut10_8_z_up r 8 2)

theorem seed29493 (r : Model) : Yes (asgn r) (seeds 29493) :=
  moveClause r 29493 (sparseMask 0x1f01bd0353045b099d09a90ab30ac10ad130a130a330a730a931f331f5322932ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAdj r.q 9 0 3 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut0_9_z_10s r 9 h8)
    (cut0_3_9_us r 0 h11)
    (cut0_2_9_us r 3 h12)
    (cut0_10_9_us r 2 h7)
    (cut3_9_z_10s r 0 h5)
    (cut3_0_z_9s r 0 h9)
    (cut3_2_z_us r 0 3 h16)
    (cut3_10_z_us r 0 2 h13)
    (cut2_9_z_10s r 3 h6)
    (cut2_0_z_9s r 3 h10)
    (cut2_3_z_us r 3 0 h15)
    (cut2_10_z_us r 3 2 h14)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)

theorem seed29494 (r : Model) : Yes (asgn r) (seeds 29494) :=
  moveClause r 29494 (sparseMask 0x1f01bd0497066d097109bf0ac10aed30a330a930fd310531f3323b32ad3399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTestAdj r.q 9 0 3 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10s r 9 h9)
    (cut0_3_9_us r 0 h13)
    (cut0_5_9_us r 3 h11)
    (cut0_10_9_5s r h6)
    (cut3_9_z_10s r 0 h7)
    (cut3_0_z_9s r 0 h12)
    (cut3_5_z_us r 0 3 h15)
    (cut3_10_z_5s r 0 h8)
    (cut5_9_z_10s r 3 h5)
    (cut5_0_z_9s r 3 h10)
    (cut5_3_z_us r 3 0 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_3_z_up r 5 0)
    (cut10_5_z_up r 5 3)

theorem seed29495 (r : Model) : Yes (asgn r) (seeds 29495) :=
  moveClause r 29495 (sparseMask 0x1f01bd04af0745097509c70ac10af930a330a9313d314531f3324f32ad340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6739 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTestAdj r.q 9 0 3 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h9)
    (cut0_3_9_us r 0 h13)
    (cut0_6_9_us r 3 h11)
    (cut0_10_9_6s r h6)
    (cut3_9_z_10s r 0 h7)
    (cut3_0_z_9s r 0 h12)
    (cut3_6_z_us r 0 3 h15)
    (cut3_10_z_6s r 0 h8)
    (cut6_9_z_10s r 3 h5)
    (cut6_0_z_9s r 3 h10)
    (cut6_3_z_us r 3 0 h16)
    (cut6_10_z_us r 3 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_3_z_up r 6 0)
    (cut10_6_z_up r 6 3)

theorem seed29496 (r : Model) : Yes (asgn r) (seeds 29496) :=
  moveClause r 29496 (sparseMask 0x1f01bd04c508070966097909cd0ac10b0330a330a9317b318331f3326532ad3459) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 3 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)
    (cut0_9_z_10s r 9 h8)
    (cut0_3_9_us r 0 h12)
    (cut0_7_9_us r 3 h10)
    (cut0_10_9_7s r h5)
    (cut3_9_z_10s r 0 h6)
    (cut3_0_z_9s r 0 h11)
    (cut3_7_z_us r 0 3 h14)
    (cut3_10_z_7s r 0 h7)
    (cut7_9_z_10p r 3 h16)
    (cut7_0_z_9s r 3 h9)
    (cut7_3_z_us r 3 0 h15)
    (cut7_10_z_us r 3 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_0_z_up r 7 9)
    (cut10_3_z_up r 7 0)
    (cut10_7_z_up r 7 3)

theorem seed29497 (r : Model) : Yes (asgn r) (seeds 29497) :=
  moveClause r 29497 (sparseMask 0x1f01aa01bd04d908b3097d09d00ac10b0b30a330a931b731f3327d32ad3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 3 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_3_10_up r 0)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10s r 9 h8)
    (cut0_3_9_us r 0 h11)
    (cut0_8_9_us r 3 h9)
    (cut0_10_9_8s r h5)
    (cut3_9_z_10s r 0 h6)
    (cut3_0_z_9s r 0 h10)
    (cut3_8_z_us r 0 3 h12)
    (cut3_10_z_8s r 0 h7)
    (cut8_9_z_10p r 3)
    (cut8_0_z_9p r 3 h14)
    (cut8_3_z_us r 3 0 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_3_z_up r 8 0)
    (cut10_8_z_up r 8 3)

theorem seed29498 (r : Model) : Yes (asgn r) (seeds 29498) :=
  moveClause r 29498 (sparseMask 0x1f01bd05990685097109bf0b230b4d30c730c930fd310531f332b733013399339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6905 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6791 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAdj r.q 9 0 4 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_5_10_up r 4)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10s r 9 h9)
    (cut0_4_9_us r 0 h13)
    (cut0_5_9_us r 4 h11)
    (cut0_10_9_5s r h6)
    (cut4_9_z_10s r 0 h7)
    (cut4_0_z_9s r 0 h12)
    (cut4_5_z_us r 0 4 h15)
    (cut4_10_z_5s r 0 h8)
    (cut5_9_z_10s r 4 h5)
    (cut5_0_z_9s r 4 h10)
    (cut5_4_z_us r 4 0 h16)
    (cut5_10_z_us r 4 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_4_z_up r 5 0)
    (cut10_5_z_up r 5 4)

theorem seed29499 (r : Model) : Yes (asgn r) (seeds 29499) :=
  moveClause r 29499 (sparseMask 0x1f01bd05b1075b097509c70b230b5930c730c9313d314531f332c33301340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAdj r.q 9 0 4 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h9)
    (cut0_4_9_us r 0 h13)
    (cut0_6_9_us r 4 h11)
    (cut0_10_9_6s r h6)
    (cut4_9_z_10s r 0 h7)
    (cut4_0_z_9s r 0 h12)
    (cut4_6_z_us r 0 4 h15)
    (cut4_10_z_6s r 0 h8)
    (cut6_9_z_10s r 4 h5)
    (cut6_0_z_9s r 4 h10)
    (cut6_4_z_us r 4 0 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)

theorem seed29500 (r : Model) : Yes (asgn r) (seeds 29500) :=
  moveClause r 29500 (sparseMask 0x1f01bd05c7081b0966097909cd0b230b6330c730c9317b318331f332d133013459) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 4 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut0_9_z_10s r 9 h8)
    (cut0_4_9_us r 0 h12)
    (cut0_7_9_us r 4 h10)
    (cut0_10_9_7s r h5)
    (cut4_9_z_10s r 0 h6)
    (cut4_0_z_9s r 0 h11)
    (cut4_7_z_us r 0 4 h14)
    (cut4_10_z_7s r 0 h7)
    (cut7_9_z_10p r 4 h16)
    (cut7_0_z_9s r 4 h9)
    (cut7_4_z_us r 4 0 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_0_z_up r 7 9)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)

theorem seed29501 (r : Model) : Yes (asgn r) (seeds 29501) :=
  moveClause r 29501 (sparseMask 0x1f01aa01bd05db08c5097d09d00b230b6b30c730c931b731f332e133013489) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 4 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_4_10_up r 0)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10s r 9 h8)
    (cut0_4_9_us r 0 h11)
    (cut0_8_9_us r 4 h9)
    (cut0_10_9_8s r h5)
    (cut4_9_z_10s r 0 h6)
    (cut4_0_z_9s r 0 h10)
    (cut4_8_z_us r 0 4 h12)
    (cut4_10_z_8s r 0 h7)
    (cut8_9_z_10p r 4)
    (cut8_0_z_9p r 4 h14)
    (cut8_4_z_us r 4 0 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)

theorem seed29502 (r : Model) : Yes (asgn r) (seeds 29502) :=
  moveClause r 29502 (sparseMask 0x1f01bd01df0281063d09bf0a4d0b8130fd3105310b31f331f5339b34af34b13541) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7116 r) rfl
  let h6 := neg h (eq7044 r) rfl
  let h7 := neg h (eq7043 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  fiveTestAdj r.q 9 0 5 1 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_1_10_up r 5)
    (cut9_10_z_up r 10 1)
    (cut0_9_z_10s r 9 h10)
    (cut0_5_9_us r 0 h13)
    (cut0_1_9_5s r h7)
    (cut0_10_9_us r 1 h9)
    (cut5_9_z_10s r 0 h8)
    (cut5_0_z_9s r 0 h12)
    (cut5_1_z_us r 0 5 h16)
    (cut5_10_z_us r 0 1 h14)
    (cut1_9_5_10s r h5)
    (cut1_0_5_9s r h6)
    (cut1_5_z_us r 5 0 h15)
    (cut1_10_5_us r 1 h11)
    (cut10_9_z_up r 1 10)
    (cut10_0_z_up r 1 9)
    (cut10_5_z_up r 1 0)
    (cut10_1_z_up r 1 5)

theorem seed29503 (r : Model) : Yes (asgn r) (seeds 29503) :=
  moveClause r 29503 (sparseMask 0x1f01bd05090599068509bf0b750b8130fd310531f331f532b733373339339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6856 r) rfl
  let h8 := neg h (eq6855 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAdj r.q 9 0 5 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10s r 9 h11)
    (cut0_5_9_us r 0 h13)
    (cut0_4_9_5s r h8)
    (cut0_10_9_us r 4 h10)
    (cut5_9_z_10s r 0 h6)
    (cut5_0_z_9s r 0 h12)
    (cut5_4_z_us r 0 5 h16)
    (cut5_10_z_us r 0 4 h14)
    (cut4_9_5_10s r h5)
    (cut4_0_5_9s r h7)
    (cut4_5_z_us r 5 0 h15)
    (cut4_10_5_us r 4 h9)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_5_z_up r 4 0)
    (cut10_4_z_up r 4 5)

theorem seed29504 (r : Model) : Yes (asgn r) (seeds 29504) :=
  moveClause r 29504 (sparseMask 0x1f01bd069b06e7076f097509c70b8130fd3105314531f33347334d339b340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6863 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAdj r.q 9 0 5 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h10)
    (cut0_5_9_us r 0 h13)
    (cut0_6_9_5s r h9)
    (cut0_10_9_6s r h6)
    (cut5_9_z_10s r 0 h7)
    (cut5_0_z_9s r 0 h12)
    (cut5_6_z_us r 0 5 h15)
    (cut5_10_z_6s r 0 h8)
    (cut6_9_z_10s r 5 h5)
    (cut6_0_z_9s r 5 h11)
    (cut6_5_z_us r 5 0 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)

theorem seed29505 (r : Model) : Yes (asgn r) (seeds 29505) :=
  moveClause r 29505 (sparseMask 0x1f01bd050f05b1075b09c70b750bc7313d314531f331f532c333c533c7341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAdj r.q 9 0 6 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10s r 9 h11)
    (cut0_6_9_us r 0 h13)
    (cut0_4_9_6s r h8)
    (cut0_10_9_us r 4 h10)
    (cut6_9_z_10s r 0 h6)
    (cut6_0_z_9s r 0 h12)
    (cut6_4_z_us r 0 6 h16)
    (cut6_10_z_us r 0 4 h14)
    (cut4_9_6_10s r h5)
    (cut4_0_6_9s r h7)
    (cut4_6_z_us r 6 0 h15)
    (cut4_10_6_us r 4 h9)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_6_z_up r 4 0)
    (cut10_4_z_up r 4 6)

theorem seed29506 (r : Model) : Yes (asgn r) (seeds 29506) :=
  moveClause r 29506 (sparseMask 0x1f01bd0609069b076f097109c70bc7313d314531f3334d339933d533d73411370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6904 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAdj r.q 9 0 6 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut0_9_z_10s r 9 h11)
    (cut0_6_9_us r 0 h13)
    (cut0_5_9_6s r h8)
    (cut0_10_9_5s r h9)
    (cut6_9_z_10s r 0 h6)
    (cut6_0_z_9s r 0 h12)
    (cut6_5_z_us r 0 6 h16)
    (cut6_10_z_us r 0 5 h14)
    (cut5_9_6_10s r h5)
    (cut5_0_6_9s r h7)
    (cut5_6_z_us r 6 0 h15)
    (cut5_10_6_us r 5 h10)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)

theorem seed29507 (r : Model) : Yes (asgn r) (seeds 29507) :=
  moveClause r 29507 (sparseMask 0x1f01bd078107b5083d0966097909cd0bc7313d3145318331f333e133e734113459) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 6 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_7_10_up r 6)
    (cut9_10_z_up r 10 7)
    (cut0_9_z_10s r 9 h9)
    (cut0_6_9_us r 0 h12)
    (cut0_7_9_6s r h8)
    (cut0_10_9_7s r h5)
    (cut6_9_z_10s r 0 h6)
    (cut6_0_z_9s r 0 h11)
    (cut6_7_z_us r 0 6 h14)
    (cut6_10_z_7s r 0 h7)
    (cut7_9_z_10p r 6 h16)
    (cut7_0_z_9s r 6 h10)
    (cut7_6_z_us r 6 0 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_0_z_up r 7 9)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)

theorem seed29508 (r : Model) : Yes (asgn r) (seeds 29508) :=
  moveClause r 29508 (sparseMask 0x1f01aa01bd0791086908e3097d09d00bc7313d314531f333ef33f534113489) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6947 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 6 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10s r 9 h9)
    (cut0_6_9_us r 0 h11)
    (cut0_8_9_6s r h8)
    (cut0_10_9_8s r h5)
    (cut6_9_z_10s r 0 h6)
    (cut6_0_z_9s r 0 h10)
    (cut6_8_z_us r 0 6 h12)
    (cut6_10_z_8s r 0 h7)
    (cut8_9_z_10p r 6)
    (cut8_0_z_9p r 6 h14)
    (cut8_6_z_us r 6 0 h13)
    (cut8_10_z_up r 6 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)

theorem seed29509 (r : Model) : Yes (asgn r) (seeds 29509) :=
  moveClause r 29509 (sparseMask 0x1f01bd01eb02af07df096609cd0a4d0c0b317b3183318931f331f534cb34cd3755) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7058 r) rfl
  let h7 := neg h (eq7057 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 7 1 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut0_9_z_10s r 9 h9)
    (cut0_7_9_us r 0 h12)
    (cut0_1_9_7s r h7)
    (cut0_10_9_us r 1 h8)
    (cut7_9_z_10p r 0 h16)
    (cut7_0_z_9s r 0 h11)
    (cut7_1_z_us r 0 7 h15)
    (cut7_10_z_us r 0 1 h13)
    (cut1_9_7_10s r h5)
    (cut1_0_7_9s r h6)
    (cut1_7_z_us r 7 0 h14)
    (cut1_10_7_us r 1 h10)
    (cut10_9_z_up r 1 10)
    (cut10_0_z_up r 1 9)
    (cut10_7_z_up r 1 0)
    (cut10_1_z_up r 1 7)

theorem seed29510 (r : Model) : Yes (asgn r) (seeds 29510) :=
  moveClause r 29510 (sparseMask 0x1f01bd040d04c50807096609cd0b150c0b317b318331f331f532653423342537c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6974 r) rfl
  let h7 := neg h (eq6973 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 7 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut0_9_z_10s r 9 h10)
    (cut0_7_9_us r 0 h12)
    (cut0_3_9_7s r h7)
    (cut0_10_9_us r 3 h9)
    (cut7_9_z_10p r 0 h16)
    (cut7_0_z_9s r 0 h11)
    (cut7_3_z_us r 0 7 h15)
    (cut7_10_z_us r 0 3 h13)
    (cut3_9_7_10s r h5)
    (cut3_0_7_9s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut3_10_7_us r 3 h8)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_7_z_up r 3 0)
    (cut10_3_z_up r 3 7)

theorem seed29511 (r : Model) : Yes (asgn r) (seeds 29511) :=
  moveClause r 29511 (sparseMask 0x1f01bd051505c7081b096609cd0b750c0b317b318331f331f532d1342f343137e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 0 7 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)
    (cut0_9_z_10s r 9 h10)
    (cut0_7_9_us r 0 h12)
    (cut0_4_9_7s r h7)
    (cut0_10_9_us r 4 h9)
    (cut7_9_z_10p r 0 h16)
    (cut7_0_z_9s r 0 h11)
    (cut7_4_z_us r 0 7 h15)
    (cut7_10_z_us r 0 4 h13)
    (cut4_9_7_10s r h5)
    (cut4_0_7_9s r h6)
    (cut4_7_z_us r 7 0 h14)
    (cut4_10_7_us r 4 h8)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)

theorem seed29512 (r : Model) : Yes (asgn r) (seeds 29512) :=
  moveClause r 29512 (sparseMask 0x1f01aa01bd084b086d08ef0966097d09cc09d00c0b317b318331f3344f3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6995 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq214 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 7 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)
    (cut0_9_z_10s r 9 h7)
    (cut0_7_9_us r 0 h9)
    (cut0_8_9_7s r h6)
    (cut0_10_9_8s r h5)
    (cut7_9_z_10p r 0 h13)
    (cut7_0_z_9s r 0 h8)
    (cut7_8_z_us r 0 7 h10)
    (cut7_10_z_8p r 0 h14)
    (cut8_9_z_10p r 7)
    (cut8_0_z_9p r 7 h12)
    (cut8_7_z_us r 7 0 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_0_z_up r 8 9)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)

theorem seed29513 (r : Model) : Yes (asgn r) (seeds 29513) :=
  moveClause r 29513 (sparseMask 0x1f01aa01bd030503d108a109d00ab30c4d31b731c531f331f5345b345d3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7002 r) rfl
  let h7 := neg h (eq7001 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 8 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut0_9_z_10s r 9 h9)
    (cut0_8_9_us r 0 h11)
    (cut0_2_9_8s r h7)
    (cut0_10_9_us r 2 h8)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h14)
    (cut8_2_z_us r 0 8 h13)
    (cut8_10_z_up r 0 2 h15)
    (cut2_9_8_10s r h5)
    (cut2_0_8_9s r h6)
    (cut2_8_z_us r 8 0 h12)
    (cut2_10_8_us r 2 h10)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_8_z_up r 2 0)
    (cut10_2_z_up r 2 8)

theorem seed29514 (r : Model) : Yes (asgn r) (seeds 29514) :=
  moveClause r 29514 (sparseMask 0x1f01aa01bd06f3079108e3095c097509d00c4d31b731f333f5340f347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6963 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 0 8 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)
    (cut0_9_z_10s r 9 h9)
    (cut0_8_9_us r 0 h10)
    (cut0_6_9_8s r h6)
    (cut0_10_9_6s r h7)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h13)
    (cut8_6_z_us r 0 8 h12)
    (cut8_10_z_up r 0 6 h15)
    (cut6_9_8_10p r h14)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_9_z_up r 6 10)
    (cut10_0_z_up r 6 9)
    (cut10_8_z_up r 6 0)
    (cut10_6_z_up r 6 8)

theorem seed29515 (r : Model) : Yes (asgn r) (seeds 29515) :=
  moveClause r 29515 (sparseMask 0x5500a301bd03150985099d0a4f0a5d0ab3309f30a531f331f732273229327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  fiveTestAdj r.q 9 1 0 2 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_2_10_up r 0)
    (cut9_10_z_up r 10 2)
    (cut1_9_z_10s r 9 h8)
    (cut1_0_9_us r 1 h11)
    (cut1_2_9_us r 0 h6)
    (cut1_10_9_us r 2 h9)
    (cut0_9_z_10s r 1 h10)
    (cut0_1_z_9s r 1 h12)
    (cut0_2_z_us r 1 0 h15)
    (cut0_10_z_us r 1 2 h14)
    (cut2_9_z_10s r 0 h7)
    (cut2_1_z_9s r 0 h5)
    (cut2_0_z_us r 0 1 h16)
    (cut2_10_z_us r 0 2 h13)
    (cut10_9_z_up r 2 10)
    (cut10_1_z_up r 2 9)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)

theorem seed29516 (r : Model) : Yes (asgn r) (seeds 29516) :=
  moveClause r 29516 (sparseMask 0x55011701bd052b098509b50a4f0b230b75309f30a531cf31d331f331f732273301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  fiveTestAdj r.q 9 1 0 4 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut1_9_z_10s r 9 h6)
    (cut1_0_9_us r 1 h11)
    (cut1_4_9_us r 0 h10)
    (cut1_10_9_us r 4 h7)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h12)
    (cut0_4_z_us r 1 0 h15)
    (cut0_10_z_us r 1 4 h14)
    (cut4_9_z_10s r 0 h5)
    (cut4_1_z_9s r 0 h9)
    (cut4_0_z_us r 0 1 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)

theorem seed29517 (r : Model) : Yes (asgn r) (seeds 29517) :=
  moveClause r 29517 (sparseMask 0x55014501bd0625097109bf0a4f0b81309f30a5310931d731db31f33227339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7106 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  fiveTestAdj r.q 9 1 0 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut1_9_z_10s r 9 h7)
    (cut1_0_9_us r 1 h12)
    (cut1_5_9_us r 0 h10)
    (cut1_10_9_5s r h5)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h13)
    (cut0_5_z_us r 1 0 h15)
    (cut0_10_z_5s r 1 h11)
    (cut5_9_z_10s r 0 h6)
    (cut5_1_z_9s r 0 h9)
    (cut5_0_z_us r 0 1 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)

theorem seed29518 (r : Model) : Yes (asgn r) (seeds 29518) :=
  moveClause r 29518 (sparseMask 0x55016d01bd0703097509c70a4f0bc7309f30a5314931df31e331f3322734113637) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7239 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTestAdj r.q 9 1 0 6 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h7)
    (cut1_0_9_us r 1 h12)
    (cut1_6_9_us r 0 h10)
    (cut1_10_9_6s r h5)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h13)
    (cut0_6_z_us r 1 0 h15)
    (cut0_10_z_6s r 1 h11)
    (cut6_9_z_10s r 0 h6)
    (cut6_1_z_9s r 0 h9)
    (cut6_0_z_us r 0 1 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)

theorem seed29519 (r : Model) : Yes (asgn r) (seeds 29519) :=
  moveClause r 29519 (sparseMask 0x55018f01bd07cb0966097909cd0a4f0c0b309f30a5318731e731eb31f33227373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7370 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 1 0 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut1_9_z_10s r 9 h6)
    (cut1_0_9_us r 1 h11)
    (cut1_7_9_us r 0 h9)
    (cut1_10_9_7s r h5)
    (cut0_9_z_10s r 1 h7)
    (cut0_1_z_9s r 1 h12)
    (cut0_7_z_us r 1 0 h14)
    (cut0_10_z_7s r 1 h10)
    (cut7_9_z_10p r 0 h16)
    (cut7_1_z_9s r 0 h8)
    (cut7_0_z_us r 0 1 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_1_z_up r 7 9)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)

theorem seed29520 (r : Model) : Yes (asgn r) (seeds 29520) :=
  moveClause r 29520 (sparseMask 0x5501ab01bd02c2087d097d09d00a4f0c4d309f30a531c131ef31f332273815) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 1 0 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10s r 9 h6)
    (cut1_0_9_us r 1 h10)
    (cut1_8_9_us r 0 h8)
    (cut1_10_9_8s r h5)
    (cut0_9_z_10s r 1 h7)
    (cut0_1_z_9s r 1 h11)
    (cut0_8_z_us r 1 0 h12)
    (cut0_10_z_8s r 1 h9)
    (cut8_9_z_10p r 0)
    (cut8_1_z_9p r 0 h14)
    (cut8_0_z_us r 0 1 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_0_z_up r 8 1)
    (cut10_8_z_up r 8 0)

theorem seed29521 (r : Model) : Yes (asgn r) (seeds 29521) :=
  moveClause r 29521 (sparseMask 0x5500a301bd03150985099d09d109e30ccb309f30a531f331f732273229327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  fiveTestAdj r.q 9 1 2 0 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut1_9_z_10s r 9 h8)
    (cut1_2_9_us r 1 h6)
    (cut1_0_9_us r 2 h11)
    (cut1_10_9_us r 0 h9)
    (cut2_9_z_10s r 1 h7)
    (cut2_1_z_9s r 1 h5)
    (cut2_0_z_us r 1 2 h16)
    (cut2_10_z_us r 1 0 h13)
    (cut0_9_z_10s r 2 h10)
    (cut0_1_z_9s r 2 h12)
    (cut0_2_z_us r 2 1 h15)
    (cut0_10_z_us r 2 0 h14)
    (cut10_9_z_up r 0 10)
    (cut10_1_z_up r 0 9)
    (cut10_2_z_up r 0 1)
    (cut10_0_z_up r 0 2)

theorem seed29522 (r : Model) : Yes (asgn r) (seeds 29522) :=
  moveClause r 29522 (sparseMask 0x5501bd03750563099d09b509e30a7d0b7531cf31d331f732273229327f32813301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTestAdj r.q 9 1 2 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut1_9_z_10s r 9 h9)
    (cut1_2_9_us r 1 h7)
    (cut1_4_9_us r 2 h12)
    (cut1_10_9_us r 4 h10)
    (cut2_9_z_10s r 1 h8)
    (cut2_1_z_9s r 1 h6)
    (cut2_4_z_us r 1 2 h15)
    (cut2_10_z_us r 1 4 h14)
    (cut4_9_z_10s r 2 h5)
    (cut4_1_z_9s r 2 h11)
    (cut4_2_z_us r 2 1 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)

theorem seed29523 (r : Model) : Yes (asgn r) (seeds 29523) :=
  moveClause r 29523 (sparseMask 0x5501bd038f0655097109bf09e30a8b310d31d731db32273229327f3281339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7106 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTestAdj r.q 9 1 2 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut1_9_z_10s r 9 h10)
    (cut1_2_9_us r 1 h8)
    (cut1_5_9_us r 2 h12)
    (cut1_10_9_5s r h5)
    (cut2_9_z_10s r 1 h9)
    (cut2_1_z_9s r 1 h7)
    (cut2_5_z_us r 1 2 h15)
    (cut2_10_z_5s r 1 h13)
    (cut5_9_z_10s r 2 h6)
    (cut5_1_z_9s r 2 h11)
    (cut5_2_z_us r 2 1 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)

theorem seed29524 (r : Model) : Yes (asgn r) (seeds 29524) :=
  moveClause r 29524 (sparseMask 0x5501bd03a7072f097509c709e30a97314d31df31e332273229327f328134113637) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7239 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAdj r.q 9 1 2 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h10)
    (cut1_2_9_us r 1 h8)
    (cut1_6_9_us r 2 h12)
    (cut1_10_9_6s r h5)
    (cut2_9_z_10s r 1 h9)
    (cut2_1_z_9s r 1 h7)
    (cut2_6_z_us r 1 2 h15)
    (cut2_10_z_6s r 1 h13)
    (cut6_9_z_10s r 2 h6)
    (cut6_1_z_9s r 2 h11)
    (cut6_2_z_us r 2 1 h16)
    (cut6_10_z_us r 2 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)

theorem seed29525 (r : Model) : Yes (asgn r) (seeds 29525) :=
  moveClause r 29525 (sparseMask 0x5500dd01bd0423098509a909e909f90ccb309f30a531c731cb31f331f7322732ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  fiveTestAdj r.q 9 1 3 0 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)
    (cut1_9_z_10s r 9 h6)
    (cut1_3_9_us r 1 h10)
    (cut1_0_9_us r 3 h11)
    (cut1_10_9_us r 0 h7)
    (cut3_9_z_10s r 1 h5)
    (cut3_1_z_9s r 1 h9)
    (cut3_0_z_us r 1 3 h16)
    (cut3_10_z_us r 1 0 h13)
    (cut0_9_z_10s r 3 h8)
    (cut0_1_z_9s r 3 h12)
    (cut0_3_z_us r 3 1 h15)
    (cut0_10_z_us r 3 0 h14)
    (cut10_9_z_up r 0 10)
    (cut10_1_z_up r 0 9)
    (cut10_3_z_up r 0 1)
    (cut10_0_z_up r 0 3)

theorem seed29526 (r : Model) : Yes (asgn r) (seeds 29526) :=
  moveClause r 29526 (sparseMask 0x5501bd047d057f09a909b509f90adf0b7531c731cb31cf31d331f7322732ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAdj r.q 9 1 3 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut1_9_z_10s r 9 h7)
    (cut1_3_9_us r 1 h12)
    (cut1_4_9_us r 3 h10)
    (cut1_10_9_us r 4 h8)
    (cut3_9_z_10s r 1 h6)
    (cut3_1_z_9s r 1 h11)
    (cut3_4_z_us r 1 3 h15)
    (cut3_10_z_us r 1 4 h14)
    (cut4_9_z_10s r 3 h5)
    (cut4_1_z_9s r 3 h9)
    (cut4_3_z_us r 3 1 h16)
    (cut4_10_z_us r 3 4 h13)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut10_3_z_up r 4 1)
    (cut10_4_z_up r 4 3)

theorem seed29527 (r : Model) : Yes (asgn r) (seeds 29527) :=
  moveClause r 29527 (sparseMask 0x5501bd0497066d097109bf09f90aed31c731cb31d731db3227323b32ad339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7106 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTestAdj r.q 9 1 3 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut1_9_z_10s r 9 h9)
    (cut1_3_9_us r 1 h13)
    (cut1_5_9_us r 3 h11)
    (cut1_10_9_5s r h5)
    (cut3_9_z_10s r 1 h7)
    (cut3_1_z_9s r 1 h12)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h8)
    (cut5_9_z_10s r 3 h6)
    (cut5_1_z_9s r 3 h10)
    (cut5_3_z_us r 3 1 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)

theorem seed29528 (r : Model) : Yes (asgn r) (seeds 29528) :=
  moveClause r 29528 (sparseMask 0x5501bd02c204d908b3097d09d009f90b0b31c731cb31ef3227327d32ad3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 1 3 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10s r 9 h8)
    (cut1_3_9_us r 1 h11)
    (cut1_8_9_us r 3 h9)
    (cut1_10_9_8s r h5)
    (cut3_9_z_10s r 1 h6)
    (cut3_1_z_9s r 1 h10)
    (cut3_8_z_us r 1 3 h12)
    (cut3_10_z_8s r 1 h7)
    (cut8_9_z_10p r 3)
    (cut8_1_z_9p r 3 h14)
    (cut8_3_z_us r 3 1 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)

theorem seed29529 (r : Model) : Yes (asgn r) (seeds 29529) :=
  moveClause r 29529 (sparseMask 0x5501bd03750563099d09b50a0d0ab30b3331cf31d331f732273229327f32813301) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTestAdj r.q 9 1 4 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut1_9_z_10s r 9 h9)
    (cut1_4_9_us r 1 h12)
    (cut1_2_9_us r 4 h7)
    (cut1_10_9_us r 2 h10)
    (cut4_9_z_10s r 1 h5)
    (cut4_1_z_9s r 1 h11)
    (cut4_2_z_us r 1 4 h16)
    (cut4_10_z_us r 1 2 h13)
    (cut2_9_z_10s r 4 h8)
    (cut2_1_z_9s r 4 h6)
    (cut2_4_z_us r 4 1 h15)
    (cut2_10_z_us r 4 2 h14)
    (cut10_9_z_up r 2 10)
    (cut10_1_z_up r 2 9)
    (cut10_4_z_up r 2 1)
    (cut10_2_z_up r 2 4)

theorem seed29530 (r : Model) : Yes (asgn r) (seeds 29530) :=
  moveClause r 29530 (sparseMask 0x5501bd05b1075b097509c70a0d0b5931cf31d331df31e3322732c3330134113637) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7239 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAdj r.q 9 1 4 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h9)
    (cut1_4_9_us r 1 h13)
    (cut1_6_9_us r 4 h11)
    (cut1_10_9_6s r h5)
    (cut4_9_z_10s r 1 h7)
    (cut4_1_z_9s r 1 h12)
    (cut4_6_z_us r 1 4 h15)
    (cut4_10_z_6s r 1 h8)
    (cut6_9_z_10s r 4 h6)
    (cut6_1_z_9s r 4 h10)
    (cut6_4_z_us r 4 1 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)

theorem seed29531 (r : Model) : Yes (asgn r) (seeds 29531) :=
  moveClause r 29531 (sparseMask 0x5501bd05c7081b0966097909cd0a0d0b6331cf31d331e731eb322732d13301373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAdj r.q 9 1 4 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut1_9_z_10s r 9 h8)
    (cut1_4_9_us r 1 h12)
    (cut1_7_9_us r 4 h10)
    (cut1_10_9_7s r h5)
    (cut4_9_z_10s r 1 h6)
    (cut4_1_z_9s r 1 h11)
    (cut4_7_z_us r 1 4 h14)
    (cut4_10_z_7s r 1 h7)
    (cut7_9_z_10p r 4 h16)
    (cut7_1_z_9s r 4 h9)
    (cut7_4_z_us r 4 1 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_1_z_up r 7 9)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)

theorem seed29532 (r : Model) : Yes (asgn r) (seeds 29532) :=
  moveClause r 29532 (sparseMask 0x5501bd02c205db08c5097d09d00a0d0b6b31cf31d331ef322732e133013815) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 9 1 4 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10s r 9 h8)
    (cut1_4_9_us r 1 h11)
    (cut1_8_9_us r 4 h9)
    (cut1_10_9_8s r h5)
    (cut4_9_z_10s r 1 h6)
    (cut4_1_z_9s r 1 h10)
    (cut4_8_z_us r 1 4 h12)
    (cut4_10_z_8s r 1 h7)
    (cut8_9_z_10p r 4)
    (cut8_1_z_9p r 4 h14)
    (cut8_4_z_us r 4 1 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)

theorem seed29533 (r : Model) : Yes (asgn r) (seeds 29533) :=
  moveClause r 29533 (sparseMask 0x5501bd04010497066d09bf0a1d0b1531d731db31f73227323b339b351f352135cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTestAdj r.q 9 1 5 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut1_9_z_10s r 9 h10)
    (cut1_5_9_us r 1 h13)
    (cut1_3_9_5s r h7)
    (cut1_10_9_us r 3 h11)
    (cut5_9_z_10s r 1 h8)
    (cut5_1_z_9s r 1 h12)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut3_9_5_10s r h5)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut3_10_5_us r 3 h9)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)

theorem seed29534 (r : Model) : Yes (asgn r) (seeds 29534) :=
  moveClause r 29534 (sparseMask 0x5501bd069b06e7076f097509c70a1d31d731db31e33227334d339b341135273637) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7239 r) rfl
  let h6 := neg h (eq7103 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAdj r.q 9 1 5 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h10)
    (cut1_5_9_us r 1 h13)
    (cut1_6_9_5s r h6)
    (cut1_10_9_6s r h5)
    (cut5_9_z_10s r 1 h8)
    (cut5_1_z_9s r 1 h12)
    (cut5_6_z_us r 1 5 h15)
    (cut5_10_z_6s r 1 h9)
    (cut6_9_z_10s r 5 h7)
    (cut6_1_z_9s r 5 h11)
    (cut6_5_z_us r 5 1 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)

theorem seed29535 (r : Model) : Yes (asgn r) (seeds 29535) :=
  moveClause r 29535 (sparseMask 0x5501bd02c206c1086508d5097d09d00a1d31d731db32273373339b352b3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 9 1 5 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10s r 9 h9)
    (cut1_5_9_us r 1 h11)
    (cut1_8_9_5s r h6)
    (cut1_10_9_8s r h5)
    (cut5_9_z_10s r 1 h7)
    (cut5_1_z_9s r 1 h10)
    (cut5_8_z_us r 1 5 h12)
    (cut5_10_z_8s r 1 h8)
    (cut8_9_z_10p r 5)
    (cut8_1_z_9p r 5 h14)
    (cut8_5_z_us r 5 1 h13)
    (cut8_10_z_up r 5 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)

theorem seed29536 (r : Model) : Yes (asgn r) (seeds 29536) :=
  moveClause r 29536 (sparseMask 0x3d0055016d01bd070309c70a2b0ccb314931df31e331f732273401341134bf34c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7052 r) rfl
  let h6 := neg h (eq7051 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6956 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTestAdj r.q 9 1 6 0 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)
    (cut1_9_z_10s r 9 h9)
    (cut1_6_9_us r 1 h12)
    (cut1_0_9_6s r h5)
    (cut1_10_9_us r 0 h10)
    (cut6_9_z_10s r 1 h7)
    (cut6_1_z_9s r 1 h11)
    (cut6_0_z_us r 1 6 h16)
    (cut6_10_z_us r 1 0 h14)
    (cut0_9_6_10s r h8)
    (cut0_1_6_9s r h6)
    (cut0_6_z_us r 6 1 h15)
    (cut0_10_6_us r 0 h13)
    (cut10_9_z_up r 0 10)
    (cut10_1_z_up r 0 9)
    (cut10_6_z_up r 0 1)
    (cut10_0_z_up r 0 6)

theorem seed29537 (r : Model) : Yes (asgn r) (seeds 29537) :=
  moveClause r 29537 (sparseMask 0x5501bd02f903a7072f09c70a2b0ab3314d31df31e331f732273411362336253695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7230 r) rfl
  let h7 := neg h (eq7229 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAdj r.q 9 1 6 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut1_9_z_10s r 9 h9)
    (cut1_6_9_us r 1 h12)
    (cut1_2_9_6s r h7)
    (cut1_10_9_us r 2 h10)
    (cut6_9_z_10s r 1 h8)
    (cut6_1_z_9s r 1 h11)
    (cut6_2_z_us r 1 6 h16)
    (cut6_10_z_us r 1 2 h14)
    (cut2_9_6_10s r h5)
    (cut2_1_6_9s r h6)
    (cut2_6_z_us r 6 1 h15)
    (cut2_10_6_us r 2 h13)
    (cut10_9_z_up r 2 10)
    (cut10_1_z_up r 2 9)
    (cut10_6_z_up r 2 1)
    (cut10_2_z_up r 2 6)

theorem seed29538 (r : Model) : Yes (asgn r) (seeds 29538) :=
  moveClause r 29538 (sparseMask 0x5501bd0609069b076f097109c70a2b31df31e33227334d3411352d362f3631370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7236 r) rfl
  let h7 := neg h (eq7235 r) rfl
  let h8 := neg h (eq7106 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAdj r.q 9 1 6 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut1_9_z_10s r 9 h11)
    (cut1_6_9_us r 1 h13)
    (cut1_5_9_6s r h7)
    (cut1_10_9_5s r h8)
    (cut6_9_z_10s r 1 h9)
    (cut6_1_z_9s r 1 h12)
    (cut6_5_z_us r 1 6 h16)
    (cut6_10_z_us r 1 5 h14)
    (cut5_9_6_10s r h5)
    (cut5_1_6_9s r h6)
    (cut5_6_z_us r 6 1 h15)
    (cut5_10_6_us r 5 h10)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)

theorem seed29539 (r : Model) : Yes (asgn r) (seeds 29539) :=
  moveClause r 29539 (sparseMask 0x5501bd06ed0781083d095e0966097509cd0a3731e731eb322733e7363737373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 1 7 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h9)
    (cut1_7_9_us r 1 h11)
    (cut1_6_9_7s r h6)
    (cut1_10_9_6s r h7)
    (cut7_9_z_10p r 1 h16)
    (cut7_1_z_9s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_10_z_us r 1 6 h12)
    (cut6_9_7_10p r h15)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_10_7_us r 6 h8)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)

theorem seed29540 (r : Model) : Yes (asgn r) (seeds 29540) :=
  moveClause r 29540 (sparseMask 0x5501bd02c2084b086d08ef0966097d09cc09d00a3731e731eb3227373b3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq7369 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq354 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 1 7 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)
    (cut1_9_z_10s r 9 h7)
    (cut1_7_9_us r 1 h9)
    (cut1_8_9_7s r h6)
    (cut1_10_9_8s r h5)
    (cut7_9_z_10p r 1 h13)
    (cut7_1_z_9s r 1 h8)
    (cut7_8_z_us r 1 7 h10)
    (cut7_10_z_8p r 1 h14)
    (cut8_9_z_10p r 7)
    (cut8_1_z_9p r 7 h12)
    (cut8_7_z_us r 7 1 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut10_7_z_up r 8 1)
    (cut10_8_z_up r 8 7)

theorem seed29541 (r : Model) : Yes (asgn r) (seeds 29541) :=
  moveClause r 29541 (sparseMask 0x5501bd02c206f3079108e3095c097509d00a4131ef322733f53637380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 1 8 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)
    (cut1_9_z_10s r 9 h9)
    (cut1_8_9_us r 1 h10)
    (cut1_6_9_8s r h6)
    (cut1_10_9_6s r h7)
    (cut8_9_z_10p r 1)
    (cut8_1_z_9p r 1 h13)
    (cut8_6_z_us r 1 8 h12)
    (cut8_10_z_up r 1 6 h15)
    (cut6_9_8_10p r h14)
    (cut6_1_8_9s r h5)
    (cut6_8_z_us r 8 1 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut10_8_z_up r 6 1)
    (cut10_6_z_up r 6 8)

theorem seed29542 (r : Model) : Yes (asgn r) (seeds 29542) :=
  moveClause r 29542 (sparseMask 0x5501bd02ae02c207bb084b08ef097909cc09d00a4131ef3227373d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq344 r) rfl
  let h12 := pos h (eq354 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 1 8 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)
    (cut1_9_z_10s r 9 h7)
    (cut1_8_9_us r 1 h8)
    (cut1_7_9_8s r h5)
    (cut1_10_9_7s r h6)
    (cut8_9_z_10p r 1)
    (cut8_1_z_9p r 1 h12)
    (cut8_7_z_us r 1 8 h10)
    (cut8_10_z_up r 1 7 h14)
    (cut7_9_8_10p r )
    (cut7_1_8_9p r h11)
    (cut7_8_z_us r 8 1 h9)
    (cut7_10_8_up r 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_1_z_up r 7 9)
    (cut10_8_z_up r 7 1)
    (cut10_7_z_up r 7 8)

theorem seed29543 (r : Model) : Yes (asgn r) (seeds 29543) :=
  moveClause r 29543 (sparseMask 0x9b014501bd0625097109bf09d10b8130a130a7310931d931dd31f33229339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  fiveTestAdj r.q 9 2 0 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut2_9_z_10s r 9 h7)
    (cut2_0_9_us r 2 h12)
    (cut2_5_9_us r 0 h10)
    (cut2_10_9_5s r h5)
    (cut0_9_z_10s r 2 h8)
    (cut0_2_z_9s r 2 h13)
    (cut0_5_z_us r 2 0 h15)
    (cut0_10_z_5s r 2 h11)
    (cut5_9_z_10s r 0 h6)
    (cut5_2_z_9s r 0 h9)
    (cut5_0_z_us r 0 2 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_2_z_up r 5 9)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)

theorem seed29544 (r : Model) : Yes (asgn r) (seeds 29544) :=
  moveClause r 29544 (sparseMask 0x9b018f01bd07cb0966097909cd09d10c0b30a130a7318731e931ed31f33229377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 2 0 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut2_9_z_10s r 9 h6)
    (cut2_0_9_us r 2 h11)
    (cut2_7_9_us r 0 h9)
    (cut2_10_9_7s r h5)
    (cut0_9_z_10s r 2 h7)
    (cut0_2_z_9s r 2 h12)
    (cut0_7_z_us r 2 0 h14)
    (cut0_10_z_7s r 2 h10)
    (cut7_9_z_10p r 0 h16)
    (cut7_2_z_9s r 0 h8)
    (cut7_0_z_us r 0 2 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_2_z_up r 7 9)
    (cut10_0_z_up r 7 2)
    (cut10_7_z_up r 7 0)

theorem seed29545 (r : Model) : Yes (asgn r) (seeds 29545) :=
  moveClause r 29545 (sparseMask 0x9b01bd02af07df0966097909cd0a370a5f318931e931ed32273229327f3281377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 2 1 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_1_10_up r 2)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)
    (cut2_9_z_10s r 9 h8)
    (cut2_1_9_us r 2 h6)
    (cut2_7_9_us r 1 h11)
    (cut2_10_9_7s r h5)
    (cut1_9_z_10s r 2 h9)
    (cut1_2_z_9s r 2 h7)
    (cut1_7_z_us r 2 1 h14)
    (cut1_10_z_7s r 2 h12)
    (cut7_9_z_10p r 1 h16)
    (cut7_2_z_9s r 1 h10)
    (cut7_1_z_us r 1 2 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_2_z_up r 7 9)
    (cut10_1_z_up r 7 2)
    (cut10_7_z_up r 7 1)

theorem seed29546 (r : Model) : Yes (asgn r) (seeds 29546) :=
  moveClause r 29546 (sparseMask 0x9b01bd02c303d0088f097d09d00a410a5f31c331f132273229327f32813841) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 2 1 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_1_10_up r 2)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)
    (cut2_9_z_10s r 9 h8)
    (cut2_1_9_us r 2 h6)
    (cut2_8_9_us r 1 h10)
    (cut2_10_9_8s r h5)
    (cut1_9_z_10s r 2 h9)
    (cut1_2_z_9s r 2 h7)
    (cut1_8_z_us r 2 1 h12)
    (cut1_10_z_8s r 2 h11)
    (cut8_9_z_10p r 1)
    (cut8_2_z_9p r 1 h14)
    (cut8_1_z_us r 1 2 h13)
    (cut8_10_z_up r 1 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_2_z_up r 8 9)
    (cut10_1_z_up r 8 2)
    (cut10_8_z_up r 8 1)

theorem seed29547 (r : Model) : Yes (asgn r) (seeds 29547) :=
  moveClause r 29547 (sparseMask 0x9b01bd0245043f099109a90a4d0a6d0ac331c931cd31f932273229327f328132ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTestAdj r.q 9 2 3 1 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut2_9_z_10s r 9 h8)
    (cut2_3_9_us r 2 h12)
    (cut2_1_9_us r 3 h6)
    (cut2_10_9_us r 1 h10)
    (cut3_9_z_10s r 2 h5)
    (cut3_2_z_9s r 2 h11)
    (cut3_1_z_us r 2 3 h16)
    (cut3_10_z_us r 2 1 h13)
    (cut1_9_z_10s r 3 h9)
    (cut1_2_z_9s r 3 h7)
    (cut1_3_z_us r 3 2 h15)
    (cut1_10_z_us r 3 1 h14)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_3_z_up r 1 2)
    (cut10_1_z_up r 1 3)

theorem seed29548 (r : Model) : Yes (asgn r) (seeds 29548) :=
  moveClause r 29548 (sparseMask 0x9b01bd05c7081b0966097909cd0a7d0b6331d131d531e931ed322932d13301377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 2 4 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut2_9_z_10s r 9 h8)
    (cut2_4_9_us r 2 h12)
    (cut2_7_9_us r 4 h10)
    (cut2_10_9_7s r h5)
    (cut4_9_z_10s r 2 h6)
    (cut4_2_z_9s r 2 h11)
    (cut4_7_z_us r 2 4 h14)
    (cut4_10_z_7s r 2 h7)
    (cut7_9_z_10p r 4 h16)
    (cut7_2_z_9s r 4 h9)
    (cut7_4_z_us r 4 2 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_2_z_up r 7 9)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)

theorem seed29549 (r : Model) : Yes (asgn r) (seeds 29549) :=
  moveClause r 29549 (sparseMask 0x9b01bd03d005db08c5097d09d00a7d0b6b31d131d531f1322932e133013841) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 2 4 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut2_9_z_10s r 9 h8)
    (cut2_4_9_us r 2 h11)
    (cut2_8_9_us r 4 h9)
    (cut2_10_9_8s r h5)
    (cut4_9_z_10s r 2 h6)
    (cut4_2_z_9s r 2 h10)
    (cut4_8_z_us r 2 4 h12)
    (cut4_10_z_8s r 2 h7)
    (cut8_9_z_10p r 4)
    (cut8_2_z_9p r 4 h14)
    (cut8_4_z_us r 4 2 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_2_z_up r 8 9)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)

theorem seed29550 (r : Model) : Yes (asgn r) (seeds 29550) :=
  moveClause r 29550 (sparseMask 0x9b01bd04010497066d09bf0a8b0b1531d931dd31f93229323b339b3573357535cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq7142 r) rfl
  let h7 := neg h (eq7141 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTestAdj r.q 9 2 5 3 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut2_9_z_10s r 9 h10)
    (cut2_5_9_us r 2 h13)
    (cut2_3_9_5s r h7)
    (cut2_10_9_us r 3 h11)
    (cut5_9_z_10s r 2 h8)
    (cut5_2_z_9s r 2 h12)
    (cut5_3_z_us r 2 5 h16)
    (cut5_10_z_us r 2 3 h14)
    (cut3_9_5_10s r h5)
    (cut3_2_5_9s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut3_10_5_us r 3 h9)
    (cut10_9_z_up r 3 10)
    (cut10_2_z_up r 3 9)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)

theorem seed29551 (r : Model) : Yes (asgn r) (seeds 29551) :=
  moveClause r 29551 (sparseMask 0x9b01bd01f102c303d0088f09d00a4d0aa931c331f131f9322937ff3801382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7468 r) rfl
  let h7 := neg h (eq7467 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 2 8 1 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut2_9_z_10s r 9 h8)
    (cut2_8_9_us r 2 h10)
    (cut2_1_9_8s r h6)
    (cut2_10_9_us r 1 h9)
    (cut8_9_z_10p r 2)
    (cut8_2_z_9p r 2 h14)
    (cut8_1_z_us r 2 8 h13)
    (cut8_10_z_up r 2 1 h15)
    (cut1_9_8_10s r h5)
    (cut1_2_8_9s r h7)
    (cut1_8_z_us r 8 2 h12)
    (cut1_10_8_us r 1 h11)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)

theorem seed29552 (r : Model) : Yes (asgn r) (seeds 29552) :=
  moveClause r 29552 (sparseMask 0x6900d501bd0201098509910a4f0ac30ccb30a330a931c731cb31f33227329532ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  fiveTestAdj r.q 9 3 1 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_3_10_up r 9)
    (cut9_1_10_up r 3)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)
    (cut3_9_z_10s r 9 h5)
    (cut3_1_9_us r 3 h9)
    (cut3_0_9_us r 1 h11)
    (cut3_10_9_us r 0 h6)
    (cut1_9_z_10s r 3 h7)
    (cut1_3_z_9s r 3 h10)
    (cut1_0_z_us r 3 1 h16)
    (cut1_10_z_us r 3 0 h13)
    (cut0_9_z_10s r 1 h8)
    (cut0_3_z_9s r 1 h12)
    (cut0_1_z_us r 1 3 h15)
    (cut0_10_z_us r 1 0 h14)
    (cut10_9_z_up r 0 10)
    (cut10_3_z_up r 0 9)
    (cut10_1_z_up r 0 3)
    (cut10_0_z_up r 0 1)

theorem seed29553 (r : Model) : Yes (asgn r) (seeds 29553) :=
  moveClause r 29553 (sparseMask 0x33013d016d01bd097509c70bc730e130fd31053377337933853389339b34113707) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6896 r) rfl
  let h9 := neg h (eq6894 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTestAdj r.q 9 5 0 6 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_0_10_up r 5)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut5_9_z_10s r 9 h7)
    (cut5_0_9_us r 5 h12)
    (cut5_6_9_us r 0 h11)
    (cut5_10_9_6s r h5)
    (cut0_9_5_10s r h9)
    (cut0_5_z_9s r 5 h13)
    (cut0_6_5_us r 0 h14)
    (cut0_10_5_6s r h8)
    (cut6_9_z_10s r 0 h6)
    (cut6_5_z_9s r 0 h10)
    (cut6_0_z_us r 0 5 h16)
    (cut6_10_z_us r 0 6 h15)
    (cut10_9_z_up r 6 10)
    (cut10_5_z_up r 6 9)
    (cut10_0_z_up r 6 5)
    (cut10_6_z_up r 6 0)

theorem seed29554 (r : Model) : Yes (asgn r) (seeds 29554) :=
  moveClause r 29554 (sparseMask 0x13d01bd02f3098509d10ccb3071307730fd3105310d31d931dd31f33387339b3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1220 r) rfl
  fiveTestAdj r.q 9 5 2 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut5_9_z_10s r 9 h6)
    (cut5_2_9_us r 5 h9)
    (cut5_0_9_us r 2 h12)
    (cut5_10_9_us r 0 h7)
    (cut2_9_5_10s r h5)
    (cut2_5_z_9s r 5 h10)
    (cut2_0_5_us r 2 h14)
    (cut2_10_5_us r 0 h11)
    (cut0_9_z_10s r 2 h8)
    (cut0_5_z_9s r 2 h13)
    (cut0_2_z_5s r 2 h15)
    (cut0_10_z_us r 2 0 h16)
    (cut10_9_z_up r 0 10)
    (cut10_5_z_up r 0 9)
    (cut10_2_z_up r 0 5)
    (cut10_0_z_up r 0 2)

theorem seed29555 (r : Model) : Yes (asgn r) (seeds 29555) :=
  moveClause r 29555 (sparseMask 0x8b01bd061b09910a4d0a5f310d31d731d931db31dd3227322b322d3387339b3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6722 r) rfl
  let h9 := neg h (eq6721 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 5 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut5_9_z_10s r 9 h6)
    (cut5_2_9_us r 5 h11)
    (cut5_1_9_us r 2 h12)
    (cut5_10_9_us r 1 h7)
    (cut2_9_5_10s r h5)
    (cut2_5_z_9s r 5 h13)
    (cut2_1_5_us r 2 h8)
    (cut2_10_5_us r 1 h15)
    (cut1_9_z_10s r 2 h10)
    (cut1_5_z_9s r 2 h14)
    (cut1_2_z_5s r 2 h9)
    (cut1_10_z_us r 2 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)

theorem seed29556 (r : Model) : Yes (asgn r) (seeds 29556) :=
  moveClause r 29556 (sparseMask 0x8b01bd061b09b50a7d0b7530d930dd310d31d931dd32e332e533013387339b3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1244 r) rfl
  fiveTestAlt r.q 9 5 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut5_9_z_10s r 9 h6)
    (cut5_2_9_us r 5 h11)
    (cut5_4_9_us r 2 h9)
    (cut5_10_9_us r 4 h7)
    (cut2_9_5_10s r h5)
    (cut2_5_z_9s r 5 h12)
    (cut2_4_5_us r 2 h15)
    (cut2_10_5_us r 4 h13)
    (cut4_9_z_10s r 2 h8)
    (cut4_5_z_9s r 2 h10)
    (cut4_2_z_5s r 2 h14)
    (cut4_10_z_us r 2 4 h16)
    (cut10_9_z_up r 4 10)
    (cut10_5_z_up r 4 9)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)

theorem seed29557 (r : Model) : Yes (asgn r) (seeds 29557) :=
  moveClause r 29557 (sparseMask 0x8b01bd03a7061b097509c70a9730e531d931dd33773379339b3411355135913707) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAlt r.q 9 5 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut5_9_z_10s r 9 h9)
    (cut5_2_9_us r 5 h12)
    (cut5_6_9_us r 2 h11)
    (cut5_10_9_6s r h5)
    (cut2_9_5_10s r h6)
    (cut2_5_z_9s r 5 h13)
    (cut2_6_5_us r 2 h14)
    (cut2_10_5_6s r h7)
    (cut6_9_z_10s r 2 h8)
    (cut6_5_z_9s r 2 h10)
    (cut6_2_z_us r 2 5 h16)
    (cut6_10_z_us r 2 6 h15)
    (cut10_9_z_up r 6 10)
    (cut10_5_z_up r 6 9)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)

theorem seed29558 (r : Model) : Yes (asgn r) (seeds 29558) :=
  moveClause r 29558 (sparseMask 0x13d01bd02f303d106c0097d09d00aa930f931d931dd3383339b357135913895) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 5 2 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut5_9_z_10s r 9 h8)
    (cut5_2_9_us r 5 h10)
    (cut5_8_9_us r 2 h9)
    (cut5_10_9_8s r h5)
    (cut2_9_5_10s r h6)
    (cut2_5_z_9s r 5 h11)
    (cut2_8_5_us r 2 h12)
    (cut2_10_5_8s r h7)
    (cut8_9_z_10p r 2)
    (cut8_5_z_9p r 2 h14)
    (cut8_2_z_us r 2 5 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)

theorem seed29559 (r : Model) : Yes (asgn r) (seeds 29559) :=
  moveClause r 29559 (sparseMask 0xc501bd061b09910a4d0ac330cf30d331d731db3227323b328732893387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 5 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut5_9_z_10s r 9 h6)
    (cut5_3_9_us r 5 h8)
    (cut5_1_9_us r 3 h12)
    (cut5_10_9_us r 1 h7)
    (cut3_9_5_10s r h5)
    (cut3_5_z_9s r 5 h9)
    (cut3_1_5_us r 3 h14)
    (cut3_10_5_us r 1 h10)
    (cut1_9_z_10s r 3 h11)
    (cut1_5_z_9s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut1_10_z_us r 3 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed29560 (r : Model) : Yes (asgn r) (seeds 29560) :=
  moveClause r 29560 (sparseMask 0xc501bd061b099d0ab30ad130d130d531d931dd3229323b328732893387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1232 r) rfl
  fiveTestAlt r.q 9 5 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut5_9_z_10s r 9 h6)
    (cut5_3_9_us r 5 h8)
    (cut5_2_9_us r 3 h12)
    (cut5_10_9_us r 2 h7)
    (cut3_9_5_10s r h5)
    (cut3_5_z_9s r 5 h9)
    (cut3_2_5_us r 3 h14)
    (cut3_10_5_us r 2 h10)
    (cut2_9_z_10s r 3 h11)
    (cut2_5_z_9s r 3 h13)
    (cut2_3_z_5s r 3 h15)
    (cut2_10_z_us r 3 2 h16)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)

theorem seed29561 (r : Model) : Yes (asgn r) (seeds 29561) :=
  moveClause r 29561 (sparseMask 0xc501bd061b09b50adf0b75322f3231323b3287328932e332e533013387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1244 r) rfl
  fiveTestAlt r.q 9 5 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut5_9_z_10s r 9 h6)
    (cut5_3_9_us r 5 h11)
    (cut5_4_9_us r 3 h9)
    (cut5_10_9_us r 4 h7)
    (cut3_9_5_10s r h5)
    (cut3_5_z_9s r 5 h12)
    (cut3_4_5_us r 3 h15)
    (cut3_10_5_us r 4 h13)
    (cut4_9_z_10s r 3 h8)
    (cut4_5_z_9s r 3 h10)
    (cut4_3_z_5s r 3 h14)
    (cut4_10_z_us r 3 4 h16)
    (cut10_9_z_up r 4 10)
    (cut10_5_z_up r 4 9)
    (cut10_3_z_up r 4 5)
    (cut10_4_z_up r 4 3)

theorem seed29562 (r : Model) : Yes (asgn r) (seeds 29562) :=
  moveClause r 29562 (sparseMask 0x13d01bd040104c50966097909cd0b03323532873289337d337f339b35a935cd37f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 9 5 3 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)
    (cut5_9_z_10s r 9 h8)
    (cut5_3_9_us r 5 h11)
    (cut5_7_9_us r 3 h10)
    (cut5_10_9_7s r h5)
    (cut3_9_5_10s r h6)
    (cut3_5_z_9s r 5 h12)
    (cut3_7_5_us r 3 h13)
    (cut3_10_5_7s r h7)
    (cut7_9_z_10p r 3 h16)
    (cut7_5_z_9s r 3 h9)
    (cut7_3_z_us r 3 5 h15)
    (cut7_10_z_us r 3 7 h14)
    (cut10_9_z_up r 7 10)
    (cut10_5_z_up r 7 9)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)

theorem seed29563 (r : Model) : Yes (asgn r) (seeds 29563) :=
  moveClause r 29563 (sparseMask 0xff01bd061b098509fd0ccb30b730b930fd310531f332b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1220 r) rfl
  fiveTestAlt r.q 9 5 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_0_10_up r 4)
    (cut9_10_z_up r 10 0)
    (cut5_9_z_10s r 9 h6)
    (cut5_4_9_us r 5 h8)
    (cut5_0_9_us r 4 h12)
    (cut5_10_9_us r 0 h7)
    (cut4_9_5_10s r h5)
    (cut4_5_z_9s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_10_5_us r 0 h10)
    (cut0_9_z_10s r 4 h11)
    (cut0_5_z_9s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_10_z_us r 4 0 h16)
    (cut10_9_z_up r 0 10)
    (cut10_5_z_up r 0 9)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)

theorem seed29564 (r : Model) : Yes (asgn r) (seeds 29564) :=
  moveClause r 29564 (sparseMask 0xff01bd061b09910a4d0b2530d730db31d731db322732b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 5 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut5_9_z_10s r 9 h6)
    (cut5_4_9_us r 5 h8)
    (cut5_1_9_us r 4 h12)
    (cut5_10_9_us r 1 h7)
    (cut4_9_5_10s r h5)
    (cut4_5_z_9s r 5 h9)
    (cut4_1_5_us r 4 h14)
    (cut4_10_5_us r 1 h10)
    (cut1_9_z_10s r 4 h11)
    (cut1_5_z_9s r 4 h13)
    (cut1_4_z_5s r 4 h15)
    (cut1_10_z_us r 4 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed29565 (r : Model) : Yes (asgn r) (seeds 29565) :=
  moveClause r 29565 (sparseMask 0xff01bd061b099d0ab30b3330d930dd31d931dd322932b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1232 r) rfl
  fiveTestAlt r.q 9 5 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut5_9_z_10s r 9 h6)
    (cut5_4_9_us r 5 h8)
    (cut5_2_9_us r 4 h12)
    (cut5_10_9_us r 2 h7)
    (cut4_9_5_10s r h5)
    (cut4_5_z_9s r 5 h9)
    (cut4_2_5_us r 4 h14)
    (cut4_10_5_us r 2 h10)
    (cut2_9_z_10s r 4 h11)
    (cut2_5_z_9s r 4 h13)
    (cut2_4_z_5s r 4 h15)
    (cut2_10_z_us r 4 2 h16)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed29566 (r : Model) : Yes (asgn r) (seeds 29566) :=
  moveClause r 29566 (sparseMask 0xff01bd061b09a90b150b41322f32313287328932ad32b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1238 r) rfl
  fiveTestAlt r.q 9 5 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)
    (cut5_9_z_10s r 9 h6)
    (cut5_4_9_us r 5 h8)
    (cut5_3_9_us r 4 h12)
    (cut5_10_9_us r 3 h7)
    (cut4_9_5_10s r h5)
    (cut4_5_z_9s r 5 h9)
    (cut4_3_5_us r 4 h14)
    (cut4_10_5_us r 3 h10)
    (cut3_9_z_10s r 4 h11)
    (cut3_5_z_9s r 4 h13)
    (cut3_4_z_5s r 4 h15)
    (cut3_10_z_us r 4 3 h16)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed29567 (r : Model) : Yes (asgn r) (seeds 29567) :=
  moveClause r 29567 (sparseMask 0xff01bd05b1061b097509c70b5932af32e332e533773379339b341135d535f53707) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAlt r.q 9 5 4 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)
    (cut5_9_z_10s r 9 h9)
    (cut5_4_9_us r 5 h12)
    (cut5_6_9_us r 4 h11)
    (cut5_10_9_6s r h5)
    (cut4_9_5_10s r h6)
    (cut4_5_z_9s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_10_5_6s r h7)
    (cut6_9_z_10s r 4 h8)
    (cut6_5_z_9s r 4 h10)
    (cut6_4_z_us r 4 5 h16)
    (cut6_10_z_us r 4 6 h15)
    (cut10_9_z_up r 6 10)
    (cut10_5_z_up r 6 9)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed29568 (r : Model) : Yes (asgn r) (seeds 29568) :=
  moveClause r 29568 (sparseMask 0xff01bd05c7061b0966097909cd0b6332b132e332e5337d337f339b35dd35f537f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 9 5 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut5_9_z_10s r 9 h8)
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h10)
    (cut5_10_9_7s r h5)
    (cut4_9_5_10s r h6)
    (cut4_5_z_9s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_10_5_7s r h7)
    (cut7_9_z_10p r 4 h16)
    (cut7_5_z_9s r 4 h9)
    (cut7_4_z_us r 4 5 h15)
    (cut7_10_z_us r 4 7 h14)
    (cut10_9_z_up r 7 10)
    (cut10_5_z_up r 7 9)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)

theorem seed29569 (r : Model) : Yes (asgn r) (seeds 29569) :=
  moveClause r 29569 (sparseMask 0xff01bd05db061b06c0097d09d00b6b32b332e332e53383339b35e535f53895) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 9 5 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut5_9_z_10s r 9 h8)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut5_10_9_8s r h5)
    (cut4_9_5_10s r h6)
    (cut4_5_z_9s r 5 h11)
    (cut4_8_5_us r 4 h12)
    (cut4_10_5_8s r h7)
    (cut8_9_z_10p r 4)
    (cut8_5_z_9p r 4 h14)
    (cut8_4_z_us r 4 5 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)

theorem seed29570 (r : Model) : Yes (asgn r) (seeds 29570) :=
  moveClause r 29570 (sparseMask 0x16501bd02f9098509d10ccb307d3083313d3145314d31e131e531f3340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1220 r) rfl
  fiveTestAdj r.q 9 6 2 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut6_9_z_10s r 9 h6)
    (cut6_2_9_us r 6 h9)
    (cut6_0_9_us r 2 h12)
    (cut6_10_9_us r 0 h7)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h10)
    (cut2_0_6_us r 2 h14)
    (cut2_10_6_us r 0 h11)
    (cut0_9_z_10s r 2 h8)
    (cut0_6_z_9s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut0_10_z_us r 2 0 h16)
    (cut10_9_z_up r 0 10)
    (cut10_6_z_up r 0 9)
    (cut10_2_z_up r 0 6)
    (cut10_0_z_up r 0 2)

theorem seed29571 (r : Model) : Yes (asgn r) (seeds 29571) :=
  moveClause r 29571 (sparseMask 0x8f01bd06f909910a4d0a5f314d31df31e131e331e53227323d323f340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 6 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut6_9_z_10s r 9 h6)
    (cut6_2_9_us r 6 h11)
    (cut6_1_9_us r 2 h12)
    (cut6_10_9_us r 1 h7)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h13)
    (cut2_1_6_us r 2 h8)
    (cut2_10_6_us r 1 h15)
    (cut1_9_z_10s r 2 h10)
    (cut1_6_z_9s r 2 h14)
    (cut1_2_z_6s r 2 h9)
    (cut1_10_z_us r 2 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)

theorem seed29572 (r : Model) : Yes (asgn r) (seeds 29572) :=
  moveClause r 29572 (sparseMask 0x8f01bd06f909a90a6d0b1531133117314d31e131e5328b328d32ad340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1238 r) rfl
  fiveTestAlt r.q 9 6 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut6_9_z_10s r 9 h6)
    (cut6_2_9_us r 6 h11)
    (cut6_3_9_us r 2 h9)
    (cut6_10_9_us r 3 h7)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h12)
    (cut2_3_6_us r 2 h15)
    (cut2_10_6_us r 3 h13)
    (cut3_9_z_10s r 2 h8)
    (cut3_6_z_9s r 2 h10)
    (cut3_2_z_6s r 2 h14)
    (cut3_10_z_us r 2 3 h16)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)

theorem seed29573 (r : Model) : Yes (asgn r) (seeds 29573) :=
  moveClause r 29573 (sparseMask 0x8f01bd06f909b50a7d0b75311b311f314d31e131e532e732e93301340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1244 r) rfl
  fiveTestAlt r.q 9 6 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut6_9_z_10s r 9 h6)
    (cut6_2_9_us r 6 h11)
    (cut6_4_9_us r 2 h9)
    (cut6_10_9_us r 4 h7)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h12)
    (cut2_4_6_us r 2 h15)
    (cut2_10_6_us r 4 h13)
    (cut4_9_z_10s r 2 h8)
    (cut4_6_z_9s r 2 h10)
    (cut4_2_z_6s r 2 h14)
    (cut4_10_z_us r 2 4 h16)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)

theorem seed29574 (r : Model) : Yes (asgn r) (seeds 29574) :=
  moveClause r 29574 (sparseMask 0x8f01bd06f9097109bf0a8b3123312731e131e533773379339b3403341135513695) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq1249 r) rfl
  fiveTestAlt r.q 9 6 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut6_9_z_10s r 9 h7)
    (cut6_2_9_us r 6 h12)
    (cut6_5_9_us r 2 h10)
    (cut6_10_9_us r 5 h8)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h13)
    (cut2_5_6_us r 2 h15)
    (cut2_10_6_5s r h6)
    (cut5_9_z_10s r 2 h9)
    (cut5_6_z_9s r 2 h11)
    (cut5_2_z_6s r 2 h14)
    (cut5_10_z_us r 2 5 h16)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)

theorem seed29575 (r : Model) : Yes (asgn r) (seeds 29575) :=
  moveClause r 29575 (sparseMask 0xc901bd06f9098509e90ccb307f3085313d314531f3324f328b328d3403341136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1220 r) rfl
  fiveTestAlt r.q 9 6 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)
    (cut6_9_z_10s r 9 h6)
    (cut6_3_9_us r 6 h8)
    (cut6_0_9_us r 3 h12)
    (cut6_10_9_us r 0 h7)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h9)
    (cut3_0_6_us r 3 h14)
    (cut3_10_6_us r 0 h10)
    (cut0_9_z_10s r 3 h11)
    (cut0_6_z_9s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_10_z_us r 3 0 h16)
    (cut10_9_z_up r 0 10)
    (cut10_6_z_up r 0 9)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)

theorem seed29576 (r : Model) : Yes (asgn r) (seeds 29576) :=
  moveClause r 29576 (sparseMask 0xc901bd06f909910a4d0ac33111311531df31e33227324f328b328d3403341136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 6 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut6_9_z_10s r 9 h6)
    (cut6_3_9_us r 6 h8)
    (cut6_1_9_us r 3 h12)
    (cut6_10_9_us r 1 h7)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_10_6_us r 1 h10)
    (cut1_9_z_10s r 3 h11)
    (cut1_6_z_9s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_10_z_us r 3 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed29577 (r : Model) : Yes (asgn r) (seeds 29577) :=
  moveClause r 29577 (sparseMask 0xc901bd06f9099d0ab30ad13113311731e131e53229324f328b328d3403341136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1232 r) rfl
  fiveTestAlt r.q 9 6 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut6_9_z_10s r 9 h6)
    (cut6_3_9_us r 6 h8)
    (cut6_2_9_us r 3 h12)
    (cut6_10_9_us r 2 h7)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_10_6_us r 2 h10)
    (cut2_9_z_10s r 3 h11)
    (cut2_6_z_9s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_10_z_us r 3 2 h16)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed29578 (r : Model) : Yes (asgn r) (seeds 29578) :=
  moveClause r 29578 (sparseMask 0xc901bd06f909b50adf0b7532413243324f328b328d32e732e933013403341136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6733 r) rfl
  let h15 := neg h (eq6732 r) rfl
  let h16 := neg h (eq1244 r) rfl
  fiveTestAlt r.q 9 6 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut6_9_z_10s r 9 h6)
    (cut6_3_9_us r 6 h11)
    (cut6_4_9_us r 3 h9)
    (cut6_10_9_us r 4 h7)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h12)
    (cut3_4_6_us r 3 h15)
    (cut3_10_6_us r 4 h13)
    (cut4_9_z_10s r 3 h8)
    (cut4_6_z_9s r 3 h10)
    (cut4_3_z_6s r 3 h14)
    (cut4_10_z_us r 3 4 h16)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut10_3_z_up r 4 6)
    (cut10_4_z_up r 4 3)

theorem seed29579 (r : Model) : Yes (asgn r) (seeds 29579) :=
  moveClause r 29579 (sparseMask 0xc901bd06f9097109bf0aed32453247328b328d33773379339b34033411359d36cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1249 r) rfl
  fiveTestAlt r.q 9 6 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut6_9_z_10s r 9 h7)
    (cut6_3_9_us r 6 h12)
    (cut6_5_9_us r 3 h10)
    (cut6_10_9_us r 5 h8)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_10_6_5s r h6)
    (cut5_9_z_10s r 3 h9)
    (cut5_6_z_9s r 3 h11)
    (cut5_3_z_6s r 3 h14)
    (cut5_10_z_us r 3 5 h16)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed29580 (r : Model) : Yes (asgn r) (seeds 29580) :=
  moveClause r 29580 (sparseMask 0xc901bd04c506f90966097909c409cd0b033249328b328d33f933fb341136a336cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq612 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1251 r) rfl
  fiveTestAlt r.q 9 6 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)
    (cut6_9_z_10s r 9 h7)
    (cut6_3_9_us r 6 h10)
    (cut6_7_9_us r 3 h9)
    (cut6_10_9_7p r h16)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_10_6_7s r h6)
    (cut7_9_z_10p r 3 h15)
    (cut7_6_z_9s r 3 h8)
    (cut7_3_z_us r 3 6 h14)
    (cut7_10_z_us r 3 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed29581 (r : Model) : Yes (asgn r) (seeds 29581) :=
  moveClause r 29581 (sparseMask 0xc901bd04d906f90790097d09c209d00b0b324b328b328d33ff341136b136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq622 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 9 6 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut6_9_z_10s r 9 h7)
    (cut6_3_9_us r 6 h9)
    (cut6_8_9_us r 3 h8)
    (cut6_10_9_8p r h14)
    (cut3_9_6_10s r h5)
    (cut3_6_z_9s r 6 h10)
    (cut3_8_6_us r 3 h11)
    (cut3_10_6_8s r h6)
    (cut8_9_z_10p r 3)
    (cut8_6_z_9p r 3 h13)
    (cut8_3_z_us r 3 6 h12)
    (cut8_10_z_up r 3 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed29582 (r : Model) : Yes (asgn r) (seeds 29582) :=
  moveClause r 29582 (sparseMask 0x10301bd06f9098509fd0ccb30bb30bd313d314531f332c332e732e93403341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1220 r) rfl
  fiveTestAlt r.q 9 6 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_0_10_up r 4)
    (cut9_10_z_up r 10 0)
    (cut6_9_z_10s r 9 h6)
    (cut6_4_9_us r 6 h8)
    (cut6_0_9_us r 4 h12)
    (cut6_10_9_us r 0 h7)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h9)
    (cut4_0_6_us r 4 h14)
    (cut4_10_6_us r 0 h10)
    (cut0_9_z_10s r 4 h11)
    (cut0_6_z_9s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut0_10_z_us r 4 0 h16)
    (cut10_9_z_up r 0 10)
    (cut10_6_z_up r 0 9)
    (cut10_4_z_up r 0 6)
    (cut10_0_z_up r 0 4)

theorem seed29583 (r : Model) : Yes (asgn r) (seeds 29583) :=
  moveClause r 29583 (sparseMask 0x10301bd06f909910a4d0b253119311d31df31e3322732c332e732e93403341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 9 6 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut6_9_z_10s r 9 h6)
    (cut6_4_9_us r 6 h8)
    (cut6_1_9_us r 4 h12)
    (cut6_10_9_us r 1 h7)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h9)
    (cut4_1_6_us r 4 h14)
    (cut4_10_6_us r 1 h10)
    (cut1_9_z_10s r 4 h11)
    (cut1_6_z_9s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut1_10_z_us r 4 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_4_z_up r 1 6)
    (cut10_1_z_up r 1 4)

theorem seed29584 (r : Model) : Yes (asgn r) (seeds 29584) :=
  moveClause r 29584 (sparseMask 0x10301bd05c706f90966097909c409cd0b6332bd32e732e933f933fb341136d736f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAlt r.q 9 6 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut6_9_z_10s r 9 h7)
    (cut6_4_9_us r 6 h10)
    (cut6_7_9_us r 4 h9)
    (cut6_10_9_7p r h16)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h11)
    (cut4_7_6_us r 4 h12)
    (cut4_10_6_7s r h6)
    (cut7_9_z_10p r 4 h15)
    (cut7_6_z_9s r 4 h8)
    (cut7_4_z_us r 4 6 h14)
    (cut7_10_z_us r 4 7 h13)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)

theorem seed29585 (r : Model) : Yes (asgn r) (seeds 29585) :=
  moveClause r 29585 (sparseMask 0x10301bd05db06f90790097d09c209d00b6b32bf32e732e933ff341136e136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq751 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 9 6 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut6_9_z_10s r 9 h7)
    (cut6_4_9_us r 6 h9)
    (cut6_8_9_us r 4 h8)
    (cut6_10_9_8p r h14)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h10)
    (cut4_8_6_us r 4 h11)
    (cut4_10_6_8s r h6)
    (cut8_9_z_10p r 4)
    (cut8_6_z_9p r 4 h13)
    (cut8_4_z_us r 4 6 h12)
    (cut8_10_z_up r 4 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed29586 (r : Model) : Yes (asgn r) (seeds 29586) :=
  moveClause r 29586 (sparseMask 0x13101bd01df06f90a4d310b3121312531e3334d337733793403341135273541370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7116 r) rfl
  let h7 := neg h (eq7103 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6577 r) rfl
  fiveTestAlt r.q 9 6 5 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_1_10_up r 5)
    (cut9_10_z_up r 10 1)
    (cut6_9_z_10s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut6_1_9_us r 5 h13)
    (cut6_10_9_us r 1 h9)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)
    (cut5_1_6_us r 5 h14)
    (cut5_10_6_us r 1 h12)
    (cut1_9_5_10s r h6)
    (cut1_6_5_9s r h7)
    (cut1_5_z_6s r 5 h15)
    (cut1_10_5_us r 1 h16)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_5_z_up r 1 6)
    (cut10_1_z_up r 1 5)

theorem seed29587 (r : Model) : Yes (asgn r) (seeds 29587) :=
  moveClause r 29587 (sparseMask 0x13101bd02f306f90ab3310d3123312731e5334d3377337934033411357b3591370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7145 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6578 r) rfl
  fiveTestAlt r.q 9 6 5 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut6_9_z_10s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut6_2_9_us r 5 h13)
    (cut6_10_9_us r 2 h9)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)
    (cut5_2_6_us r 5 h14)
    (cut5_10_6_us r 2 h12)
    (cut2_9_5_10s r h6)
    (cut2_6_5_9s r h7)
    (cut2_5_z_6s r 5 h15)
    (cut2_10_5_us r 2 h16)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_5_z_up r 2 6)
    (cut10_2_z_up r 2 5)

theorem seed29588 (r : Model) : Yes (asgn r) (seeds 29588) :=
  moveClause r 29588 (sparseMask 0x13101bd06c106f907900865097d09c209d033453377337933ff34113701370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7340 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq866 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 9 6 5 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)
    (cut6_9_z_10s r 9 h7)
    (cut6_5_9_us r 6 h9)
    (cut6_8_9_us r 5 h8)
    (cut6_10_9_8p r h14)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h10)
    (cut5_8_6_us r 5 h11)
    (cut5_10_6_8s r h6)
    (cut8_9_z_10p r 5)
    (cut8_6_z_9p r 5 h13)
    (cut8_5_z_us r 5 6 h12)
    (cut8_10_z_up r 5 8 h15)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)

theorem seed29589 (r : Model) : Yes (asgn r) (seeds 29589) :=
  moveClause r 29589 (sparseMask 0x16501bd061506c107900869097109d03345337333ff34033411388f3891389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7540 r) rfl
  let h7 := neg h (eq7539 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 9 6 8 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut6_5_9_8s r h6)
    (cut6_10_9_us r 5 h9)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)
    (cut8_5_z_us r 6 8 h13)
    (cut8_10_z_up r 6 5 h15)
    (cut5_9_8_10s r h5)
    (cut5_6_8_9s r h7)
    (cut5_8_z_6s r 8 h12)
    (cut5_10_8_us r 5 h11)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed29590 (r : Model) : Yes (asgn r) (seeds 29590) :=
  moveClause r 29590 (sparseMask 0x47018701bd0966097109bf09ca0b8130e930f1317b3183337d337f338f339b3455) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 9 7 0 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_0_10_up r 7)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut7_9_z_10p r 9 h15)
    (cut7_0_9_us r 7 h10)
    (cut7_5_9_us r 0 h8)
    (cut7_10_9_up r 5 h16)
    (cut0_9_7_10s r h5)
    (cut0_7_z_9s r 7 h11)
    (cut0_5_7_us r 0 h13)
    (cut0_10_7_5s r h7)
    (cut5_9_z_10s r 0 h6)
    (cut5_7_z_9s r 0 h9)
    (cut5_0_z_7s r 0 h12)
    (cut5_10_z_us r 0 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_0_z_up r 5 7)
    (cut10_5_z_up r 5 0)

theorem seed29591 (r : Model) : Yes (asgn r) (seeds 29591) :=
  moveClause r 29591 (sparseMask 0x4101bd07c1096609a909ca09f90b1531513155318931e731eb328f329132ad3755) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_1_10_up r 7)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut7_9_z_10p r 9 h15)
    (cut7_1_9_us r 7 h9)
    (cut7_3_9_us r 1 h7)
    (cut7_10_9_up r 3 h16)
    (cut1_9_7_10s r h5)
    (cut1_7_z_9s r 7 h10)
    (cut1_3_7_us r 1 h13)
    (cut1_10_7_us r 3 h11)
    (cut3_9_z_10s r 1 h6)
    (cut3_7_z_9s r 1 h8)
    (cut3_1_z_7s r 1 h12)
    (cut3_10_z_us r 1 3 h14)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)

theorem seed29592 (r : Model) : Yes (asgn r) (seeds 29592) :=
  moveClause r 29592 (sparseMask 0x4101bd07c1096609b509ca0a0d0b753159315d318931e731eb32eb32ed33013755) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 9 7 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_1_10_up r 7)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut7_9_z_10p r 9 h15)
    (cut7_1_9_us r 7 h9)
    (cut7_4_9_us r 1 h7)
    (cut7_10_9_up r 4 h16)
    (cut1_9_7_10s r h5)
    (cut1_7_z_9s r 7 h10)
    (cut1_4_7_us r 1 h13)
    (cut1_10_7_us r 4 h11)
    (cut4_9_z_10s r 1 h6)
    (cut4_7_z_9s r 1 h8)
    (cut4_1_z_7s r 1 h12)
    (cut4_10_z_us r 1 4 h14)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)

theorem seed29593 (r : Model) : Yes (asgn r) (seeds 29593) :=
  moveClause r 29593 (sparseMask 0x9301bd07c10966098509ca09d10ccb3089308f317b3183318b31e931ed31f33791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h7)
    (cut7_0_9_us r 2 h10)
    (cut7_10_9_up r 0 h16)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h8)
    (cut2_0_7_us r 2 h12)
    (cut2_10_7_us r 0 h9)
    (cut0_9_z_10s r 2 h6)
    (cut0_7_z_9s r 2 h11)
    (cut0_2_z_7s r 2 h13)
    (cut0_10_z_us r 2 0 h14)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut10_2_z_up r 0 7)
    (cut10_0_z_up r 0 2)

theorem seed29594 (r : Model) : Yes (asgn r) (seeds 29594) :=
  moveClause r 29594 (sparseMask 0x9301bd07c10966099109ca0a4d0a5f318b31e731e931eb31ed3227325132533791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h9)
    (cut7_1_9_us r 2 h10)
    (cut7_10_9_up r 1 h16)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h11)
    (cut2_1_7_us r 2 h6)
    (cut2_10_7_us r 1 h13)
    (cut1_9_z_10s r 2 h8)
    (cut1_7_z_9s r 2 h12)
    (cut1_2_z_7s r 2 h7)
    (cut1_10_z_us r 2 1 h14)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed29595 (r : Model) : Yes (asgn r) (seeds 29595) :=
  moveClause r 29595 (sparseMask 0x9301bd07c1096609a909ca0a6d0b1531533157318b31e931ed328f329132ad3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h9)
    (cut7_3_9_us r 2 h7)
    (cut7_10_9_up r 3 h16)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h10)
    (cut2_3_7_us r 2 h13)
    (cut2_10_7_us r 3 h11)
    (cut3_9_z_10s r 2 h6)
    (cut3_7_z_9s r 2 h8)
    (cut3_2_z_7s r 2 h12)
    (cut3_10_z_us r 2 3 h14)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)

theorem seed29596 (r : Model) : Yes (asgn r) (seeds 29596) :=
  moveClause r 29596 (sparseMask 0x9301bd07c10966097109bf09ca0a8b3163316731e931ed337d337f339b35613791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h10)
    (cut7_5_9_us r 2 h8)
    (cut7_10_9_up r 5 h16)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h11)
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut5_9_z_10s r 2 h7)
    (cut5_7_z_9s r 2 h9)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)

theorem seed29597 (r : Model) : Yes (asgn r) (seeds 29597) :=
  moveClause r 29597 (sparseMask 0x9301bd07c10966097509c709ca0a97316b316f31e931ed33f933fb3411365f3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h10)
    (cut7_6_9_us r 2 h8)
    (cut7_10_9_up r 6 h16)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h11)
    (cut2_6_7_us r 2 h13)
    (cut2_10_7_6s r h6)
    (cut6_9_z_10s r 2 h7)
    (cut6_7_z_9s r 2 h9)
    (cut6_2_z_7s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)

theorem seed29598 (r : Model) : Yes (asgn r) (seeds 29598) :=
  moveClause r 29598 (sparseMask 0xcd01bd07c10966098509ca09e90ccb308b3091317b318331f33265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h6)
    (cut7_0_9_us r 3 h10)
    (cut7_10_9_up r 0 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h7)
    (cut3_0_7_us r 3 h12)
    (cut3_10_7_us r 0 h8)
    (cut0_9_z_10s r 3 h9)
    (cut0_7_z_9s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut0_10_z_us r 3 0 h14)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)

theorem seed29599 (r : Model) : Yes (asgn r) (seeds 29599) :=
  moveClause r 29599 (sparseMask 0xcd01bd07c10966099109ca0a4d0ac33151315531e731eb32273265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h6)
    (cut7_1_9_us r 3 h10)
    (cut7_10_9_up r 1 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h7)
    (cut3_1_7_us r 3 h12)
    (cut3_10_7_us r 1 h8)
    (cut1_9_z_10s r 3 h9)
    (cut1_7_z_9s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut1_10_z_us r 3 1 h14)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)

end ElevenFiveSAT
