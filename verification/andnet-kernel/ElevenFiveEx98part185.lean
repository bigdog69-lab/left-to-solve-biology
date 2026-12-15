import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29600 (r : Model) : Yes (asgn r) (seeds 29600) :=
  moveClause r 29600 (sparseMask 0xcd01bd07c10966099d09ca0ab30ad13153315731e931ed32293265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h6)
    (cut7_2_9_us r 3 h10)
    (cut7_10_9_up r 2 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h7)
    (cut3_2_7_us r 3 h12)
    (cut3_10_7_us r 2 h8)
    (cut2_9_z_10s r 3 h9)
    (cut2_7_z_9s r 3 h11)
    (cut2_3_z_7s r 3 h13)
    (cut2_10_z_us r 3 2 h14)
    (cut10_9_z_up r 2 10)
    (cut10_7_z_up r 2 9)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)

theorem seed29601 (r : Model) : Yes (asgn r) (seeds 29601) :=
  moveClause r 29601 (sparseMask 0xcd01bd07c1096609b509ca0adf0b75325532573265328f329132eb32ed330137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h9)
    (cut7_4_9_us r 3 h7)
    (cut7_10_9_up r 4 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h10)
    (cut3_4_7_us r 3 h13)
    (cut3_10_7_us r 4 h11)
    (cut4_9_z_10s r 3 h6)
    (cut4_7_z_9s r 3 h8)
    (cut4_3_z_7s r 3 h12)
    (cut4_10_z_us r 3 4 h14)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)

theorem seed29602 (r : Model) : Yes (asgn r) (seeds 29602) :=
  moveClause r 29602 (sparseMask 0xcd01bd07c10966097109bf09ca0aed3259325b328f3291337d337f339b35a937c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7168 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h10)
    (cut7_5_9_us r 3 h8)
    (cut7_10_9_up r 5 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h11)
    (cut3_5_7_us r 3 h13)
    (cut3_10_7_5s r h6)
    (cut5_9_z_10s r 3 h7)
    (cut5_7_z_9s r 3 h9)
    (cut5_3_z_7s r 3 h12)
    (cut5_10_z_us r 3 5 h14)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed29603 (r : Model) : Yes (asgn r) (seeds 29603) :=
  moveClause r 29603 (sparseMask 0xcd01bd07c10966097509c709ca0af9325d325f328f329133f933fb341136a337c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 3 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h10)
    (cut7_6_9_us r 3 h8)
    (cut7_10_9_up r 6 h16)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h11)
    (cut3_6_7_us r 3 h13)
    (cut3_10_7_6s r h6)
    (cut6_9_z_10s r 3 h7)
    (cut6_7_z_9s r 3 h9)
    (cut6_3_z_7s r 3 h12)
    (cut6_10_z_us r 3 6 h14)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed29604 (r : Model) : Yes (asgn r) (seeds 29604) :=
  moveClause r 29604 (sparseMask 0xcd01bd04d907c1084a08ee0966097d09d00b0b3261328f329137a137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq622 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 9 7 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut7_9_z_10p r 9 h13)
    (cut7_3_9_us r 7 h7)
    (cut7_8_9_up r 3 h12)
    (cut7_10_9_8p r )
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h8)
    (cut3_8_7_us r 3 h9)
    (cut3_10_7_8s r h6)
    (cut8_9_z_10p r 3)
    (cut8_7_z_9p r 3 h11)
    (cut8_3_z_us r 3 7 h10)
    (cut8_10_z_up r 3 8 h14)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed29605 (r : Model) : Yes (asgn r) (seeds 29605) :=
  moveClause r 29605 (sparseMask 0x3d015d01bd07c1095e096609ca0ccb312931313149318333e133e733f933fb3401) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6956 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6940 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 6 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h6)
    (cut7_0_9_us r 6 h10)
    (cut7_10_9_up r 0 h16)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h7)
    (cut6_0_7_us r 6 h12)
    (cut6_10_7_us r 0 h8)
    (cut0_9_6_10s r h5)
    (cut0_7_6_9s r h9)
    (cut0_6_z_7s r 6 h13)
    (cut0_10_6_us r 0 h11)
    (cut10_9_z_up r 0 10)
    (cut10_7_z_up r 0 9)
    (cut10_6_z_up r 0 7)
    (cut10_0_z_up r 0 6)

theorem seed29606 (r : Model) : Yes (asgn r) (seeds 29606) :=
  moveClause r 29606 (sparseMask 0x15d01bd060907c1095e0966097109ca334d33513353337f33e733f933fb3703370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7341 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 9 7 6 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h7)
    (cut7_5_9_us r 6 h10)
    (cut7_10_9_up r 5 h16)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h8)
    (cut6_5_7_us r 6 h11)
    (cut6_10_7_us r 5 h9)
    (cut5_9_6_10s r h5)
    (cut5_7_6_9s r h6)
    (cut5_6_z_7s r 6 h12)
    (cut5_10_6_us r 5 h13)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)

theorem seed29607 (r : Model) : Yes (asgn r) (seeds 29607) :=
  moveClause r 29607 (sparseMask 0x5101a301aa01bd05da09b50b230b7530c330c531b731c132ef33013487) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7023 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 9 8 0 4 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_0_10_up r 8)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut8_9_z_10p r 9)
    (cut8_0_9_up r 8 h13)
    (cut8_4_9_up r 0 h14)
    (cut8_10_9_up r 4)
    (cut0_9_8_10s r h5)
    (cut0_8_z_9s r 8 h9)
    (cut0_4_8_us r 0 h11)
    (cut0_10_8_us r 4 h8)
    (cut4_9_z_10s r 0 h6)
    (cut4_8_z_9s r 0 h7)
    (cut4_0_z_8s r 0 h10)
    (cut4_10_z_us r 0 4 h12)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)

theorem seed29608 (r : Model) : Yes (asgn r) (seeds 29608) :=
  moveClause r 29608 (sparseMask 0x4b01bd02c203d00873099d09e30ab331c331ef31f1322932673269382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq489 r) rfl
  fiveTestAlt r.q 9 8 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_2_9_up r 1 h14)
    (cut8_10_9_up r 2)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h10)
    (cut1_2_8_us r 1 h7)
    (cut1_10_8_us r 2 h11)
    (cut2_9_z_10s r 1 h8)
    (cut2_8_z_9s r 1 h9)
    (cut2_1_z_8s r 1 h6)
    (cut2_10_z_us r 1 2 h12)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)

theorem seed29609 (r : Model) : Yes (asgn r) (seeds 29609) :=
  moveClause r 29609 (sparseMask 0x1a301bd01f102c203d0099d09e30ab331c331ef31f1322932673269382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq489 r) rfl
  fiveTestAdj r.q 9 8 1 2 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_2_9_up r 1 h14)
    (cut8_10_9_up r 2)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h10)
    (cut1_2_8_us r 1 h7)
    (cut1_10_8_us r 2 h11)
    (cut2_9_z_10s r 1 h8)
    (cut2_8_z_9s r 1 h9)
    (cut2_1_z_8s r 1 h6)
    (cut2_10_z_us r 1 2 h12)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)

theorem seed29610 (r : Model) : Yes (asgn r) (seeds 29610) :=
  moveClause r 29610 (sparseMask 0x4b01bd02c204d8087309a909f90b15318f319331c331ef329332ad382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAlt r.q 9 8 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_3_9_up r 1 h14)
    (cut8_10_9_up r 3)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h8)
    (cut1_3_8_us r 1 h11)
    (cut1_10_8_us r 3 h9)
    (cut3_9_z_10s r 1 h6)
    (cut3_8_z_9s r 1 h7)
    (cut3_1_z_8s r 1 h10)
    (cut3_10_z_us r 1 3 h12)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)

theorem seed29611 (r : Model) : Yes (asgn r) (seeds 29611) :=
  moveClause r 29611 (sparseMask 0x4b01bd02c205da087309b50a0d0b753197319b31c331ef32ef3301382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAlt r.q 9 8 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_4_9_up r 1 h14)
    (cut8_10_9_up r 4)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h8)
    (cut1_4_8_us r 1 h11)
    (cut1_10_8_us r 4 h9)
    (cut4_9_z_10s r 1 h6)
    (cut4_8_z_9s r 1 h7)
    (cut4_1_z_8s r 1 h10)
    (cut4_10_z_us r 1 4 h12)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)

theorem seed29612 (r : Model) : Yes (asgn r) (seeds 29612) :=
  moveClause r 29612 (sparseMask 0x4b01bd02c206c00873097109bf0a1d319f31a331ef3383339b3519382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7096 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 9 8 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_5_9_up r 1 h14)
    (cut8_10_9_up r 5)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h9)
    (cut1_5_8_us r 1 h11)
    (cut1_10_8_5s r h6)
    (cut5_9_z_10s r 1 h7)
    (cut5_8_z_9s r 1 h8)
    (cut5_1_z_8s r 1 h10)
    (cut5_10_z_us r 1 5 h12)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)

theorem seed29613 (r : Model) : Yes (asgn r) (seeds 29613) :=
  moveClause r 29613 (sparseMask 0x4b01bd02c207900873097509c70a2b31a731ab31ef33ff34113621382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7228 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTestAlt r.q 9 8 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_1_10_up r 8)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)
    (cut8_9_z_10p r 9)
    (cut8_1_9_up r 8 h13)
    (cut8_6_9_up r 1 h14)
    (cut8_10_9_up r 6)
    (cut1_9_8_10s r h5)
    (cut1_8_z_9s r 8 h9)
    (cut1_6_8_us r 1 h11)
    (cut1_10_8_6s r h6)
    (cut6_9_z_10s r 1 h7)
    (cut6_8_z_9s r 1 h8)
    (cut6_1_z_8s r 1 h10)
    (cut6_10_z_us r 1 6 h12)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)

theorem seed29614 (r : Model) : Yes (asgn r) (seeds 29614) :=
  moveClause r 29614 (sparseMask 0x9701aa01bd03d00873098509d10ccb3095309b31b731c531f131f33855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6693 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq489 r) rfl
  fiveTestAlt r.q 9 8 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h14)
    (cut8_0_9_up r 2 h13)
    (cut8_10_9_up r 0)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h7)
    (cut2_0_8_us r 2 h10)
    (cut2_10_8_us r 0 h8)
    (cut0_9_z_10s r 2 h6)
    (cut0_8_z_9s r 2 h9)
    (cut0_2_z_8s r 2 h11)
    (cut0_10_z_us r 2 0 h12)
    (cut10_9_z_up r 0 10)
    (cut10_8_z_up r 0 9)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)

theorem seed29615 (r : Model) : Yes (asgn r) (seeds 29615) :=
  moveClause r 29615 (sparseMask 0x9701bd03d004d8087309a90a6d0b153191319531c531f1329332ad3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAlt r.q 9 8 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h13)
    (cut8_3_9_up r 2 h14)
    (cut8_10_9_up r 3)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h8)
    (cut2_3_8_us r 2 h11)
    (cut2_10_8_us r 3 h9)
    (cut3_9_z_10s r 2 h6)
    (cut3_8_z_9s r 2 h7)
    (cut3_2_z_8s r 2 h10)
    (cut3_10_z_us r 2 3 h12)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed29616 (r : Model) : Yes (asgn r) (seeds 29616) :=
  moveClause r 29616 (sparseMask 0x1a301bd030503d004d809a90a6d0b153191319531c531f1329332ad3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAdj r.q 9 8 2 3 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h13)
    (cut8_3_9_up r 2 h14)
    (cut8_10_9_up r 3)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h8)
    (cut2_3_8_us r 2 h11)
    (cut2_10_8_us r 3 h9)
    (cut3_9_z_10s r 2 h6)
    (cut3_8_z_9s r 2 h7)
    (cut3_2_z_8s r 2 h10)
    (cut3_10_z_us r 2 3 h12)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed29617 (r : Model) : Yes (asgn r) (seeds 29617) :=
  moveClause r 29617 (sparseMask 0x9701bd03d005da087309b50a7d0b753199319d31c531f132ef33013855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAlt r.q 9 8 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h13)
    (cut8_4_9_up r 2 h14)
    (cut8_10_9_up r 4)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h8)
    (cut2_4_8_us r 2 h11)
    (cut2_10_8_us r 4 h9)
    (cut4_9_z_10s r 2 h6)
    (cut4_8_z_9s r 2 h7)
    (cut4_2_z_8s r 2 h10)
    (cut4_10_z_us r 2 4 h12)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

theorem seed29618 (r : Model) : Yes (asgn r) (seeds 29618) :=
  moveClause r 29618 (sparseMask 0x9701bd03d006c00873097109bf0a8b31a131a531f13383339b35713855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7140 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 9 8 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h13)
    (cut8_5_9_up r 2 h14)
    (cut8_10_9_up r 5)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h9)
    (cut2_5_8_us r 2 h11)
    (cut2_10_8_5s r h6)
    (cut5_9_z_10s r 2 h7)
    (cut5_8_z_9s r 2 h8)
    (cut5_2_z_8s r 2 h10)
    (cut5_10_z_us r 2 5 h12)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed29619 (r : Model) : Yes (asgn r) (seeds 29619) :=
  moveClause r 29619 (sparseMask 0x9701bd03d007900873097509c70a9731a931ad31f133ff341136713855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTestAlt r.q 9 8 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h13)
    (cut8_6_9_up r 2 h14)
    (cut8_10_9_up r 6)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h9)
    (cut2_6_8_us r 2 h11)
    (cut2_10_8_6s r h6)
    (cut6_9_z_10s r 2 h7)
    (cut6_8_z_9s r 2 h8)
    (cut6_2_z_8s r 2 h10)
    (cut6_10_z_us r 2 6 h12)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed29620 (r : Model) : Yes (asgn r) (seeds 29620) :=
  moveClause r 29620 (sparseMask 0x9701bd03d0084a087308ee0966097909cd0aa131b131b531f137693855) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 9 8 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_2_10_up r 8)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)
    (cut8_9_z_10p r 9)
    (cut8_2_9_up r 8 h11)
    (cut8_7_9_up r 2 h12)
    (cut8_10_9_up r 7)
    (cut2_9_8_10s r h5)
    (cut2_8_z_9s r 8 h7)
    (cut2_7_8_us r 2 h9)
    (cut2_10_8_7s r h6)
    (cut7_9_z_10p r 2 h14)
    (cut7_8_z_9p r 2 h13)
    (cut7_2_z_8s r 2 h8)
    (cut7_10_z_us r 2 7 h10)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)

theorem seed29621 (r : Model) : Yes (asgn r) (seeds 29621) :=
  moveClause r 29621 (sparseMask 0xd101bd02c204d8087309910a4d0ac3318f319331ef3227327d32933875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAlt r.q 9 8 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h14)
    (cut8_1_9_up r 3 h13)
    (cut8_10_9_up r 1)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h6)
    (cut3_1_8_us r 3 h10)
    (cut3_10_8_us r 1 h7)
    (cut1_9_z_10s r 3 h8)
    (cut1_8_z_9s r 3 h9)
    (cut1_3_z_8s r 3 h11)
    (cut1_10_z_us r 3 1 h12)
    (cut10_9_z_up r 1 10)
    (cut10_8_z_up r 1 9)
    (cut10_3_z_up r 1 8)
    (cut10_1_z_up r 1 3)

theorem seed29622 (r : Model) : Yes (asgn r) (seeds 29622) :=
  moveClause r 29622 (sparseMask 0xd101bd03d004d80873099d0ab30ad13191319531f13229327d32933875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq621 r) rfl
  fiveTestAlt r.q 9 8 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h14)
    (cut8_2_9_up r 3 h13)
    (cut8_10_9_up r 2)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h6)
    (cut3_2_8_us r 3 h10)
    (cut3_10_8_us r 2 h7)
    (cut2_9_z_10s r 3 h8)
    (cut2_8_z_9s r 3 h9)
    (cut2_3_z_8s r 3 h11)
    (cut2_10_z_us r 3 2 h12)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_3_z_up r 2 8)
    (cut10_2_z_up r 2 3)

theorem seed29623 (r : Model) : Yes (asgn r) (seeds 29623) :=
  moveClause r 29623 (sparseMask 0xd101bd04d806c00873097109bf0aed326f327132933383339b35b53875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7174 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 9 8 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h13)
    (cut8_5_9_up r 3 h14)
    (cut8_10_9_up r 5)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h9)
    (cut3_5_8_us r 3 h11)
    (cut3_10_8_5s r h6)
    (cut5_9_z_10s r 3 h7)
    (cut5_8_z_9s r 3 h8)
    (cut5_3_z_8s r 3 h10)
    (cut5_10_z_us r 3 5 h12)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)

theorem seed29624 (r : Model) : Yes (asgn r) (seeds 29624) :=
  moveClause r 29624 (sparseMask 0x1a301bd041304d806c0097109bf0aed326f327132933383339b35b53875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7174 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAdj r.q 9 8 3 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h13)
    (cut8_5_9_up r 3 h14)
    (cut8_10_9_up r 5)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h9)
    (cut3_5_8_us r 3 h11)
    (cut3_10_8_5s r h6)
    (cut5_9_z_10s r 3 h7)
    (cut5_8_z_9s r 3 h8)
    (cut5_3_z_8s r 3 h10)
    (cut5_10_z_us r 3 5 h12)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)

theorem seed29625 (r : Model) : Yes (asgn r) (seeds 29625) :=
  moveClause r 29625 (sparseMask 0xd101bd04d807900873097509c70af932733275329333ff341136b13875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTestAlt r.q 9 8 3 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h13)
    (cut8_6_9_up r 3 h14)
    (cut8_10_9_up r 6)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h9)
    (cut3_6_8_us r 3 h11)
    (cut3_10_8_6s r h6)
    (cut6_9_z_10s r 3 h7)
    (cut6_8_z_9s r 3 h8)
    (cut6_3_z_8s r 3 h10)
    (cut6_10_z_us r 3 6 h12)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)

theorem seed29626 (r : Model) : Yes (asgn r) (seeds 29626) :=
  moveClause r 29626 (sparseMask 0xd101bd04d8084a087308ee0966097909cd0b0332773279329337a13875) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq621 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 9 8 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_3_10_up r 8)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)
    (cut8_9_z_10p r 9)
    (cut8_3_9_up r 8 h11)
    (cut8_7_9_up r 3 h12)
    (cut8_10_9_up r 7)
    (cut3_9_8_10s r h5)
    (cut3_8_z_9s r 8 h7)
    (cut3_7_8_us r 3 h9)
    (cut3_10_8_7s r h6)
    (cut7_9_z_10p r 3 h14)
    (cut7_8_z_9p r 3 h13)
    (cut7_3_z_8s r 3 h8)
    (cut7_10_z_us r 3 7 h10)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)

theorem seed29627 (r : Model) : Yes (asgn r) (seeds 29627) :=
  moveClause r 29627 (sparseMask 0x1a301aa01bd051b05da098509fd0ccb30c330c531b731f332e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 9 8 4 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_0_10_up r 4)
    (cut9_10_z_up r 10 0)
    (cut8_9_z_10p r 9)
    (cut8_4_9_up r 8 h14)
    (cut8_0_9_up r 4 h13)
    (cut8_10_9_up r 0)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h6)
    (cut4_0_8_us r 4 h10)
    (cut4_10_8_us r 0 h7)
    (cut0_9_z_10s r 4 h8)
    (cut0_8_z_9s r 4 h9)
    (cut0_4_z_8s r 4 h11)
    (cut0_10_z_us r 4 0 h12)
    (cut10_9_z_up r 0 10)
    (cut10_8_z_up r 0 9)
    (cut10_4_z_up r 0 8)
    (cut10_0_z_up r 0 4)

theorem seed29628 (r : Model) : Yes (asgn r) (seeds 29628) :=
  moveClause r 29628 (sparseMask 0x1a301bd02c2051b05da09910a4d0b253197319b31ef322732e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTestAdj r.q 9 8 4 1 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut8_9_z_10p r 9)
    (cut8_4_9_up r 8 h14)
    (cut8_1_9_up r 4 h13)
    (cut8_10_9_up r 1)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h6)
    (cut4_1_8_us r 4 h10)
    (cut4_10_8_us r 1 h7)
    (cut1_9_z_10s r 4 h8)
    (cut1_8_z_9s r 4 h9)
    (cut1_4_z_8s r 4 h11)
    (cut1_10_z_us r 4 1 h12)
    (cut10_9_z_up r 1 10)
    (cut10_8_z_up r 1 9)
    (cut10_4_z_up r 1 8)
    (cut10_1_z_up r 1 4)

theorem seed29629 (r : Model) : Yes (asgn r) (seeds 29629) :=
  moveClause r 29629 (sparseMask 0x1a301bd051b05da084a08ee0966097909cd0b6332db32dd32ef37cd388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAdj r.q 9 8 4 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)
    (cut8_9_z_10p r 9)
    (cut8_4_9_up r 8 h11)
    (cut8_7_9_up r 4 h12)
    (cut8_10_9_up r 7)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h7)
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h6)
    (cut7_9_z_10p r 4 h14)
    (cut7_8_z_9p r 4 h13)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h10)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed29630 (r : Model) : Yes (asgn r) (seeds 29630) :=
  moveClause r 29630 (sparseMask 0x13901bd02f303d006c008730ab3310d31a131a533733383357f3591389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7147 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 9 8 5 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h14)
    (cut8_2_9_up r 5 h13)
    (cut8_10_9_up r 2)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)
    (cut5_2_8_us r 5 h10)
    (cut5_10_8_us r 2 h9)
    (cut2_9_5_10s r h6)
    (cut2_8_5_9s r h7)
    (cut2_5_z_8s r 5 h11)
    (cut2_10_5_us r 2 h12)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_5_z_up r 2 8)
    (cut10_2_z_up r 2 5)

theorem seed29631 (r : Model) : Yes (asgn r) (seeds 29631) :=
  moveClause r 29631 (sparseMask 0x13901bd040104d806c008730b15323b326f32713373338335bf35cd389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq7179 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 9 8 5 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h14)
    (cut8_3_9_up r 5 h13)
    (cut8_10_9_up r 3)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h9)
    (cut3_9_5_10s r h6)
    (cut3_8_5_9s r h7)
    (cut3_5_z_8s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_5_z_up r 3 8)
    (cut10_3_z_up r 3 5)

theorem seed29632 (r : Model) : Yes (asgn r) (seeds 29632) :=
  moveClause r 29632 (sparseMask 0x3d01a301aa01bd06f30790095c0ccb3133313b314933ef33f533ff3401) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6956 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6947 r) rfl
  let h9 := neg h (eq6608 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := pos h (eq214 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1199 r) rfl
  fiveTestAdj r.q 9 8 6 0 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_6_10_up r 8)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)
    (cut8_9_z_10p r 9)
    (cut8_6_9_up r 8 h13)
    (cut8_0_9_up r 6 h12)
    (cut8_10_9_up r 0)
    (cut6_9_8_10p r h14)
    (cut6_8_z_9s r 8 h6)
    (cut6_0_8_us r 6 h10)
    (cut6_10_8_us r 0 h7)
    (cut0_9_6_10s r h5)
    (cut0_8_6_9s r h8)
    (cut0_6_z_8s r 6 h11)
    (cut0_10_6_us r 0 h9)
    (cut10_9_z_up r 0 10)
    (cut10_8_z_up r 0 9)
    (cut10_6_z_up r 0 8)
    (cut10_0_z_up r 0 6)

theorem seed29633 (r : Model) : Yes (asgn r) (seeds 29633) :=
  moveClause r 29633 (sparseMask 0x18301bd02ff03d0084a087308ee09cc0ab3318b31b131b5377b3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7401 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6660 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := pos h (eq489 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 9 8 7 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h11)
    (cut8_2_9_up r 7 h10)
    (cut8_10_9_up r 2)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h12)
    (cut7_2_8_us r 7 h7)
    (cut7_10_8_up r 2 h13)
    (cut2_9_7_10s r h5)
    (cut2_8_7_9s r h6)
    (cut2_7_z_8s r 7 h8)
    (cut2_10_7_us r 2 h9)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_7_z_up r 2 8)
    (cut10_2_z_up r 2 7)

theorem seed29634 (r : Model) : Yes (asgn r) (seeds 29634) :=
  moveClause r 29634 (sparseMask 0x18301bd040d04d8084a087308ee09cc0b1532653277327937af37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 9 8 7 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h11)
    (cut8_3_9_up r 7 h10)
    (cut8_10_9_up r 3)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h12)
    (cut7_3_8_us r 7 h7)
    (cut7_10_8_up r 3 h13)
    (cut3_9_7_10s r h5)
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h8)
    (cut3_10_7_us r 3 h9)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)

theorem seed29635 (r : Model) : Yes (asgn r) (seeds 29635) :=
  moveClause r 29635 (sparseMask 0x1f01c002230281029902d40331038f03a703e2063d0655069b06d006e7076f079e0901096109e109e30a8b309f30a130a530a730e330e530fd3105313f31413143314533473349) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6863 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6526 r) rfl
  let h18 := neg h (eq6524 r) rfl
  let h19 := neg h (eq6523 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq847 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq800 r) rfl
  let h25 := neg h (eq469 r) rfl
  let h26 := neg h (eq457 r) rfl
  let h27 := neg h (eq410 r) rfl
  let h28 := neg h (eq334 r) rfl
  let h29 := neg h (eq322 r) rfl
  let h30 := neg h (eq275 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq498 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 0 1 2 5 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h19)
    (cut0_2_9_us r 1 h18)
    (cut0_5_9_us r 2 h13)
    (cut0_6_9_5s r h7)
    (cut0_9_z_6s r 9 h11)
    (cut1_0_z_9s r 0 h17)
    (cut1_2_z_us r 0 1 h27)
    (cut1_5_z_us r 0 2 h24)
    (cut1_6_z_5s r 0 h15)
    (cut1_9_z_6s r 0 h10)
    (cut2_0_z_9s r 1 h16)
    (cut2_1_z_us r 1 0 h30)
    (cut2_5_z_us r 1 2 h23)
    (cut2_6_z_5s r 1 h14)
    (cut2_9_z_6s r 1 h9)
    (cut5_0_z_9s r 2 h12)
    (cut5_1_z_us r 2 0 h29)
    (cut5_2_z_us r 2 1 h26)
    (cut5_6_z_us r 2 5 h21)
    (cut5_9_z_6s r 2 h6)
    (cut6_0_z_9s r 5 h8)
    (cut6_1_z_us r 5 0 h28)
    (cut6_2_z_us r 5 1 h25)
    (cut6_5_z_us r 5 2 h22)
    (cut6_9_z_us r 5 6 h20)
    (cut9_0_z_up r 6 9 h31)
    (cut9_1_z_up r 6 0 h32)
    (cut9_2_z_up r 6 1 h33)
    (cut9_5_z_up r 6 2 h34)
    (cut9_6_z_up r 6 5 h35)

theorem seed29636 (r : Model) : Yes (asgn r) (seeds 29636) :=
  moveClause r 29636 (sparseMask 0x1f01c00223029902d4033103a703e20609069b06d00719072f076f079e08fd096109e109e30a97309f30a130a530a730ff310131033121312331253127313d3145334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq6935 r) rfl
  let h7 := neg h (eq6934 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6602 r) rfl
  let h11 := neg h (eq6591 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq6571 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq6523 r) rfl
  let h22 := neg h (eq1202 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq921 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq410 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq275 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq498 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 0 1 2 6 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h21)
    (cut0_2_9_us r 1 h20)
    (cut0_6_9_us r 2 h10)
    (cut0_5_9_6s r h7)
    (cut0_9_z_5s r 9 h17)
    (cut1_0_z_9s r 0 h19)
    (cut1_2_z_us r 0 1 h28)
    (cut1_6_z_us r 0 2 h25)
    (cut1_5_z_6s r 0 h14)
    (cut1_9_z_5s r 0 h16)
    (cut2_0_z_9s r 1 h18)
    (cut2_1_z_us r 1 0 h30)
    (cut2_6_z_us r 1 2 h24)
    (cut2_5_z_6s r 1 h13)
    (cut2_9_z_5s r 1 h15)
    (cut6_0_z_9s r 2 h9)
    (cut6_1_z_us r 2 0 h29)
    (cut6_2_z_us r 2 1 h27)
    (cut6_5_z_us r 2 6 h26)
    (cut6_9_z_us r 2 5 h22)
    (cut5_0_6_9s r h6)
    (cut5_1_6_us r 0 h12)
    (cut5_2_6_us r 1 h11)
    (cut5_6_z_us r 6 2 h23)
    (cut5_9_6_us r 5 h8)
    (cut9_0_z_up r 5 9 h31)
    (cut9_1_z_up r 5 0 h32)
    (cut9_2_z_up r 5 1 h33)
    (cut9_6_z_up r 5 2 h35)
    (cut9_5_z_up r 5 6 h34)

theorem seed29637 (r : Model) : Yes (asgn r) (seeds 29637) :=
  moveClause r 29637 (sparseMask 0x1f01aa01c0022302c302d4033103d103e206f30791079e088f08a108e308f60901096e09e109e30aa9309f30a130a530a7313f3141314331a731a931ab31ad31b733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7018 r) rfl
  let h7 := neg h (eq7017 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq1106 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq490 r) rfl
  let h26 := neg h (eq410 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq275 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 1 2 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_2_9_us r 1 h19)
    (cut0_8_9_us r 2 h9)
    (cut0_6_9_8s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut1_0_z_9s r 0 h18)
    (cut1_2_z_us r 0 1 h26)
    (cut1_8_z_us r 0 2 h23)
    (cut1_6_z_8s r 0 h13)
    (cut1_9_z_6s r 0 h15)
    (cut2_0_z_9s r 1 h17)
    (cut2_1_z_us r 1 0 h28)
    (cut2_8_z_us r 1 2 h22)
    (cut2_6_z_8s r 1 h12)
    (cut2_9_z_6s r 1 h14)
    (cut8_0_z_9p r 2 h29)
    (cut8_1_z_us r 2 0 h27)
    (cut8_2_z_us r 2 1 h25)
    (cut8_6_z_us r 2 8 h24)
    (cut8_9_z_up r 2 6 h35)
    (cut6_0_8_9s r h6)
    (cut6_1_8_us r 0 h11)
    (cut6_2_8_us r 1 h10)
    (cut6_8_z_us r 8 2 h21)
    (cut6_9_8_us r 6 h8)
    (cut9_0_z_up r 6 9 h30)
    (cut9_1_z_up r 6 0 h31)
    (cut9_2_z_up r 6 1 h32)
    (cut9_8_z_up r 6 2 h34)
    (cut9_6_z_up r 6 8 h33)

theorem seed29638 (r : Model) : Yes (asgn r) (seeds 29638) :=
  moveClause r 29638 (sparseMask 0x1901ab01c0022302c302d4033103d103e206f90790079e086908f60921092f0961096e09e109e30aaf309330953099309b31353137313931b931df31e131e331e533ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7018 r) rfl
  let h7 := neg h (eq7017 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6520 r) rfl
  let h19 := neg h (eq6518 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq410 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq275 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 1 2 9 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_8_us r 0 h20)
    (cut0_2_8_us r 1 h19)
    (cut0_9_8_us r 2 h13)
    (cut0_6_8_9s r h7)
    (cut0_8_z_6s r 8 h16)
    (cut1_0_z_8s r 0 h18)
    (cut1_2_z_us r 0 1 h25)
    (cut1_9_z_us r 0 2 h23)
    (cut1_6_z_9s r 0 h12)
    (cut1_8_z_6s r 0 h15)
    (cut2_0_z_8s r 1 h17)
    (cut2_1_z_us r 1 0 h27)
    (cut2_9_z_us r 1 2 h22)
    (cut2_6_z_9s r 1 h11)
    (cut2_8_z_6s r 1 h14)
    (cut9_0_z_up r 2 8 h29)
    (cut9_1_z_up r 2 0 h30)
    (cut9_2_z_up r 2 1 h31)
    (cut9_6_z_up r 2 9 h33)
    (cut9_8_z_up r 2 6 h34)
    (cut6_0_9_8s r h6)
    (cut6_1_9_us r 0 h10)
    (cut6_2_9_us r 1 h9)
    (cut6_9_z_us r 9 2 h21)
    (cut6_8_9_us r 6 h8)
    (cut8_0_z_us r 6 8 h28)
    (cut8_1_z_us r 6 0 h26)
    (cut8_2_z_us r 6 1 h24)
    (cut8_9_z_up r 6 2 h35)
    (cut8_6_z_9p r 6 h32)

theorem seed29639 (r : Model) : Yes (asgn r) (seeds 29639) :=
  moveClause r 29639 (sparseMask 0x25022302d4033103e206f9079e0921092f0961097509e109e30aaf30ab30ad30b130b33149314b314d31df31e131e331e531f33403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq410 r) rfl
  let h25 := neg h (eq275 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 1 2 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_2_10_us r 1 h19)
    (cut0_9_10_us r 2 h9)
    (cut0_6_10_9s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut1_0_z_10s r 0 h18)
    (cut1_2_z_us r 0 1 h24)
    (cut1_9_z_us r 0 2 h23)
    (cut1_6_z_9s r 0 h13)
    (cut1_10_z_6s r 0 h15)
    (cut2_0_z_10s r 1 h17)
    (cut2_1_z_us r 1 0 h25)
    (cut2_9_z_us r 1 2 h22)
    (cut2_6_z_9s r 1 h12)
    (cut2_10_z_6s r 1 h14)
    (cut9_0_z_10p r 2)
    (cut9_1_z_up r 2 0 h26)
    (cut9_2_z_up r 2 1 h27)
    (cut9_6_z_up r 2 9 h28)
    (cut9_10_z_up r 2 6)
    (cut6_0_9_10s r h6)
    (cut6_1_9_us r 0 h11)
    (cut6_2_9_us r 1 h10)
    (cut6_9_z_us r 9 2 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_2_z_up r 6 1)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)

theorem seed29640 (r : Model) : Yes (asgn r) (seeds 29640) :=
  moveClause r 29640 (sparseMask 0x250186022302d4033103e207c108560921092f0969097909ca09e109e30aaf30ab30ad30b130b331873189318b31e731e931eb31ed31f3349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7035 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := neg h (eq1170 r) rfl
  let h22 := neg h (eq410 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 1 2 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h18)
    (cut0_2_10_us r 1 h17)
    (cut0_9_10_us r 2 h7)
    (cut0_7_10_9s r h6)
    (cut0_10_z_7s r 10 h14)
    (cut1_0_z_10s r 0 h16)
    (cut1_2_z_us r 0 1 h22)
    (cut1_9_z_us r 0 2 h21)
    (cut1_7_z_9s r 0 h11)
    (cut1_10_z_7s r 0 h13)
    (cut2_0_z_10s r 1 h15)
    (cut2_1_z_us r 1 0 h23)
    (cut2_9_z_us r 1 2 h20)
    (cut2_7_z_9s r 1 h10)
    (cut2_10_z_7s r 1 h12)
    (cut9_0_z_10p r 2)
    (cut9_1_z_up r 2 0 h25)
    (cut9_2_z_up r 2 1 h26)
    (cut9_7_z_up r 2 9 h27)
    (cut9_10_z_up r 2 7)
    (cut7_0_9_10p r h24)
    (cut7_1_9_us r 0 h9)
    (cut7_2_9_us r 1 h8)
    (cut7_9_z_us r 9 2 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_2_z_up r 7 1)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed29641 (r : Model) : Yes (asgn r) (seeds 29641) :=
  moveClause r 29641 (sparseMask 0x1f01c0022302d4033103e2062108fd0991099d09bf09e109e30ab3309f30a130a530a730ff3101310331f5320b320d320f3211339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq410 r) rfl
  let h25 := neg h (eq275 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq498 r) rfl
  sixTest r.q 0 1 2 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_2_9_us r 1 h19)
    (cut0_10_9_us r 2 h13)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut1_0_z_9s r 0 h18)
    (cut1_2_z_us r 0 1 h24)
    (cut1_10_z_us r 0 2 h23)
    (cut1_5_z_10s r 0 h12)
    (cut1_9_z_5s r 0 h15)
    (cut2_0_z_9s r 1 h17)
    (cut2_1_z_us r 1 0 h25)
    (cut2_10_z_us r 1 2 h22)
    (cut2_5_z_10s r 1 h11)
    (cut2_9_z_5s r 1 h14)
    (cut10_0_z_up r 2 9)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_0_10_9s r h6)
    (cut5_1_10_us r 0 h10)
    (cut5_2_10_us r 1 h9)
    (cut5_10_z_us r 10 2 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_1_z_up r 5 0 h27)
    (cut9_2_z_up r 5 1 h28)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed29642 (r : Model) : Yes (asgn r) (seeds 29642) :=
  moveClause r 29642 (sparseMask 0x1f01c0022302d4033103e206ff09010991099d09c709e109e30ab3309f30a130a530a7313f3141314331f532133215321732193411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq410 r) rfl
  let h25 := neg h (eq275 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq498 r) rfl
  sixTest r.q 0 1 2 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_2_9_us r 1 h19)
    (cut0_10_9_us r 2 h13)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut1_0_z_9s r 0 h18)
    (cut1_2_z_us r 0 1 h24)
    (cut1_10_z_us r 0 2 h23)
    (cut1_6_z_10s r 0 h12)
    (cut1_9_z_6s r 0 h15)
    (cut2_0_z_9s r 1 h17)
    (cut2_1_z_us r 1 0 h25)
    (cut2_10_z_us r 1 2 h22)
    (cut2_6_z_10s r 1 h11)
    (cut2_9_z_6s r 1 h14)
    (cut10_0_z_up r 2 9)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut6_0_10_9s r h6)
    (cut6_1_10_us r 0 h10)
    (cut6_2_10_us r 1 h9)
    (cut6_10_z_us r 10 2 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_1_z_up r 6 0 h27)
    (cut9_2_z_up r 6 1 h28)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)

theorem seed29643 (r : Model) : Yes (asgn r) (seeds 29643) :=
  moveClause r 29643 (sparseMask 0x25024502af043f04c5060f06af07df0807082d097109cd09e109f90b0330ab30af30b130b53109310b316131653185318d323b3259325b335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6576 r) rfl
  let h18 := neg h (eq6534 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6531 r) rfl
  let h21 := neg h (eq6529 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := neg h (eq545 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq292 r) rfl
  sixTest r.q 0 1 3 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h21)
    (cut0_3_10_us r 1 h20)
    (cut0_7_10_us r 3 h13)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h17)
    (cut1_0_z_10s r 0 h19)
    (cut1_3_z_us r 0 1 h28)
    (cut1_7_z_us r 0 3 h25)
    (cut1_5_z_7s r 0 h15)
    (cut1_10_z_5s r 0 h16)
    (cut3_0_z_10s r 1 h18)
    (cut3_1_z_us r 1 0 h30)
    (cut3_7_z_us r 1 3 h24)
    (cut3_5_z_7s r 1 h10)
    (cut3_10_z_5s r 1 h11)
    (cut7_0_z_10s r 3 h12)
    (cut7_1_z_us r 3 0 h29)
    (cut7_3_z_us r 3 1 h27)
    (cut7_5_z_us r 3 7 h26)
    (cut7_10_z_us r 3 5 h22)
    (cut5_0_7_10s r h6)
    (cut5_1_7_us r 0 h14)
    (cut5_3_7_us r 1 h9)
    (cut5_7_z_us r 7 3 h23)
    (cut5_10_7_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_3_z_up r 5 1)
    (cut10_7_z_up r 5 3)
    (cut10_5_z_up r 5 7)

theorem seed29644 (r : Model) : Yes (asgn r) (seeds 29644) :=
  moveClause r 29644 (sparseMask 0x2501a6024502c3043f04d9061506c1088f08b308d5097109d009e109f90b0b30ab30af30b130b53109310b319f31a331bf323b326f3271337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq545 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq292 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 1 3 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_3_10_us r 1 h19)
    (cut0_8_10_us r 3 h12)
    (cut0_5_10_8s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut1_0_z_10s r 0 h18)
    (cut1_3_z_us r 0 1 h26)
    (cut1_8_z_us r 0 3 h23)
    (cut1_5_z_8s r 0 h14)
    (cut1_10_z_5s r 0 h15)
    (cut3_0_z_10s r 1 h17)
    (cut3_1_z_us r 1 0 h28)
    (cut3_8_z_us r 1 3 h22)
    (cut3_5_z_8s r 1 h10)
    (cut3_10_z_5s r 1 h11)
    (cut8_0_z_10p r 3 h29)
    (cut8_1_z_us r 3 0 h27)
    (cut8_3_z_us r 3 1 h25)
    (cut8_5_z_us r 3 8 h24)
    (cut8_10_z_up r 3 5 h30)
    (cut5_0_8_10s r h6)
    (cut5_1_8_us r 0 h13)
    (cut5_3_8_us r 1 h9)
    (cut5_8_z_us r 8 3 h21)
    (cut5_10_8_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_3_z_up r 5 1)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed29645 (r : Model) : Yes (asgn r) (seeds 29645) :=
  moveClause r 29645 (sparseMask 0x25024502d4043f04ea061b06d00921093d0957097109e109f90b1130ab30af30b130b53109310b31d731db31f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 1 3 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_3_10_us r 1 h19)
    (cut0_9_10_us r 3 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut1_0_z_10s r 0 h18)
    (cut1_3_z_us r 0 1 h24)
    (cut1_9_z_us r 0 3 h23)
    (cut1_5_z_9s r 0 h14)
    (cut1_10_z_5s r 0 h15)
    (cut3_0_z_10s r 1 h17)
    (cut3_1_z_us r 1 0 h25)
    (cut3_9_z_us r 1 3 h22)
    (cut3_5_z_9s r 1 h10)
    (cut3_10_z_5s r 1 h11)
    (cut9_0_z_10p r 3)
    (cut9_1_z_up r 3 0 h26)
    (cut9_3_z_up r 3 1 h27)
    (cut9_5_z_up r 3 9 h28)
    (cut9_10_z_up r 3 5)
    (cut5_0_9_10s r h6)
    (cut5_1_9_us r 0 h13)
    (cut5_3_9_us r 1 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_3_z_up r 5 1)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed29646 (r : Model) : Yes (asgn r) (seeds 29646) :=
  moveClause r 29646 (sparseMask 0x25024502d4043f04ea06f9079e0921093d0961097509e109f90b1130ab30af30b130b53149314b31df31e331f3324f328b328d3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 1 3 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_3_10_us r 1 h19)
    (cut0_9_10_us r 3 h12)
    (cut0_6_10_9s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut1_0_z_10s r 0 h18)
    (cut1_3_z_us r 0 1 h24)
    (cut1_9_z_us r 0 3 h23)
    (cut1_6_z_9s r 0 h14)
    (cut1_10_z_6s r 0 h15)
    (cut3_0_z_10s r 1 h17)
    (cut3_1_z_us r 1 0 h25)
    (cut3_9_z_us r 1 3 h22)
    (cut3_6_z_9s r 1 h10)
    (cut3_10_z_6s r 1 h11)
    (cut9_0_z_10p r 3)
    (cut9_1_z_up r 3 0 h26)
    (cut9_3_z_up r 3 1 h27)
    (cut9_6_z_up r 3 9 h28)
    (cut9_10_z_up r 3 6)
    (cut6_0_9_10s r h6)
    (cut6_1_9_us r 0 h13)
    (cut6_3_9_us r 1 h9)
    (cut6_9_z_us r 9 3 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_3_z_up r 6 1)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)

theorem seed29647 (r : Model) : Yes (asgn r) (seeds 29647) :=
  moveClause r 29647 (sparseMask 0x1f01c0024502d4043f04ea062108fd099109a909bf09e109f90b15309f30a330a530a930ff310131f5320b320f3239329f32a1339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 1 3 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_3_9_us r 1 h19)
    (cut0_10_9_us r 3 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut1_0_z_9s r 0 h18)
    (cut1_3_z_us r 0 1 h24)
    (cut1_10_z_us r 0 3 h23)
    (cut1_5_z_10s r 0 h13)
    (cut1_9_z_5s r 0 h15)
    (cut3_0_z_9s r 1 h17)
    (cut3_1_z_us r 1 0 h25)
    (cut3_10_z_us r 1 3 h22)
    (cut3_5_z_10s r 1 h10)
    (cut3_9_z_5s r 1 h11)
    (cut10_0_z_up r 3 9)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_0_10_9s r h6)
    (cut5_1_10_us r 0 h12)
    (cut5_3_10_us r 1 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_1_z_up r 5 0 h27)
    (cut9_3_z_up r 5 1 h28)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed29648 (r : Model) : Yes (asgn r) (seeds 29648) :=
  moveClause r 29648 (sparseMask 0x1f01c0024502d4043f04ea06ff0901099109a909c709e109f90b15309f30a330a530a9313f314131f532133217324d32a332a53411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 1 3 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_3_9_us r 1 h19)
    (cut0_10_9_us r 3 h14)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut1_0_z_9s r 0 h18)
    (cut1_3_z_us r 0 1 h24)
    (cut1_10_z_us r 0 3 h23)
    (cut1_6_z_10s r 0 h13)
    (cut1_9_z_6s r 0 h15)
    (cut3_0_z_9s r 1 h17)
    (cut3_1_z_us r 1 0 h25)
    (cut3_10_z_us r 1 3 h22)
    (cut3_6_z_10s r 1 h10)
    (cut3_9_z_6s r 1 h11)
    (cut10_0_z_up r 3 9)
    (cut10_1_z_up r 3 0)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_0_10_9s r h6)
    (cut6_1_10_us r 0 h12)
    (cut6_3_10_us r 1 h9)
    (cut6_10_z_us r 10 3 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_1_z_up r 6 0 h27)
    (cut9_3_z_up r 6 1 h28)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed29649 (r : Model) : Yes (asgn r) (seeds 29649) :=
  moveClause r 29649 (sparseMask 0x25026702d4054705ec061b06d00921094b0957097109e10a0d0b7130ab30b130cb30cd3109310b31d731db31f332b732e332e5338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 1 4 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_4_10_us r 1 h18)
    (cut0_9_10_us r 4 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut1_0_z_10s r 0 h19)
    (cut1_4_z_us r 0 1 h24)
    (cut1_9_z_us r 0 4 h23)
    (cut1_5_z_9s r 0 h14)
    (cut1_10_z_5s r 0 h15)
    (cut4_0_z_10s r 1 h17)
    (cut4_1_z_us r 1 0 h25)
    (cut4_9_z_us r 1 4 h22)
    (cut4_5_z_9s r 1 h10)
    (cut4_10_z_5s r 1 h11)
    (cut9_0_z_10p r 4)
    (cut9_1_z_up r 4 0 h26)
    (cut9_4_z_up r 4 1 h27)
    (cut9_5_z_up r 4 9 h28)
    (cut9_10_z_up r 4 5)
    (cut5_0_9_10s r h6)
    (cut5_1_9_us r 0 h13)
    (cut5_4_9_us r 1 h9)
    (cut5_9_z_us r 9 4 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_4_z_up r 5 1)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)

theorem seed29650 (r : Model) : Yes (asgn r) (seeds 29650) :=
  moveClause r 29650 (sparseMask 0x1f01c0026702d4054705ec062108fd099109b509bf09e10a0d0b75309f30a530c730c930ff310131f5320b320f32b532f332f5339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 1 4 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_4_9_us r 1 h18)
    (cut0_10_9_us r 4 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut1_0_z_9s r 0 h19)
    (cut1_4_z_us r 0 1 h24)
    (cut1_10_z_us r 0 4 h23)
    (cut1_5_z_10s r 0 h13)
    (cut1_9_z_5s r 0 h15)
    (cut4_0_z_9s r 1 h17)
    (cut4_1_z_us r 1 0 h25)
    (cut4_10_z_us r 1 4 h22)
    (cut4_5_z_10s r 1 h10)
    (cut4_9_z_5s r 1 h11)
    (cut10_0_z_up r 4 9)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_0_10_9s r h6)
    (cut5_1_10_us r 0 h12)
    (cut5_4_10_us r 1 h9)
    (cut5_10_z_us r 10 4 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_1_z_up r 5 0 h27)
    (cut9_4_z_up r 5 1 h28)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed29651 (r : Model) : Yes (asgn r) (seeds 29651) :=
  moveClause r 29651 (sparseMask 0x1f01c0026702d4054705ec06ff0901099109b509c709e10a0d0b75309f30a530c730c9313f314131f53213321732c132f732f93411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 1 4 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_9_us r 0 h20)
    (cut0_4_9_us r 1 h18)
    (cut0_10_9_us r 4 h14)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut1_0_z_9s r 0 h19)
    (cut1_4_z_us r 0 1 h24)
    (cut1_10_z_us r 0 4 h23)
    (cut1_6_z_10s r 0 h13)
    (cut1_9_z_6s r 0 h15)
    (cut4_0_z_9s r 1 h17)
    (cut4_1_z_us r 1 0 h25)
    (cut4_10_z_us r 1 4 h22)
    (cut4_6_z_10s r 1 h10)
    (cut4_9_z_6s r 1 h11)
    (cut10_0_z_up r 4 9)
    (cut10_1_z_up r 4 0)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut6_0_10_9s r h6)
    (cut6_1_10_us r 0 h12)
    (cut6_4_10_us r 1 h9)
    (cut6_10_z_us r 10 4 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_1_z_up r 6 0 h27)
    (cut9_4_z_up r 6 1 h28)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)

theorem seed29652 (r : Model) : Yes (asgn r) (seeds 29652) :=
  moveClause r 29652 (sparseMask 0x25028102990509059905b1063d0685069b0719076f097509c709e10a1d0b5930ab30b130d730db3107310f31473149314b314f32af333b333d334d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6787 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq953 r) rfl
  let h23 := neg h (eq910 r) rfl
  let h24 := neg h (eq847 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq800 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq718 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 0 1 5 4 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_5_10_us r 1 h16)
    (cut0_4_10_5s r h9)
    (cut0_6_10_us r 4 h14)
    (cut0_10_z_6s r 10 h13)
    (cut1_0_z_10s r 0 h19)
    (cut1_5_z_us r 0 1 h26)
    (cut1_4_z_5s r 0 h18)
    (cut1_6_z_us r 0 4 h23)
    (cut1_10_z_6s r 0 h12)
    (cut5_0_z_10s r 1 h15)
    (cut5_1_z_us r 1 0 h30)
    (cut5_4_z_us r 1 5 h28)
    (cut5_6_z_us r 1 4 h22)
    (cut5_10_z_6s r 1 h7)
    (cut4_0_5_10s r h8)
    (cut4_1_5_us r 0 h17)
    (cut4_5_z_us r 5 1 h25)
    (cut4_6_5_us r 4 h10)
    (cut4_10_5_6s r h6)
    (cut6_0_z_10s r 4 h11)
    (cut6_1_z_us r 4 0 h29)
    (cut6_5_z_us r 4 1 h24)
    (cut6_4_z_us r 4 5 h27)
    (cut6_10_z_us r 4 6 h21)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_5_z_up r 6 1)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed29653 (r : Model) : Yes (asgn r) (seeds 29653) :=
  moveClause r 29653 (sparseMask 0x25029902af02f903a703bd0719072f078107df083d097909cd09e10a2b0aa130ab30b1312f3147314f318531873189318d323d323f33a933ab33e7365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6913 r) rfl
  let h9 := neg h (eq6912 r) rfl
  let h10 := neg h (eq6731 r) rfl
  let h11 := neg h (eq6730 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6595 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1009 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq910 r) rfl
  let h27 := neg h (eq480 r) rfl
  let h28 := neg h (eq469 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq334 r) rfl
  sixTest r.q 0 1 6 2 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_6_10_us r 1 h17)
    (cut0_2_10_6s r h9)
    (cut0_7_10_us r 2 h15)
    (cut0_10_z_7s r 10 h14)
    (cut1_0_z_10s r 0 h19)
    (cut1_6_z_us r 0 1 h26)
    (cut1_2_z_6s r 0 h11)
    (cut1_7_z_us r 0 2 h23)
    (cut1_10_z_7s r 0 h13)
    (cut6_0_z_10s r 1 h16)
    (cut6_1_z_us r 1 0 h30)
    (cut6_2_z_us r 1 6 h28)
    (cut6_7_z_us r 1 2 h22)
    (cut6_10_z_7s r 1 h7)
    (cut2_0_6_10s r h8)
    (cut2_1_6_us r 0 h10)
    (cut2_6_z_us r 6 1 h25)
    (cut2_7_6_us r 2 h18)
    (cut2_10_6_7s r h6)
    (cut7_0_z_10s r 2 h12)
    (cut7_1_z_us r 2 0 h29)
    (cut7_6_z_us r 2 1 h24)
    (cut7_2_z_us r 2 6 h27)
    (cut7_10_z_us r 2 7 h21)
    (cut10_0_z_up r 7 10)
    (cut10_1_z_up r 7 0)
    (cut10_6_z_up r 7 1)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)

theorem seed29654 (r : Model) : Yes (asgn r) (seeds 29654) :=
  moveClause r 29654 (sparseMask 0x2502810299050f05b1063d069b0719075b076f097109bf09c709e10a2b0b4d30ab30b131073109310b310f3119311d3147314f32b932bb33c933cb35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6929 r) rfl
  let h8 := neg h (eq6928 r) rfl
  let h9 := neg h (eq6793 r) rfl
  let h10 := neg h (eq6792 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6576 r) rfl
  let h18 := neg h (eq6575 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq730 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 0 1 6 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h20)
    (cut0_6_10_us r 1 h12)
    (cut0_4_10_6s r h8)
    (cut0_5_10_us r 4 h18)
    (cut0_10_z_5s r 10 h17)
    (cut1_0_z_10s r 0 h19)
    (cut1_6_z_us r 0 1 h25)
    (cut1_4_z_6s r 0 h14)
    (cut1_5_z_us r 0 4 h27)
    (cut1_10_z_5s r 0 h16)
    (cut6_0_z_10s r 1 h11)
    (cut6_1_z_us r 1 0 h29)
    (cut6_4_z_us r 1 6 h28)
    (cut6_5_z_us r 1 4 h26)
    (cut6_10_z_us r 1 5 h21)
    (cut4_0_6_10s r h7)
    (cut4_1_6_us r 0 h13)
    (cut4_6_z_us r 6 1 h24)
    (cut4_5_6_us r 4 h10)
    (cut4_10_6_5s r h6)
    (cut5_0_z_10s r 4 h15)
    (cut5_1_z_us r 4 0 h30)
    (cut5_6_z_us r 4 1 h23)
    (cut5_4_z_6s r 4 h9)
    (cut5_10_z_us r 4 5 h22)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_6_z_up r 5 1)
    (cut10_4_z_up r 5 6)
    (cut10_5_z_up r 5 4)

theorem seed29655 (r : Model) : Yes (asgn r) (seeds 29655) :=
  moveClause r 29655 (sparseMask 0x2501a602af02c3051505c705db07df081b084b088f08ef097d09cc09d009e10a370b6b30ab30b13159315d3185318d31bf31c131c332cd3433343537cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6618 r) rfl
  let h16 := neg h (eq6616 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1039 r) rfl
  let h23 := neg h (eq1009 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq345 r) rfl
  let h28 := pos h (eq212 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 1 7 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h18)
    (cut0_7_10_us r 1 h14)
    (cut0_4_10_7s r h8)
    (cut0_8_10_us r 4 h12)
    (cut0_10_z_8s r 10 h11)
    (cut1_0_z_10s r 0 h17)
    (cut1_7_z_us r 0 1 h23)
    (cut1_4_z_7s r 0 h16)
    (cut1_8_z_us r 0 4 h20)
    (cut1_10_z_8s r 0 h10)
    (cut7_0_z_10s r 1 h13)
    (cut7_1_z_us r 1 0 h27)
    (cut7_4_z_us r 1 7 h25)
    (cut7_8_z_us r 1 4 h19)
    (cut7_10_z_8p r 1 h29)
    (cut4_0_7_10s r h7)
    (cut4_1_7_us r 0 h15)
    (cut4_7_z_us r 7 1 h22)
    (cut4_8_7_us r 4 h9)
    (cut4_10_7_8s r h6)
    (cut8_0_z_10p r 4 h28)
    (cut8_1_z_us r 4 0 h26)
    (cut8_7_z_us r 4 1 h21)
    (cut8_4_z_us r 4 7 h24)
    (cut8_10_z_up r 4 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_1_z_up r 8 0)
    (cut10_7_z_up r 8 1)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed29656 (r : Model) : Yes (asgn r) (seeds 29656) :=
  moveClause r 29656 (sparseMask 0x2502af02d4051505c705ec07df081b085609210969098109ca09e10a370b7130ab30b13159315d3185318d31f331f531f732cf3433343537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6618 r) rfl
  let h16 := neg h (eq6616 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1009 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq345 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 1 7 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h18)
    (cut0_7_10_us r 1 h14)
    (cut0_4_10_7s r h8)
    (cut0_9_10_us r 4 h12)
    (cut0_10_z_9s r 10 h11)
    (cut1_0_z_10s r 0 h17)
    (cut1_7_z_us r 0 1 h22)
    (cut1_4_z_7s r 0 h16)
    (cut1_9_z_us r 0 4 h20)
    (cut1_10_z_9s r 0 h10)
    (cut7_0_z_10s r 1 h13)
    (cut7_1_z_us r 1 0 h24)
    (cut7_4_z_us r 1 7 h23)
    (cut7_9_z_us r 1 4 h19)
    (cut7_10_z_9p r 1 h28)
    (cut4_0_7_10s r h7)
    (cut4_1_7_us r 0 h15)
    (cut4_7_z_us r 7 1 h21)
    (cut4_9_7_us r 4 h9)
    (cut4_10_7_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_1_z_up r 4 0 h25)
    (cut9_7_z_up r 4 1 h27)
    (cut9_4_z_up r 4 7 h26)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_7_z_up r 9 1)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

theorem seed29657 (r : Model) : Yes (asgn r) (seeds 29657) :=
  moveClause r 29657 (sparseMask 0x2501a602c302d4051b05db05ec088f08c508f60921096e098109e10a410b7130ab30b13197319b31bf31f331f531f732df346f34713881) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq7012 r) rfl
  let h8 := neg h (eq7011 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6667 r) rfl
  let h14 := neg h (eq6649 r) rfl
  let h15 := neg h (eq6647 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6529 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := pos h (eq212 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  sixTest r.q 0 1 8 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_1_10_us r 0 h17)
    (cut0_8_10_us r 1 h13)
    (cut0_4_10_8s r h8)
    (cut0_9_10_us r 4 h12)
    (cut0_10_z_9s r 10 h11)
    (cut1_0_z_10s r 0 h16)
    (cut1_8_z_us r 0 1 h20)
    (cut1_4_z_8s r 0 h15)
    (cut1_9_z_us r 0 4 h18)
    (cut1_10_z_9s r 0 h10)
    (cut8_0_z_10p r 1 h23)
    (cut8_1_z_us r 1 0 h22)
    (cut8_4_z_us r 1 8 h21)
    (cut8_9_z_up r 1 4 h27)
    (cut8_10_z_9p r 1)
    (cut4_0_8_10s r h7)
    (cut4_1_8_us r 0 h14)
    (cut4_8_z_us r 8 1 h19)
    (cut4_9_8_us r 4 h9)
    (cut4_10_8_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_1_z_up r 4 0 h24)
    (cut9_8_z_up r 4 1 h26)
    (cut9_4_z_up r 4 8 h25)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_8_z_up r 9 1)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed29658 (r : Model) : Yes (asgn r) (seeds 29658) :=
  moveClause r 29658 (sparseMask 0x250223028102af0331038f03bd063d065506af07b1082d097909cd0a1d0a5d0a5f30ab30ad30b130b330ed30ef3107310f31873189318b318d335d335f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6874 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1048 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq800 r) rfl
  let h25 := neg h (eq480 r) rfl
  let h26 := neg h (eq457 r) rfl
  let h27 := neg h (eq410 r) rfl
  let h28 := neg h (eq345 r) rfl
  let h29 := neg h (eq322 r) rfl
  let h30 := neg h (eq275 r) rfl
  sixTest r.q 0 2 1 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h18)
    (cut0_1_10_us r 2 h19)
    (cut0_5_10_us r 1 h13)
    (cut0_7_10_5s r h7)
    (cut0_10_z_7s r 10 h11)
    (cut2_0_z_10s r 0 h16)
    (cut2_1_z_us r 0 2 h30)
    (cut2_5_z_us r 0 1 h23)
    (cut2_7_z_5s r 0 h14)
    (cut2_10_z_7s r 0 h9)
    (cut1_0_z_10s r 2 h17)
    (cut1_2_z_us r 2 0 h27)
    (cut1_5_z_us r 2 1 h24)
    (cut1_7_z_5s r 2 h15)
    (cut1_10_z_7s r 2 h10)
    (cut5_0_z_10s r 1 h12)
    (cut5_2_z_us r 1 0 h26)
    (cut5_1_z_us r 1 2 h29)
    (cut5_7_z_us r 1 5 h21)
    (cut5_10_z_7s r 1 h6)
    (cut7_0_z_10s r 5 h8)
    (cut7_2_z_us r 5 0 h25)
    (cut7_1_z_us r 5 2 h28)
    (cut7_5_z_us r 5 1 h22)
    (cut7_10_z_us r 5 7 h20)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_1_z_up r 7 2)
    (cut10_5_z_up r 7 1)
    (cut10_7_z_up r 7 5)

theorem seed29659 (r : Model) : Yes (asgn r) (seeds 29659) :=
  moveClause r 29659 (sparseMask 0x25022302af033103bd060f06af07df07f3082d097109cd0a370a5d0a5f30ab30ad30b130b33109310b310d31613163316531673185318d335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6623 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq6576 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq6529 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1019 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq480 r) rfl
  let h28 := neg h (eq410 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq275 r) rfl
  sixTest r.q 0 2 1 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_1_10_us r 2 h21)
    (cut0_7_10_us r 1 h10)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h17)
    (cut2_0_z_10s r 0 h18)
    (cut2_1_z_us r 0 2 h30)
    (cut2_7_z_us r 0 1 h24)
    (cut2_5_z_7s r 0 h13)
    (cut2_10_z_5s r 0 h15)
    (cut1_0_z_10s r 2 h19)
    (cut1_2_z_us r 2 0 h28)
    (cut1_7_z_us r 2 1 h25)
    (cut1_5_z_7s r 2 h14)
    (cut1_10_z_5s r 2 h16)
    (cut7_0_z_10s r 1 h9)
    (cut7_2_z_us r 1 0 h27)
    (cut7_1_z_us r 1 2 h29)
    (cut7_5_z_us r 1 7 h26)
    (cut7_10_z_us r 1 5 h22)
    (cut5_0_7_10s r h6)
    (cut5_2_7_us r 0 h11)
    (cut5_1_7_us r 2 h12)
    (cut5_7_z_us r 7 1 h23)
    (cut5_10_7_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_1_z_up r 5 2)
    (cut10_7_z_up r 5 1)
    (cut10_5_z_up r 5 7)

theorem seed29660 (r : Model) : Yes (asgn r) (seeds 29660) :=
  moveClause r 29660 (sparseMask 0x2501a6022302c3033103d1061506c1088f08a108d5097109d00a410a5d0a5f30ab30ad30b130b33109310b310d319f31a131a331a531bf337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1106 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq490 r) rfl
  let h26 := neg h (eq410 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq275 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 1 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_1_10_us r 2 h20)
    (cut0_8_10_us r 1 h9)
    (cut0_5_10_8s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h17)
    (cut2_1_z_us r 0 2 h28)
    (cut2_8_z_us r 0 1 h22)
    (cut2_5_z_8s r 0 h12)
    (cut2_10_z_5s r 0 h14)
    (cut1_0_z_10s r 2 h18)
    (cut1_2_z_us r 2 0 h26)
    (cut1_8_z_us r 2 1 h23)
    (cut1_5_z_8s r 2 h13)
    (cut1_10_z_5s r 2 h15)
    (cut8_0_z_10p r 1 h29)
    (cut8_2_z_us r 1 0 h25)
    (cut8_1_z_us r 1 2 h27)
    (cut8_5_z_us r 1 8 h24)
    (cut8_10_z_up r 1 5 h30)
    (cut5_0_8_10s r h6)
    (cut5_2_8_us r 0 h10)
    (cut5_1_8_us r 2 h11)
    (cut5_8_z_us r 8 1 h21)
    (cut5_10_8_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_1_z_up r 5 2)
    (cut10_8_z_up r 5 1)
    (cut10_5_z_up r 5 8)

theorem seed29661 (r : Model) : Yes (asgn r) (seeds 29661) :=
  moveClause r 29661 (sparseMask 0x25022302d4033103e2061b06d00921092f095709710a490a5d0a5f30ab30ad30b130b33109310b310d31d731d931db31dd31f3338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq410 r) rfl
  let h25 := neg h (eq275 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 2 1 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_1_10_us r 2 h20)
    (cut0_9_10_us r 1 h9)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h17)
    (cut2_1_z_us r 0 2 h25)
    (cut2_9_z_us r 0 1 h22)
    (cut2_5_z_9s r 0 h12)
    (cut2_10_z_5s r 0 h14)
    (cut1_0_z_10s r 2 h18)
    (cut1_2_z_us r 2 0 h24)
    (cut1_9_z_us r 2 1 h23)
    (cut1_5_z_9s r 2 h13)
    (cut1_10_z_5s r 2 h15)
    (cut9_0_z_10p r 1)
    (cut9_2_z_up r 1 0 h27)
    (cut9_1_z_up r 1 2 h26)
    (cut9_5_z_up r 1 9 h28)
    (cut9_10_z_up r 1 5)
    (cut5_0_9_10s r h6)
    (cut5_2_9_us r 0 h10)
    (cut5_1_9_us r 2 h11)
    (cut5_9_z_us r 9 1 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_1_z_up r 5 2)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)

theorem seed29662 (r : Model) : Yes (asgn r) (seeds 29662) :=
  moveClause r 29662 (sparseMask 0x1f01c0022302d4033103e2062108fd0991099d09bf0a4d0a5d0a5f309f30a130a530a730ff3101310331f5320b320d320f3211339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1232 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq410 r) rfl
  let h25 := neg h (eq275 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq498 r) rfl
  sixTest r.q 0 2 1 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h19)
    (cut0_1_9_us r 2 h20)
    (cut0_10_9_us r 1 h13)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut2_0_z_9s r 0 h17)
    (cut2_1_z_us r 0 2 h25)
    (cut2_10_z_us r 0 1 h22)
    (cut2_5_z_10s r 0 h11)
    (cut2_9_z_5s r 0 h14)
    (cut1_0_z_9s r 2 h18)
    (cut1_2_z_us r 2 0 h24)
    (cut1_10_z_us r 2 1 h23)
    (cut1_5_z_10s r 2 h12)
    (cut1_9_z_5s r 2 h15)
    (cut10_0_z_up r 1 9)
    (cut10_2_z_up r 1 0)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut5_0_10_9s r h6)
    (cut5_2_10_us r 0 h9)
    (cut5_1_10_us r 2 h10)
    (cut5_10_z_us r 10 1 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_2_z_up r 5 0 h28)
    (cut9_1_z_up r 5 2 h27)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)

theorem seed29663 (r : Model) : Yes (asgn r) (seeds 29663) :=
  moveClause r 29663 (sparseMask 0x1f01c0022302c002d4033103ce03e2087909090991099d09d00a4d0a5d0a5f309f30a130a530a731b931bb31bd31f53223322534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq6523 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq353 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq488 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 1 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h15)
    (cut0_1_9_us r 2 h16)
    (cut0_10_9_us r 1 h9)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut2_0_z_9s r 0 h13)
    (cut2_1_z_us r 0 2 h20)
    (cut2_10_z_us r 0 1 h17)
    (cut2_8_z_10s r 0 h7)
    (cut2_9_z_8s r 0 h10)
    (cut1_0_z_9s r 2 h14)
    (cut1_2_z_us r 2 0 h19)
    (cut1_10_z_us r 2 1 h18)
    (cut1_8_z_10s r 2 h8)
    (cut1_9_z_8s r 2 h11)
    (cut10_0_z_up r 1 9)
    (cut10_2_z_up r 1 0)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut8_0_10_9p r )
    (cut8_2_10_up r 0 h24)
    (cut8_1_10_up r 2 h22)
    (cut8_10_z_up r 10 1 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_2_z_up r 8 0 h25)
    (cut9_1_z_up r 8 2 h23)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)

theorem seed29664 (r : Model) : Yes (asgn r) (seeds 29664) :=
  moveClause r 29664 (sparseMask 0x25035303bd03e2045b04c504ea07f30807085609050969098109ca0a5d0a6d0b0330ad30af30b330b531813185318d31f531f9326332953455) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6534 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6531 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq559 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq427 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 2 3 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h17)
    (cut0_3_10_us r 2 h16)
    (cut0_7_10_us r 3 h12)
    (cut0_9_10_7s r h6)
    (cut0_10_z_9s r 10 h10)
    (cut2_0_z_10s r 0 h15)
    (cut2_3_z_us r 0 2 h22)
    (cut2_7_z_us r 0 3 h20)
    (cut2_9_z_7s r 0 h13)
    (cut2_10_z_9s r 0 h9)
    (cut3_0_z_10s r 2 h14)
    (cut3_2_z_us r 2 0 h24)
    (cut3_7_z_us r 2 3 h19)
    (cut3_9_z_7s r 2 h8)
    (cut3_10_z_9s r 2 h7)
    (cut7_0_z_10s r 3 h11)
    (cut7_2_z_us r 3 0 h23)
    (cut7_3_z_us r 3 2 h21)
    (cut7_9_z_us r 3 7 h18)
    (cut7_10_z_9p r 3 h28)
    (cut9_0_z_10p r 7)
    (cut9_2_z_up r 7 0 h25)
    (cut9_3_z_up r 7 2 h26)
    (cut9_7_z_up r 7 3 h27)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_3_z_up r 9 2)
    (cut10_7_z_up r 9 3)
    (cut10_9_z_up r 9 7)

theorem seed29665 (r : Model) : Yes (asgn r) (seeds 29665) :=
  moveClause r 29665 (sparseMask 0x2501a6035303d1045b04d9061506c108a108b308d5097109d00a5d0a6d0b0b30ad30af30b330b53109310d31a131a531bf323b326f3271337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq559 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq427 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 3 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_3_10_us r 2 h19)
    (cut0_8_10_us r 3 h12)
    (cut0_5_10_8s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h18)
    (cut2_3_z_us r 0 2 h26)
    (cut2_8_z_us r 0 3 h23)
    (cut2_5_z_8s r 0 h14)
    (cut2_10_z_5s r 0 h15)
    (cut3_0_z_10s r 2 h17)
    (cut3_2_z_us r 2 0 h28)
    (cut3_8_z_us r 2 3 h22)
    (cut3_5_z_8s r 2 h10)
    (cut3_10_z_5s r 2 h11)
    (cut8_0_z_10p r 3 h29)
    (cut8_2_z_us r 3 0 h27)
    (cut8_3_z_us r 3 2 h25)
    (cut8_5_z_us r 3 8 h24)
    (cut8_10_z_up r 3 5 h30)
    (cut5_0_8_10s r h6)
    (cut5_2_8_us r 0 h13)
    (cut5_3_8_us r 2 h9)
    (cut5_8_z_us r 8 3 h21)
    (cut5_10_8_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_3_z_up r 5 2)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed29666 (r : Model) : Yes (asgn r) (seeds 29666) :=
  moveClause r 29666 (sparseMask 0x25035303e2045b04ea061b06d0092f093d095709710a5d0a6d0b1130ad30af30b330b53109310d31d931dd31f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 2 3 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_3_10_us r 2 h19)
    (cut0_9_10_us r 3 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h18)
    (cut2_3_z_us r 0 2 h24)
    (cut2_9_z_us r 0 3 h23)
    (cut2_5_z_9s r 0 h14)
    (cut2_10_z_5s r 0 h15)
    (cut3_0_z_10s r 2 h17)
    (cut3_2_z_us r 2 0 h25)
    (cut3_9_z_us r 2 3 h22)
    (cut3_5_z_9s r 2 h10)
    (cut3_10_z_5s r 2 h11)
    (cut9_0_z_10p r 3)
    (cut9_2_z_up r 3 0 h26)
    (cut9_3_z_up r 3 2 h27)
    (cut9_5_z_up r 3 9 h28)
    (cut9_10_z_up r 3 5)
    (cut5_0_9_10s r h6)
    (cut5_2_9_us r 0 h13)
    (cut5_3_9_us r 2 h9)
    (cut5_9_z_us r 9 3 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_3_z_up r 5 2)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed29667 (r : Model) : Yes (asgn r) (seeds 29667) :=
  moveClause r 29667 (sparseMask 0x25035303d003e2045b04d804ea087308f6092f093d096e097d0a5d0a6d0b1130ad30af30b330b531c131c531f131f3327d329334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 0 2 3 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h16)
    (cut0_3_10_us r 2 h15)
    (cut0_9_10_us r 3 h9)
    (cut0_8_10_9s r h6)
    (cut0_10_z_8s r 10 h12)
    (cut2_0_z_10s r 0 h14)
    (cut2_3_z_us r 0 2 h19)
    (cut2_9_z_us r 0 3 h18)
    (cut2_8_z_9s r 0 h10)
    (cut2_10_z_8s r 0 h11)
    (cut3_0_z_10s r 2 h13)
    (cut3_2_z_us r 2 0 h20)
    (cut3_9_z_us r 2 3 h17)
    (cut3_8_z_9s r 2 h7)
    (cut3_10_z_8s r 2 h8)
    (cut9_0_z_10p r 3)
    (cut9_2_z_up r 3 0 h22)
    (cut9_3_z_up r 3 2 h24)
    (cut9_8_z_up r 3 9 h25)
    (cut9_10_z_up r 3 8)
    (cut8_0_9_10p r )
    (cut8_2_9_up r 0 h21)
    (cut8_3_9_up r 2 h23)
    (cut8_9_z_up r 9 3 h26)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_3_z_up r 8 2)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed29668 (r : Model) : Yes (asgn r) (seeds 29668) :=
  moveClause r 29668 (sparseMask 0x1f01c0035303e2045b04ea062108fd099d09a909bf0a5d0a6d0b1530a130a330a730a930ff310331f5320d32113239329f32a1339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 2 3 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h20)
    (cut0_3_9_us r 2 h19)
    (cut0_10_9_us r 3 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut2_0_z_9s r 0 h18)
    (cut2_3_z_us r 0 2 h24)
    (cut2_10_z_us r 0 3 h23)
    (cut2_5_z_10s r 0 h13)
    (cut2_9_z_5s r 0 h15)
    (cut3_0_z_9s r 2 h17)
    (cut3_2_z_us r 2 0 h25)
    (cut3_10_z_us r 2 3 h22)
    (cut3_5_z_10s r 2 h10)
    (cut3_9_z_5s r 2 h11)
    (cut10_0_z_up r 3 9)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_0_10_9s r h6)
    (cut5_2_10_us r 0 h12)
    (cut5_3_10_us r 2 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_2_z_up r 5 0 h27)
    (cut9_3_z_up r 5 2 h28)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed29669 (r : Model) : Yes (asgn r) (seeds 29669) :=
  moveClause r 29669 (sparseMask 0x1f01c0035303ce03e2045b04d604ea08790909099d09a909d00a5d0a6d0b1530a130a330a730a931b931bd31f53225327b32ab34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq620 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 3 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h16)
    (cut0_3_9_us r 2 h15)
    (cut0_10_9_us r 3 h10)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut2_0_z_9s r 0 h14)
    (cut2_3_z_us r 0 2 h19)
    (cut2_10_z_us r 0 3 h18)
    (cut2_8_z_10s r 0 h9)
    (cut2_9_z_8s r 0 h11)
    (cut3_0_z_9s r 2 h13)
    (cut3_2_z_us r 2 0 h20)
    (cut3_10_z_us r 2 3 h17)
    (cut3_8_z_10s r 2 h7)
    (cut3_9_z_8s r 2 h8)
    (cut10_0_z_up r 3 9)
    (cut10_2_z_up r 3 0)
    (cut10_3_z_up r 3 2)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut8_0_10_9p r )
    (cut8_2_10_up r 0 h22)
    (cut8_3_10_up r 2 h24)
    (cut8_10_z_up r 10 3 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_2_z_up r 8 0 h23)
    (cut9_3_z_up r 8 2 h25)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)

theorem seed29670 (r : Model) : Yes (asgn r) (seeds 29670) :=
  moveClause r 29670 (sparseMask 0x2501a6037503bd03d1056305c705db07f3081b084b086d08ef097d09cc09d00a5d0a7d0b6330ad30b330cb30cd31773185318d31c131c532cd32e13451) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq6996 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq1039 r) rfl
  let h21 := neg h (eq1019 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq490 r) rfl
  let h26 := neg h (eq480 r) rfl
  let h27 := neg h (eq444 r) rfl
  let h28 := pos h (eq212 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 4 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h17)
    (cut0_4_10_us r 2 h15)
    (cut0_7_10_us r 4 h12)
    (cut0_8_10_7s r h6)
    (cut0_10_z_8s r 10 h10)
    (cut2_0_z_10s r 0 h16)
    (cut2_4_z_us r 0 2 h24)
    (cut2_7_z_us r 0 4 h21)
    (cut2_8_z_7s r 0 h13)
    (cut2_10_z_8s r 0 h9)
    (cut4_0_z_10s r 2 h14)
    (cut4_2_z_us r 2 0 h27)
    (cut4_7_z_us r 2 4 h20)
    (cut4_8_z_7s r 2 h8)
    (cut4_10_z_8s r 2 h7)
    (cut7_0_z_10s r 4 h11)
    (cut7_2_z_us r 4 0 h26)
    (cut7_4_z_us r 4 2 h23)
    (cut7_8_z_us r 4 7 h18)
    (cut7_10_z_8p r 4 h29)
    (cut8_0_z_10p r 7 h28)
    (cut8_2_z_us r 7 0 h25)
    (cut8_4_z_us r 7 2 h22)
    (cut8_7_z_us r 7 4 h19)
    (cut8_10_z_up r 7 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_4_z_up r 8 2)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed29671 (r : Model) : Yes (asgn r) (seeds 29671) :=
  moveClause r 29671 (sparseMask 0x25037503bd03e2056305c705ec07f3081b085609050969098109ca0a5d0a7d0b6330ad30b330cb30cd31813185318d31f531f932cf32f13455) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq691 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq444 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 2 4 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h17)
    (cut0_4_10_us r 2 h15)
    (cut0_7_10_us r 4 h12)
    (cut0_9_10_7s r h6)
    (cut0_10_z_9s r 10 h10)
    (cut2_0_z_10s r 0 h16)
    (cut2_4_z_us r 0 2 h22)
    (cut2_7_z_us r 0 4 h20)
    (cut2_9_z_7s r 0 h13)
    (cut2_10_z_9s r 0 h9)
    (cut4_0_z_10s r 2 h14)
    (cut4_2_z_us r 2 0 h24)
    (cut4_7_z_us r 2 4 h19)
    (cut4_9_z_7s r 2 h8)
    (cut4_10_z_9s r 2 h7)
    (cut7_0_z_10s r 4 h11)
    (cut7_2_z_us r 4 0 h23)
    (cut7_4_z_us r 4 2 h21)
    (cut7_9_z_us r 4 7 h18)
    (cut7_10_z_9p r 4 h28)
    (cut9_0_z_10p r 7)
    (cut9_2_z_up r 7 0 h25)
    (cut9_4_z_up r 7 2 h26)
    (cut9_7_z_up r 7 4 h27)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_4_z_up r 9 2)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed29672 (r : Model) : Yes (asgn r) (seeds 29672) :=
  moveClause r 29672 (sparseMask 0x2501a6037503d1056305db061506c108a108c508d5097109d00a5d0a7d0b6b30ad30b330cb30cd3109310d31a131a531bf32b732d332d5337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6533 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq691 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq444 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 4 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_4_10_us r 2 h18)
    (cut0_8_10_us r 4 h12)
    (cut0_5_10_8s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h19)
    (cut2_4_z_us r 0 2 h26)
    (cut2_8_z_us r 0 4 h23)
    (cut2_5_z_8s r 0 h14)
    (cut2_10_z_5s r 0 h15)
    (cut4_0_z_10s r 2 h17)
    (cut4_2_z_us r 2 0 h28)
    (cut4_8_z_us r 2 4 h22)
    (cut4_5_z_8s r 2 h10)
    (cut4_10_z_5s r 2 h11)
    (cut8_0_z_10p r 4 h29)
    (cut8_2_z_us r 4 0 h27)
    (cut8_4_z_us r 4 2 h25)
    (cut8_5_z_us r 4 8 h24)
    (cut8_10_z_up r 4 5 h30)
    (cut5_0_8_10s r h6)
    (cut5_2_8_us r 0 h13)
    (cut5_4_8_us r 2 h9)
    (cut5_8_z_us r 8 4 h21)
    (cut5_10_8_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_4_z_up r 5 2)
    (cut10_8_z_up r 5 4)
    (cut10_5_z_up r 5 8)

theorem seed29673 (r : Model) : Yes (asgn r) (seeds 29673) :=
  moveClause r 29673 (sparseMask 0x25037503e2056305ec061b06d0092f094b095709710a5d0a7d0b7130ad30b330cb30cd3109310d31d931dd31f332b732e332e5338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6533 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 2 4 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_4_10_us r 2 h18)
    (cut0_9_10_us r 4 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut2_0_z_10s r 0 h19)
    (cut2_4_z_us r 0 2 h24)
    (cut2_9_z_us r 0 4 h23)
    (cut2_5_z_9s r 0 h14)
    (cut2_10_z_5s r 0 h15)
    (cut4_0_z_10s r 2 h17)
    (cut4_2_z_us r 2 0 h25)
    (cut4_9_z_us r 2 4 h22)
    (cut4_5_z_9s r 2 h10)
    (cut4_10_z_5s r 2 h11)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h26)
    (cut9_4_z_up r 4 2 h27)
    (cut9_5_z_up r 4 9 h28)
    (cut9_10_z_up r 4 5)
    (cut5_0_9_10s r h6)
    (cut5_2_9_us r 0 h13)
    (cut5_4_9_us r 2 h9)
    (cut5_9_z_us r 9 4 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_4_z_up r 5 2)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)

theorem seed29674 (r : Model) : Yes (asgn r) (seeds 29674) :=
  moveClause r 29674 (sparseMask 0x25037503e2056305ec06f9079e092f094b096109750a5d0a7d0b7130ad30b330cb30cd3149314d31e131e531f332c332e732e93403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6533 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 2 4 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h20)
    (cut0_4_10_us r 2 h18)
    (cut0_9_10_us r 4 h12)
    (cut0_6_10_9s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut2_0_z_10s r 0 h19)
    (cut2_4_z_us r 0 2 h24)
    (cut2_9_z_us r 0 4 h23)
    (cut2_6_z_9s r 0 h14)
    (cut2_10_z_6s r 0 h15)
    (cut4_0_z_10s r 2 h17)
    (cut4_2_z_us r 2 0 h25)
    (cut4_9_z_us r 2 4 h22)
    (cut4_6_z_9s r 2 h10)
    (cut4_10_z_6s r 2 h11)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h26)
    (cut9_4_z_up r 4 2 h27)
    (cut9_6_z_up r 4 9 h28)
    (cut9_10_z_up r 4 6)
    (cut6_0_9_10s r h6)
    (cut6_2_9_us r 0 h13)
    (cut6_4_9_us r 2 h9)
    (cut6_9_z_us r 9 4 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_4_z_up r 6 2)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed29675 (r : Model) : Yes (asgn r) (seeds 29675) :=
  moveClause r 29675 (sparseMask 0x25037503d003e2056305da05ec087308f6092f094b096e097d0a5d0a7d0b7130ad30b330cb30cd31c131c531f131f332e132ef34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 0 2 4 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h16)
    (cut0_4_10_us r 2 h14)
    (cut0_9_10_us r 4 h9)
    (cut0_8_10_9s r h6)
    (cut0_10_z_8s r 10 h12)
    (cut2_0_z_10s r 0 h15)
    (cut2_4_z_us r 0 2 h19)
    (cut2_9_z_us r 0 4 h18)
    (cut2_8_z_9s r 0 h10)
    (cut2_10_z_8s r 0 h11)
    (cut4_0_z_10s r 2 h13)
    (cut4_2_z_us r 2 0 h20)
    (cut4_9_z_us r 2 4 h17)
    (cut4_8_z_9s r 2 h7)
    (cut4_10_z_8s r 2 h8)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h22)
    (cut9_4_z_up r 4 2 h24)
    (cut9_8_z_up r 4 9 h25)
    (cut9_10_z_up r 4 8)
    (cut8_0_9_10p r )
    (cut8_2_9_up r 0 h21)
    (cut8_4_9_up r 2 h23)
    (cut8_9_z_up r 9 4 h26)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_4_z_up r 8 2)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed29676 (r : Model) : Yes (asgn r) (seeds 29676) :=
  moveClause r 29676 (sparseMask 0x1f01c0037503e2056305ec062108fd099d09b509bf0a5d0a7d0b7530a130a730c730c930ff310331f5320d321132b532f332f5339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6527 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 2 4 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h20)
    (cut0_4_9_us r 2 h18)
    (cut0_10_9_us r 4 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut2_0_z_9s r 0 h19)
    (cut2_4_z_us r 0 2 h24)
    (cut2_10_z_us r 0 4 h23)
    (cut2_5_z_10s r 0 h13)
    (cut2_9_z_5s r 0 h15)
    (cut4_0_z_9s r 2 h17)
    (cut4_2_z_us r 2 0 h25)
    (cut4_10_z_us r 2 4 h22)
    (cut4_5_z_10s r 2 h10)
    (cut4_9_z_5s r 2 h11)
    (cut10_0_z_up r 4 9)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_0_10_9s r h6)
    (cut5_2_10_us r 0 h12)
    (cut5_4_10_us r 2 h9)
    (cut5_10_z_us r 10 4 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_2_z_up r 5 0 h27)
    (cut9_4_z_up r 5 2 h28)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed29677 (r : Model) : Yes (asgn r) (seeds 29677) :=
  moveClause r 29677 (sparseMask 0x1f01c0037503e2056305ec06ff0901099d09b509c70a5d0a7d0b7530a130a730c730c9313f314331f53215321932c132f732f93411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6527 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq691 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 2 4 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h20)
    (cut0_4_9_us r 2 h18)
    (cut0_10_9_us r 4 h14)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut2_0_z_9s r 0 h19)
    (cut2_4_z_us r 0 2 h24)
    (cut2_10_z_us r 0 4 h23)
    (cut2_6_z_10s r 0 h13)
    (cut2_9_z_6s r 0 h15)
    (cut4_0_z_9s r 2 h17)
    (cut4_2_z_us r 2 0 h25)
    (cut4_10_z_us r 2 4 h22)
    (cut4_6_z_10s r 2 h10)
    (cut4_9_z_6s r 2 h11)
    (cut10_0_z_up r 4 9)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut6_0_10_9s r h6)
    (cut6_2_10_us r 0 h12)
    (cut6_4_10_us r 2 h9)
    (cut6_10_z_us r 10 4 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_2_z_up r 6 0 h27)
    (cut9_4_z_up r 6 2 h28)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)

theorem seed29678 (r : Model) : Yes (asgn r) (seeds 29678) :=
  moveClause r 29678 (sparseMask 0x1f01c0037503ce03e2056305d805ec08790909099d09b509d00a5d0a7d0b7530a130a730c730c931b931bd31f5322532df32ff34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq6527 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 4 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h16)
    (cut0_4_9_us r 2 h14)
    (cut0_10_9_us r 4 h10)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut2_0_z_9s r 0 h15)
    (cut2_4_z_us r 0 2 h19)
    (cut2_10_z_us r 0 4 h18)
    (cut2_8_z_10s r 0 h9)
    (cut2_9_z_8s r 0 h11)
    (cut4_0_z_9s r 2 h13)
    (cut4_2_z_us r 2 0 h20)
    (cut4_10_z_us r 2 4 h17)
    (cut4_8_z_10s r 2 h7)
    (cut4_9_z_8s r 2 h8)
    (cut10_0_z_up r 4 9)
    (cut10_2_z_up r 4 0)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_0_10_9p r )
    (cut8_2_10_up r 0 h22)
    (cut8_4_10_up r 2 h24)
    (cut8_10_z_up r 10 4 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_2_z_up r 8 0 h23)
    (cut9_4_z_up r 8 2 h25)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed29679 (r : Model) : Yes (asgn r) (seeds 29679) :=
  moveClause r 29679 (sparseMask 0x1f01aa01c0038f03d103e20401049704d904ea0655066d06c106d008a108d508f60909096e0a5d0a8b0b0b30a130a730d130d530fd310531b731b931bd323733233325336f35b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7173 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6663 r) rfl
  let h14 := neg h (eq6574 r) rfl
  let h15 := neg h (eq6570 r) rfl
  let h16 := neg h (eq6550 r) rfl
  let h17 := neg h (eq6548 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1106 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq824 r) rfl
  let h24 := neg h (eq812 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq589 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq457 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 2 5 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h19)
    (cut0_5_9_us r 2 h15)
    (cut0_3_9_5s r h9)
    (cut0_8_9_us r 3 h13)
    (cut0_9_z_8s r 9 h12)
    (cut2_0_z_9s r 0 h18)
    (cut2_5_z_us r 0 2 h24)
    (cut2_3_z_5s r 0 h17)
    (cut2_8_z_us r 0 3 h21)
    (cut2_9_z_8s r 0 h11)
    (cut5_0_z_9s r 2 h14)
    (cut5_2_z_us r 2 0 h28)
    (cut5_3_z_us r 2 5 h26)
    (cut5_8_z_us r 2 3 h20)
    (cut5_9_z_8s r 2 h7)
    (cut3_0_5_9s r h8)
    (cut3_2_5_us r 0 h16)
    (cut3_5_z_us r 5 2 h23)
    (cut3_8_5_us r 3 h10)
    (cut3_9_5_8s r h6)
    (cut8_0_z_9p r 3 h29)
    (cut8_2_z_us r 3 0 h27)
    (cut8_5_z_us r 3 2 h22)
    (cut8_3_z_us r 3 5 h25)
    (cut8_9_z_up r 3 8 h35)
    (cut9_0_z_up r 8 9 h30)
    (cut9_2_z_up r 8 0 h31)
    (cut9_5_z_up r 8 2 h33)
    (cut9_3_z_up r 8 5 h32)
    (cut9_8_z_up r 8 3 h34)

theorem seed29680 (r : Model) : Yes (asgn r) (seeds 29680) :=
  moveClause r 29680 (sparseMask 0x25038f03e20401049704ea0655066d06d0092f095709810a5d0a8b0b1130ad30b330d130d53107310f31f331f531f9323933273329338735c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7180 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6848 r) rfl
  let h9 := neg h (eq6847 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6693 r) rfl
  let h14 := neg h (eq6579 r) rfl
  let h15 := neg h (eq6575 r) rfl
  let h16 := neg h (eq6550 r) rfl
  let h17 := neg h (eq6548 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq824 r) rfl
  let h23 := neg h (eq812 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq457 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 2 5 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_5_10_us r 2 h15)
    (cut0_3_10_5s r h9)
    (cut0_9_10_us r 3 h13)
    (cut0_10_z_9s r 10 h12)
    (cut2_0_z_10s r 0 h18)
    (cut2_5_z_us r 0 2 h23)
    (cut2_3_z_5s r 0 h17)
    (cut2_9_z_us r 0 3 h21)
    (cut2_10_z_9s r 0 h11)
    (cut5_0_z_10s r 2 h14)
    (cut5_2_z_us r 2 0 h25)
    (cut5_3_z_us r 2 5 h24)
    (cut5_9_z_us r 2 3 h20)
    (cut5_10_z_9s r 2 h7)
    (cut3_0_5_10s r h8)
    (cut3_2_5_us r 0 h16)
    (cut3_5_z_us r 5 2 h22)
    (cut3_9_5_us r 3 h10)
    (cut3_10_5_9s r h6)
    (cut9_0_z_10p r 3)
    (cut9_2_z_up r 3 0 h26)
    (cut9_5_z_up r 3 2 h28)
    (cut9_3_z_up r 3 5 h27)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_5_z_up r 9 2)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)

theorem seed29681 (r : Model) : Yes (asgn r) (seeds 29681) :=
  moveClause r 29681 (sparseMask 0x2503a703e2040704af04ea072f0745079e092f096109810a5d0a970b1130ad30b3311331173147314f31f331f531f9324d33b933bb340336bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6693 r) rfl
  let h14 := neg h (eq6611 r) rfl
  let h15 := neg h (eq6607 r) rfl
  let h16 := neg h (eq6583 r) rfl
  let h17 := neg h (eq6581 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq932 r) rfl
  let h23 := neg h (eq921 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq469 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 2 6 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_6_10_us r 2 h15)
    (cut0_3_10_6s r h9)
    (cut0_9_10_us r 3 h13)
    (cut0_10_z_9s r 10 h12)
    (cut2_0_z_10s r 0 h18)
    (cut2_6_z_us r 0 2 h23)
    (cut2_3_z_6s r 0 h17)
    (cut2_9_z_us r 0 3 h21)
    (cut2_10_z_9s r 0 h11)
    (cut6_0_z_10s r 2 h14)
    (cut6_2_z_us r 2 0 h25)
    (cut6_3_z_us r 2 6 h24)
    (cut6_9_z_us r 2 3 h20)
    (cut6_10_z_9s r 2 h7)
    (cut3_0_6_10s r h8)
    (cut3_2_6_us r 0 h16)
    (cut3_6_z_us r 6 2 h22)
    (cut3_9_6_us r 3 h10)
    (cut3_10_6_9s r h6)
    (cut9_0_z_10p r 3)
    (cut9_2_z_up r 3 0 h26)
    (cut9_6_z_up r 3 2 h28)
    (cut9_3_z_up r 3 6 h27)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_6_z_up r 9 2)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed29682 (r : Model) : Yes (asgn r) (seeds 29682) :=
  moveClause r 29682 (sparseMask 0x2503a703e2050f05b105ec072f075b079e092f096109810a5d0a970b7130ad30b3311b311f3147314f31f331f531f932c133c933cb340336eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6929 r) rfl
  let h9 := neg h (eq6928 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6693 r) rfl
  let h14 := neg h (eq6611 r) rfl
  let h15 := neg h (eq6607 r) rfl
  let h16 := neg h (eq6587 r) rfl
  let h17 := neg h (eq6585 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq1177 r) rfl
  let h22 := neg h (eq943 r) rfl
  let h23 := neg h (eq921 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq469 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 2 6 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_6_10_us r 2 h15)
    (cut0_4_10_6s r h9)
    (cut0_9_10_us r 4 h13)
    (cut0_10_z_9s r 10 h12)
    (cut2_0_z_10s r 0 h18)
    (cut2_6_z_us r 0 2 h23)
    (cut2_4_z_6s r 0 h17)
    (cut2_9_z_us r 0 4 h21)
    (cut2_10_z_9s r 0 h11)
    (cut6_0_z_10s r 2 h14)
    (cut6_2_z_us r 2 0 h25)
    (cut6_4_z_us r 2 6 h24)
    (cut6_9_z_us r 2 4 h20)
    (cut6_10_z_9s r 2 h7)
    (cut4_0_6_10s r h8)
    (cut4_2_6_us r 0 h16)
    (cut4_6_z_us r 6 2 h22)
    (cut4_9_6_us r 4 h10)
    (cut4_10_6_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h26)
    (cut9_6_z_up r 4 2 h28)
    (cut9_4_z_up r 4 6 h27)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_6_z_up r 9 2)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed29683 (r : Model) : Yes (asgn r) (seeds 29683) :=
  moveClause r 29683 (sparseMask 0x2503bd03e2051505c705ec07f3081b0856092f0969098109ca0a5d0aa10b7130ad30b3315b315f3185318d31f331f531f932cf3433343537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6619 r) rfl
  let h16 := neg h (eq6617 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1019 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq480 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 2 7 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h18)
    (cut0_7_10_us r 2 h14)
    (cut0_4_10_7s r h8)
    (cut0_9_10_us r 4 h12)
    (cut0_10_z_9s r 10 h11)
    (cut2_0_z_10s r 0 h17)
    (cut2_7_z_us r 0 2 h22)
    (cut2_4_z_7s r 0 h16)
    (cut2_9_z_us r 0 4 h20)
    (cut2_10_z_9s r 0 h10)
    (cut7_0_z_10s r 2 h13)
    (cut7_2_z_us r 2 0 h24)
    (cut7_4_z_us r 2 7 h23)
    (cut7_9_z_us r 2 4 h19)
    (cut7_10_z_9p r 2 h28)
    (cut4_0_7_10s r h7)
    (cut4_2_7_us r 0 h15)
    (cut4_7_z_us r 7 2 h21)
    (cut4_9_7_us r 4 h9)
    (cut4_10_7_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_2_z_up r 4 0 h25)
    (cut9_7_z_up r 4 2 h27)
    (cut9_4_z_up r 4 7 h26)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_2_z_up r 9 0)
    (cut10_7_z_up r 9 2)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

theorem seed29684 (r : Model) : Yes (asgn r) (seeds 29684) :=
  moveClause r 29684 (sparseMask 0x2501a603bd03d1051b05db07f3084b08a108c508ef097909cd09d00a5d0aa90b6330ad30b331853187318b318d3199319d31bf32db32dd346f347137cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq7012 r) rfl
  let h8 := neg h (eq7011 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6530 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1145 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1019 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 8 4 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h19)
    (cut0_8_10_us r 2 h11)
    (cut0_4_10_8s r h8)
    (cut0_7_10_us r 4 h17)
    (cut0_10_z_7s r 10 h16)
    (cut2_0_z_10s r 0 h18)
    (cut2_8_z_us r 0 2 h23)
    (cut2_4_z_8s r 0 h13)
    (cut2_7_z_us r 0 4 h25)
    (cut2_10_z_7s r 0 h15)
    (cut8_0_z_10p r 2 h29)
    (cut8_2_z_us r 2 0 h27)
    (cut8_4_z_us r 2 8 h26)
    (cut8_7_z_us r 2 4 h24)
    (cut8_10_z_up r 2 7 h30)
    (cut4_0_8_10s r h7)
    (cut4_2_8_us r 0 h12)
    (cut4_8_z_us r 8 2 h22)
    (cut4_7_8_us r 4 h10)
    (cut4_10_8_7s r h6)
    (cut7_0_z_10s r 4 h14)
    (cut7_2_z_us r 4 0 h28)
    (cut7_8_z_us r 4 2 h21)
    (cut7_4_z_8s r 4 h9)
    (cut7_10_z_us r 4 7 h20)
    (cut10_0_z_up r 7 10)
    (cut10_2_z_up r 7 0)
    (cut10_8_z_up r 7 2)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed29685 (r : Model) : Yes (asgn r) (seeds 29685) :=
  moveClause r 29685 (sparseMask 0x2501a603d103e2052105da05ec08a108f6092f094b096e097d09d00a5d0aaf0b6b30ad30b331bf31c131c531d131d531f332ef349334953881) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq7030 r) rfl
  let h8 := neg h (eq7029 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6530 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq1177 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := pos h (eq212 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 9 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_10_us r 0 h17)
    (cut0_9_10_us r 2 h10)
    (cut0_4_10_9s r h8)
    (cut0_8_10_us r 4 h15)
    (cut0_10_z_8s r 10 h14)
    (cut2_0_z_10s r 0 h16)
    (cut2_9_z_us r 0 2 h19)
    (cut2_4_z_9s r 0 h12)
    (cut2_8_z_us r 0 4 h20)
    (cut2_10_z_8s r 0 h13)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h23)
    (cut9_4_z_up r 2 9 h25)
    (cut9_8_z_up r 2 4 h26)
    (cut9_10_z_up r 2 8)
    (cut4_0_9_10s r h7)
    (cut4_2_9_us r 0 h11)
    (cut4_9_z_us r 9 2 h18)
    (cut4_8_9_us r 4 h9)
    (cut4_10_9_8s r h6)
    (cut8_0_z_10p r 4 h22)
    (cut8_2_z_us r 4 0 h21)
    (cut8_9_z_up r 4 2 h27)
    (cut8_4_z_9p r 4 h24)
    (cut8_10_z_up r 4 8 h28)
    (cut10_0_z_up r 8 10)
    (cut10_2_z_up r 8 0)
    (cut10_9_z_up r 8 2)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed29686 (r : Model) : Yes (asgn r) (seeds 29686) :=
  moveClause r 29686 (sparseMask 0x1f01aa01c003d103e2041f04d608a108f60909096e099d09a909d00a5d0ab30b0b30a130a731b731b931bd31f531fd320132ab348f34913875) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7526 r) rfl
  let h7 := neg h (eq7028 r) rfl
  let h8 := neg h (eq7027 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6524 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1232 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := pos h (eq214 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 2 10 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_2_9_us r 0 h17)
    (cut0_10_9_us r 2 h12)
    (cut0_3_9_10s r h8)
    (cut0_8_9_us r 3 h15)
    (cut0_9_z_8s r 9 h14)
    (cut2_0_z_9s r 0 h16)
    (cut2_10_z_us r 0 2 h19)
    (cut2_3_z_10s r 0 h11)
    (cut2_8_z_us r 0 3 h20)
    (cut2_9_z_8s r 0 h13)
    (cut10_0_z_up r 2 9)
    (cut10_2_z_up r 2 0)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut10_9_z_up r 2 8)
    (cut3_0_10_9s r h7)
    (cut3_2_10_us r 0 h10)
    (cut3_10_z_us r 10 2 h18)
    (cut3_8_10_us r 3 h9)
    (cut3_9_10_8s r h6)
    (cut8_0_z_9p r 3 h22)
    (cut8_2_z_us r 3 0 h21)
    (cut8_10_z_up r 3 2 h28)
    (cut8_3_z_10p r 3 h25)
    (cut8_9_z_up r 3 8 h27)
    (cut9_0_z_up r 8 9 h23)
    (cut9_2_z_up r 8 0 h24)
    (cut9_10_z_up r 8 2)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h26)

theorem seed29687 (r : Model) : Yes (asgn r) (seeds 29687) :=
  moveClause r 29687 (sparseMask 0x25024502d4043f04ea061b06d00921093d095709710a490ac10ac330ab30af30b130b53109310b31d731db31f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 3 1 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h19)
    (cut0_1_10_us r 3 h20)
    (cut0_9_10_us r 1 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut3_0_z_10s r 0 h17)
    (cut3_1_z_us r 0 3 h25)
    (cut3_9_z_us r 0 1 h22)
    (cut3_5_z_9s r 0 h10)
    (cut3_10_z_5s r 0 h11)
    (cut1_0_z_10s r 3 h18)
    (cut1_3_z_us r 3 0 h24)
    (cut1_9_z_us r 3 1 h23)
    (cut1_5_z_9s r 3 h14)
    (cut1_10_z_5s r 3 h15)
    (cut9_0_z_10p r 1)
    (cut9_3_z_up r 1 0 h27)
    (cut9_1_z_up r 1 3 h26)
    (cut9_5_z_up r 1 9 h28)
    (cut9_10_z_up r 1 5)
    (cut5_0_9_10s r h6)
    (cut5_3_9_us r 0 h9)
    (cut5_1_9_us r 3 h13)
    (cut5_9_z_us r 9 1 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_1_z_up r 5 3)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)

theorem seed29688 (r : Model) : Yes (asgn r) (seeds 29688) :=
  moveClause r 29688 (sparseMask 0x25024502d4043f04ea06f9079e0921093d096109750a490ac10ac330ab30af30b130b53149314b31df31e331f3324f328b328d3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 3 1 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h19)
    (cut0_1_10_us r 3 h20)
    (cut0_9_10_us r 1 h12)
    (cut0_6_10_9s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut3_0_z_10s r 0 h17)
    (cut3_1_z_us r 0 3 h25)
    (cut3_9_z_us r 0 1 h22)
    (cut3_6_z_9s r 0 h10)
    (cut3_10_z_6s r 0 h11)
    (cut1_0_z_10s r 3 h18)
    (cut1_3_z_us r 3 0 h24)
    (cut1_9_z_us r 3 1 h23)
    (cut1_6_z_9s r 3 h14)
    (cut1_10_z_6s r 3 h15)
    (cut9_0_z_10p r 1)
    (cut9_3_z_up r 1 0 h27)
    (cut9_1_z_up r 1 3 h26)
    (cut9_6_z_up r 1 9 h28)
    (cut9_10_z_up r 1 6)
    (cut6_0_9_10s r h6)
    (cut6_3_9_us r 0 h9)
    (cut6_1_9_us r 3 h13)
    (cut6_9_z_us r 9 1 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_1_z_up r 6 3)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)

theorem seed29689 (r : Model) : Yes (asgn r) (seeds 29689) :=
  moveClause r 29689 (sparseMask 0x250186024502d4043f04ea07c108560921093d0969097909ca0a490ac10ac330ab30af30b130b53187318931e731eb31f33265328f3291349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7035 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6534 r) rfl
  let h16 := neg h (eq6532 r) rfl
  let h17 := neg h (eq6531 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1170 r) rfl
  let h22 := neg h (eq545 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 3 1 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h17)
    (cut0_1_10_us r 3 h18)
    (cut0_9_10_us r 1 h10)
    (cut0_7_10_9s r h6)
    (cut0_10_z_7s r 10 h14)
    (cut3_0_z_10s r 0 h15)
    (cut3_1_z_us r 0 3 h23)
    (cut3_9_z_us r 0 1 h20)
    (cut3_7_z_9s r 0 h8)
    (cut3_10_z_7s r 0 h9)
    (cut1_0_z_10s r 3 h16)
    (cut1_3_z_us r 3 0 h22)
    (cut1_9_z_us r 3 1 h21)
    (cut1_7_z_9s r 3 h12)
    (cut1_10_z_7s r 3 h13)
    (cut9_0_z_10p r 1)
    (cut9_3_z_up r 1 0 h26)
    (cut9_1_z_up r 1 3 h25)
    (cut9_7_z_up r 1 9 h27)
    (cut9_10_z_up r 1 7)
    (cut7_0_9_10p r h24)
    (cut7_3_9_us r 0 h7)
    (cut7_1_9_us r 3 h11)
    (cut7_9_z_us r 9 1 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_1_z_up r 7 3)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)

theorem seed29690 (r : Model) : Yes (asgn r) (seeds 29690) :=
  moveClause r 29690 (sparseMask 0x1901ab024502c3043f04d9062106be0865099109a909bf09d00a4d0ac10ac3309330973099309d30f530f731c1320b320f3237329f32a1339734773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq6566 r) rfl
  let h17 := neg h (eq6522 r) rfl
  let h18 := neg h (eq6520 r) rfl
  let h19 := neg h (eq6519 r) rfl
  let h20 := neg h (eq6517 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq545 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq292 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 1 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_8_us r 0 h19)
    (cut0_1_8_us r 3 h20)
    (cut0_10_8_us r 1 h14)
    (cut0_5_8_10s r h7)
    (cut0_8_z_5s r 8 h16)
    (cut3_0_z_8s r 0 h17)
    (cut3_1_z_us r 0 3 h27)
    (cut3_10_z_us r 0 1 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut1_0_z_8s r 3 h18)
    (cut1_3_z_us r 3 0 h25)
    (cut1_10_z_us r 3 1 h23)
    (cut1_5_z_10s r 3 h13)
    (cut1_8_z_5s r 3 h15)
    (cut10_0_z_up r 1 8)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut5_0_10_8s r h6)
    (cut5_3_10_us r 0 h9)
    (cut5_1_10_us r 3 h12)
    (cut5_10_z_us r 10 1 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_0_z_us r 5 8 h28)
    (cut8_3_z_us r 5 0 h24)
    (cut8_1_z_us r 5 3 h26)
    (cut8_10_z_up r 5 1 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29691 (r : Model) : Yes (asgn r) (seeds 29691) :=
  moveClause r 29691 (sparseMask 0x1f01c0024502d4043f04ea062108fd099109a909bf0a4d0ac10ac3309f30a330a530a930ff310131f5320b320f3239329f32a1339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 3 1 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_1_9_us r 3 h20)
    (cut0_10_9_us r 1 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut3_0_z_9s r 0 h17)
    (cut3_1_z_us r 0 3 h25)
    (cut3_10_z_us r 0 1 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_9_z_5s r 0 h11)
    (cut1_0_z_9s r 3 h18)
    (cut1_3_z_us r 3 0 h24)
    (cut1_10_z_us r 3 1 h23)
    (cut1_5_z_10s r 3 h13)
    (cut1_9_z_5s r 3 h15)
    (cut10_0_z_up r 1 9)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut5_0_10_9s r h6)
    (cut5_3_10_us r 0 h9)
    (cut5_1_10_us r 3 h12)
    (cut5_10_z_us r 10 1 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_3_z_up r 5 0 h28)
    (cut9_1_z_up r 5 3 h27)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)

theorem seed29692 (r : Model) : Yes (asgn r) (seeds 29692) :=
  moveClause r 29692 (sparseMask 0x1f01c0024502d4043f04ea06ff0901099109a909c70a4d0ac10ac3309f30a330a530a9313f314131f532133217324d32a332a53411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq545 r) rfl
  let h25 := neg h (eq292 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 3 1 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_1_9_us r 3 h20)
    (cut0_10_9_us r 1 h14)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut3_0_z_9s r 0 h17)
    (cut3_1_z_us r 0 3 h25)
    (cut3_10_z_us r 0 1 h22)
    (cut3_6_z_10s r 0 h10)
    (cut3_9_z_6s r 0 h11)
    (cut1_0_z_9s r 3 h18)
    (cut1_3_z_us r 3 0 h24)
    (cut1_10_z_us r 3 1 h23)
    (cut1_6_z_10s r 3 h13)
    (cut1_9_z_6s r 3 h15)
    (cut10_0_z_up r 1 9)
    (cut10_3_z_up r 1 0)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut6_0_10_9s r h6)
    (cut6_3_10_us r 0 h9)
    (cut6_1_10_us r 3 h12)
    (cut6_10_z_us r 10 1 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_3_z_up r 6 0 h28)
    (cut9_1_z_up r 6 3 h27)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)

theorem seed29693 (r : Model) : Yes (asgn r) (seeds 29693) :=
  moveClause r 29693 (sparseMask 0x250353038f03e2045b049704ea0655066d06d008fd095709810a8b0ac10ad130ad30af30b330b531033107310f31f531f93239329533853387) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6894 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6534 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6531 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq559 r) rfl
  let h24 := neg h (eq457 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 3 2 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h17)
    (cut0_2_10_us r 3 h18)
    (cut0_5_10_us r 2 h13)
    (cut0_9_10_5s r h7)
    (cut0_10_z_9s r 10 h11)
    (cut3_0_z_10s r 0 h15)
    (cut3_2_z_us r 0 3 h25)
    (cut3_5_z_us r 0 2 h20)
    (cut3_9_z_5s r 0 h9)
    (cut3_10_z_9s r 0 h8)
    (cut2_0_z_10s r 3 h16)
    (cut2_3_z_us r 3 0 h23)
    (cut2_5_z_us r 3 2 h21)
    (cut2_9_z_5s r 3 h14)
    (cut2_10_z_9s r 3 h10)
    (cut5_0_z_10s r 2 h12)
    (cut5_3_z_us r 2 0 h22)
    (cut5_2_z_us r 2 3 h24)
    (cut5_9_z_us r 2 5 h19)
    (cut5_10_z_9s r 2 h6)
    (cut9_0_z_10p r 5)
    (cut9_3_z_up r 5 0 h27)
    (cut9_2_z_up r 5 3 h26)
    (cut9_5_z_up r 5 2 h28)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_2_z_up r 9 3)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)

theorem seed29694 (r : Model) : Yes (asgn r) (seeds 29694) :=
  moveClause r 29694 (sparseMask 0x1f01aa01c0035303d103e2045b04d904ea061506c106d008a108b308d508f608fd096e0aa90ac10ad130a130a330a730a930ff310331a131a531b73239326f3271336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq559 r) rfl
  let h27 := neg h (eq490 r) rfl
  let h28 := neg h (eq427 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 3 2 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_2_9_us r 3 h20)
    (cut0_8_9_us r 2 h12)
    (cut0_5_9_8s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut3_0_z_9s r 0 h17)
    (cut3_2_z_us r 0 3 h28)
    (cut3_8_z_us r 0 2 h22)
    (cut3_5_z_8s r 0 h10)
    (cut3_9_z_5s r 0 h11)
    (cut2_0_z_9s r 3 h18)
    (cut2_3_z_us r 3 0 h26)
    (cut2_8_z_us r 3 2 h23)
    (cut2_5_z_8s r 3 h14)
    (cut2_9_z_5s r 3 h15)
    (cut8_0_z_9p r 2 h29)
    (cut8_3_z_us r 2 0 h25)
    (cut8_2_z_us r 2 3 h27)
    (cut8_5_z_us r 2 8 h24)
    (cut8_9_z_up r 2 5 h35)
    (cut5_0_8_9s r h6)
    (cut5_3_8_us r 0 h9)
    (cut5_2_8_us r 3 h13)
    (cut5_8_z_us r 8 2 h21)
    (cut5_9_8_us r 5 h8)
    (cut9_0_z_up r 5 9 h30)
    (cut9_3_z_up r 5 0 h32)
    (cut9_2_z_up r 5 3 h31)
    (cut9_8_z_up r 5 2 h34)
    (cut9_5_z_up r 5 8 h33)

theorem seed29695 (r : Model) : Yes (asgn r) (seeds 29695) :=
  moveClause r 29695 (sparseMask 0x25018a01a6035303d1045b04d907bb084b08a108b308ef097909cc09d00aa90ac10ad130ad30af30b330b53187318b31b131b531bf3265327732793485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6534 r) rfl
  let h16 := neg h (eq6533 r) rfl
  let h17 := neg h (eq6531 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1106 r) rfl
  let h22 := neg h (eq1063 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq490 r) rfl
  let h26 := neg h (eq427 r) rfl
  let h27 := pos h (eq198 r) rfl
  let h28 := pos h (eq212 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 2 8 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h17)
    (cut0_2_10_us r 3 h18)
    (cut0_8_10_us r 2 h10)
    (cut0_7_10_8s r h6)
    (cut0_10_z_7s r 10 h14)
    (cut3_0_z_10s r 0 h15)
    (cut3_2_z_us r 0 3 h26)
    (cut3_8_z_us r 0 2 h20)
    (cut3_7_z_8s r 0 h8)
    (cut3_10_z_7s r 0 h9)
    (cut2_0_z_10s r 3 h16)
    (cut2_3_z_us r 3 0 h24)
    (cut2_8_z_us r 3 2 h21)
    (cut2_7_z_8s r 3 h12)
    (cut2_10_z_7s r 3 h13)
    (cut8_0_z_10p r 2 h28)
    (cut8_3_z_us r 2 0 h23)
    (cut8_2_z_us r 2 3 h25)
    (cut8_7_z_us r 2 8 h22)
    (cut8_10_z_up r 2 7 h30)
    (cut7_0_8_10p r h27)
    (cut7_3_8_us r 0 h7)
    (cut7_2_8_us r 3 h11)
    (cut7_8_z_us r 8 2 h19)
    (cut7_10_8_up r 7 h29)
    (cut10_0_z_up r 7 10)
    (cut10_3_z_up r 7 0)
    (cut10_2_z_up r 7 3)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)

theorem seed29696 (r : Model) : Yes (asgn r) (seeds 29696) :=
  moveClause r 29696 (sparseMask 0x25035303e2045b04ea061b06d0092f093d095709710aaf0ac10ad130ad30af30b330b53109310d31d931dd31f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6533 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq6530 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1184 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 3 2 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h19)
    (cut0_2_10_us r 3 h20)
    (cut0_9_10_us r 2 h12)
    (cut0_5_10_9s r h7)
    (cut0_10_z_5s r 10 h16)
    (cut3_0_z_10s r 0 h17)
    (cut3_2_z_us r 0 3 h25)
    (cut3_9_z_us r 0 2 h22)
    (cut3_5_z_9s r 0 h10)
    (cut3_10_z_5s r 0 h11)
    (cut2_0_z_10s r 3 h18)
    (cut2_3_z_us r 3 0 h24)
    (cut2_9_z_us r 3 2 h23)
    (cut2_5_z_9s r 3 h14)
    (cut2_10_z_5s r 3 h15)
    (cut9_0_z_10p r 2)
    (cut9_3_z_up r 2 0 h27)
    (cut9_2_z_up r 2 3 h26)
    (cut9_5_z_up r 2 9 h28)
    (cut9_10_z_up r 2 5)
    (cut5_0_9_10s r h6)
    (cut5_3_9_us r 0 h9)
    (cut5_2_9_us r 3 h13)
    (cut5_9_z_us r 9 2 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_2_z_up r 5 3)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed29697 (r : Model) : Yes (asgn r) (seeds 29697) :=
  moveClause r 29697 (sparseMask 0x25035303d003e2045b04d804ea087308f6092f093d096e097d0aaf0ac10ad130ad30af30b330b531c131c531f131f3327d329334a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 0 3 2 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h15)
    (cut0_2_10_us r 3 h16)
    (cut0_9_10_us r 2 h9)
    (cut0_8_10_9s r h6)
    (cut0_10_z_8s r 10 h12)
    (cut3_0_z_10s r 0 h13)
    (cut3_2_z_us r 0 3 h20)
    (cut3_9_z_us r 0 2 h17)
    (cut3_8_z_9s r 0 h7)
    (cut3_10_z_8s r 0 h8)
    (cut2_0_z_10s r 3 h14)
    (cut2_3_z_us r 3 0 h19)
    (cut2_9_z_us r 3 2 h18)
    (cut2_8_z_9s r 3 h10)
    (cut2_10_z_8s r 3 h11)
    (cut9_0_z_10p r 2)
    (cut9_3_z_up r 2 0 h24)
    (cut9_2_z_up r 2 3 h22)
    (cut9_8_z_up r 2 9 h25)
    (cut9_10_z_up r 2 8)
    (cut8_0_9_10p r )
    (cut8_3_9_up r 0 h23)
    (cut8_2_9_up r 3 h21)
    (cut8_9_z_up r 9 2 h26)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_2_z_up r 8 3)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)

theorem seed29698 (r : Model) : Yes (asgn r) (seeds 29698) :=
  moveClause r 29698 (sparseMask 0x1f01c0035303e2045b04ea062108fd099d09a909bf0ab30ac10ad130a130a330a730a930ff310331f5320d32113239329f32a1339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq6524 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1232 r) rfl
  let h24 := neg h (eq559 r) rfl
  let h25 := neg h (eq427 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  sixTest r.q 0 3 2 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_2_9_us r 3 h20)
    (cut0_10_9_us r 2 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut3_0_z_9s r 0 h17)
    (cut3_2_z_us r 0 3 h25)
    (cut3_10_z_us r 0 2 h22)
    (cut3_5_z_10s r 0 h10)
    (cut3_9_z_5s r 0 h11)
    (cut2_0_z_9s r 3 h18)
    (cut2_3_z_us r 3 0 h24)
    (cut2_10_z_us r 3 2 h23)
    (cut2_5_z_10s r 3 h13)
    (cut2_9_z_5s r 3 h15)
    (cut10_0_z_up r 2 9)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_0_10_9s r h6)
    (cut5_3_10_us r 0 h9)
    (cut5_2_10_us r 3 h12)
    (cut5_10_z_us r 10 2 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_3_z_up r 5 0 h28)
    (cut9_2_z_up r 5 3 h27)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed29699 (r : Model) : Yes (asgn r) (seeds 29699) :=
  moveClause r 29699 (sparseMask 0x1f018601c0035303e2045b04ea07c709050966099d09a909cd0ab30ac10ad130a130a330a730a9317d318131f5321d3221326332a732a9349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7035 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6634 r) rfl
  let h15 := neg h (eq6528 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6525 r) rfl
  let h18 := neg h (eq6524 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  let h21 := neg h (eq1232 r) rfl
  let h22 := neg h (eq559 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 0 3 2 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h17)
    (cut0_2_9_us r 3 h18)
    (cut0_10_9_us r 2 h12)
    (cut0_7_9_10s r h6)
    (cut0_9_z_7s r 9 h14)
    (cut3_0_z_9s r 0 h15)
    (cut3_2_z_us r 0 3 h23)
    (cut3_10_z_us r 0 2 h20)
    (cut3_7_z_10s r 0 h8)
    (cut3_9_z_7s r 0 h9)
    (cut2_0_z_9s r 3 h16)
    (cut2_3_z_us r 3 0 h22)
    (cut2_10_z_us r 3 2 h21)
    (cut2_7_z_10s r 3 h11)
    (cut2_9_z_7s r 3 h13)
    (cut10_0_z_up r 2 9)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut7_0_10_9p r h24)
    (cut7_3_10_us r 0 h7)
    (cut7_2_10_us r 3 h10)
    (cut7_10_z_us r 10 2 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_0_z_up r 7 9 h25)
    (cut9_3_z_up r 7 0 h27)
    (cut9_2_z_up r 7 3 h26)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)

theorem seed29700 (r : Model) : Yes (asgn r) (seeds 29700) :=
  moveClause r 29700 (sparseMask 0x1f01c0035303ce03e2045b04d604ea08790909099d09a909d00ab30ac10ad130a130a330a730a931b931bd31f53225327b32ab34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq620 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 2 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h15)
    (cut0_2_9_us r 3 h16)
    (cut0_10_9_us r 2 h10)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut3_0_z_9s r 0 h13)
    (cut3_2_z_us r 0 3 h20)
    (cut3_10_z_us r 0 2 h17)
    (cut3_8_z_10s r 0 h7)
    (cut3_9_z_8s r 0 h8)
    (cut2_0_z_9s r 3 h14)
    (cut2_3_z_us r 3 0 h19)
    (cut2_10_z_us r 3 2 h18)
    (cut2_8_z_10s r 3 h9)
    (cut2_9_z_8s r 3 h11)
    (cut10_0_z_up r 2 9)
    (cut10_3_z_up r 2 0)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut8_0_10_9p r )
    (cut8_3_10_up r 0 h24)
    (cut8_2_10_up r 3 h22)
    (cut8_10_z_up r 10 2 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_3_z_up r 8 0 h25)
    (cut9_2_z_up r 8 3 h23)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)

theorem seed29701 (r : Model) : Yes (asgn r) (seeds 29701) :=
  moveClause r 29701 (sparseMask 0x1901ab047d049704c504d9057f059905c705db066d068506af06c107b1082d084b086d08ef0ac10adf0b4d3097309d30c330c530f330fb317331793235326132b132cd33553357) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6870 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6569 r) rfl
  let h15 := neg h (eq6565 r) rfl
  let h16 := neg h (eq6542 r) rfl
  let h17 := neg h (eq6541 r) rfl
  let h18 := neg h (eq6522 r) rfl
  let h19 := neg h (eq6519 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1048 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq857 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq824 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq718 r) rfl
  let h30 := neg h (eq705 r) rfl
  let h31 := neg h (eq622 r) rfl
  let h32 := neg h (eq612 r) rfl
  let h33 := neg h (eq589 r) rfl
  let h34 := neg h (eq576 r) rfl
  let h35 := neg h (eq215 r) rfl
  sixTest r.q 0 3 4 5 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_8_us r 0 h19)
    (cut0_4_8_us r 3 h17)
    (cut0_5_8_us r 4 h15)
    (cut0_7_8_5s r h7)
    (cut0_8_z_7s r 8 h13)
    (cut3_0_z_8s r 0 h18)
    (cut3_4_z_us r 0 3 h30)
    (cut3_5_z_us r 0 4 h26)
    (cut3_7_z_5s r 0 h11)
    (cut3_8_z_7s r 0 h10)
    (cut4_0_z_8s r 3 h16)
    (cut4_3_z_us r 3 0 h34)
    (cut4_5_z_us r 3 4 h25)
    (cut4_7_z_5s r 3 h9)
    (cut4_8_z_7s r 3 h8)
    (cut5_0_z_8s r 4 h14)
    (cut5_3_z_us r 4 0 h33)
    (cut5_4_z_us r 4 3 h29)
    (cut5_7_z_us r 4 5 h22)
    (cut5_8_z_7s r 4 h6)
    (cut7_0_z_8s r 5 h12)
    (cut7_3_z_us r 5 0 h32)
    (cut7_4_z_us r 5 3 h28)
    (cut7_5_z_us r 5 4 h24)
    (cut7_8_z_us r 5 7 h20)
    (cut8_0_z_us r 7 8 h35)
    (cut8_3_z_us r 7 0 h31)
    (cut8_4_z_us r 7 3 h27)
    (cut8_5_z_us r 7 4 h23)
    (cut8_7_z_us r 7 5 h21)

theorem seed29702 (r : Model) : Yes (asgn r) (seeds 29702) :=
  moveClause r 29702 (sparseMask 0x2501a6047d04af04d9057f05b105db0745075b0791086908e3097d09d00ac10adf0b5930af30b530cb30cd3147314f31c1324b327d32bf32e133f333f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6546 r) rfl
  let h16 := neg h (eq6545 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6531 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq932 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq705 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq601 r) rfl
  let h28 := neg h (eq576 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 4 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h18)
    (cut0_4_10_us r 3 h16)
    (cut0_6_10_us r 4 h14)
    (cut0_8_10_6s r h7)
    (cut0_10_z_8s r 10 h12)
    (cut3_0_z_10s r 0 h17)
    (cut3_4_z_us r 0 3 h25)
    (cut3_6_z_us r 0 4 h22)
    (cut3_8_z_6s r 0 h11)
    (cut3_10_z_8s r 0 h10)
    (cut4_0_z_10s r 3 h15)
    (cut4_3_z_us r 3 0 h28)
    (cut4_6_z_us r 3 4 h21)
    (cut4_8_z_6s r 3 h9)
    (cut4_10_z_8s r 3 h8)
    (cut6_0_z_10s r 4 h13)
    (cut6_3_z_us r 4 0 h27)
    (cut6_4_z_us r 4 3 h24)
    (cut6_8_z_us r 4 6 h19)
    (cut6_10_z_8s r 4 h6)
    (cut8_0_z_10p r 6 h29)
    (cut8_3_z_us r 6 0 h26)
    (cut8_4_z_us r 6 3 h23)
    (cut8_6_z_us r 6 4 h20)
    (cut8_10_z_up r 6 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_4_z_up r 8 3)
    (cut10_6_z_up r 8 4)
    (cut10_8_z_up r 8 6)

theorem seed29703 (r : Model) : Yes (asgn r) (seeds 29703) :=
  moveClause r 29703 (sparseMask 0x25047d04c504ea057f05c705ec0807081b085609050969098109ca0ac10adf0b6330af30b530cb30cd3185318d31f53263329532cf32f13455) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq6534 r) rfl
  let h17 := neg h (eq6531 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq705 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq576 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 3 4 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h17)
    (cut0_4_10_us r 3 h15)
    (cut0_7_10_us r 4 h13)
    (cut0_9_10_7s r h6)
    (cut0_10_z_9s r 10 h11)
    (cut3_0_z_10s r 0 h16)
    (cut3_4_z_us r 0 3 h22)
    (cut3_7_z_us r 0 4 h20)
    (cut3_9_z_7s r 0 h10)
    (cut3_10_z_9s r 0 h9)
    (cut4_0_z_10s r 3 h14)
    (cut4_3_z_us r 3 0 h24)
    (cut4_7_z_us r 3 4 h19)
    (cut4_9_z_7s r 3 h8)
    (cut4_10_z_9s r 3 h7)
    (cut7_0_z_10s r 4 h12)
    (cut7_3_z_us r 4 0 h23)
    (cut7_4_z_us r 4 3 h21)
    (cut7_9_z_us r 4 7 h18)
    (cut7_10_z_9p r 4 h28)
    (cut9_0_z_10p r 7)
    (cut9_3_z_up r 7 0 h25)
    (cut9_4_z_up r 7 3 h26)
    (cut9_7_z_up r 7 4 h27)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_4_z_up r 9 3)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed29704 (r : Model) : Yes (asgn r) (seeds 29704) :=
  moveClause r 29704 (sparseMask 0x2501a6047d04d9057f05db06f3079108b308c508e3097509d00ac10adf0b6b30af30b530cb30cd314931bf324f3273327532c332d732d933f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7020 r) rfl
  let h7 := neg h (eq7019 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6534 r) rfl
  let h20 := neg h (eq6531 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq705 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq576 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 4 8 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h20)
    (cut0_4_10_us r 3 h18)
    (cut0_8_10_us r 4 h15)
    (cut0_6_10_8s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut3_0_z_10s r 0 h19)
    (cut3_4_z_us r 0 3 h26)
    (cut3_8_z_us r 0 4 h23)
    (cut3_6_z_8s r 0 h13)
    (cut3_10_z_6s r 0 h14)
    (cut4_0_z_10s r 3 h17)
    (cut4_3_z_us r 3 0 h28)
    (cut4_8_z_us r 3 4 h22)
    (cut4_6_z_8s r 3 h10)
    (cut4_10_z_6s r 3 h11)
    (cut8_0_z_10p r 4 h29)
    (cut8_3_z_us r 4 0 h27)
    (cut8_4_z_us r 4 3 h25)
    (cut8_6_z_us r 4 8 h24)
    (cut8_10_z_up r 4 6 h30)
    (cut6_0_8_10s r h6)
    (cut6_3_8_us r 0 h12)
    (cut6_4_8_us r 3 h9)
    (cut6_8_z_us r 8 4 h21)
    (cut6_10_8_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_4_z_up r 6 3)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)

theorem seed29705 (r : Model) : Yes (asgn r) (seeds 29705) :=
  moveClause r 29705 (sparseMask 0x1f01c0047d04d604ea057f05d805ec0879090909a909b509d00ac10adf0b7530a330a930c730c931b931f5327b32ab32df32ff34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq6528 r) rfl
  let h16 := neg h (eq6525 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq620 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 4 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h16)
    (cut0_4_9_us r 3 h14)
    (cut0_10_9_us r 4 h11)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut3_0_z_9s r 0 h15)
    (cut3_4_z_us r 0 3 h19)
    (cut3_10_z_us r 0 4 h18)
    (cut3_8_z_10s r 0 h9)
    (cut3_9_z_8s r 0 h10)
    (cut4_0_z_9s r 3 h13)
    (cut4_3_z_us r 3 0 h20)
    (cut4_10_z_us r 3 4 h17)
    (cut4_8_z_10s r 3 h7)
    (cut4_9_z_8s r 3 h8)
    (cut10_0_z_up r 4 9)
    (cut10_3_z_up r 4 0)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_0_10_9p r )
    (cut8_3_10_up r 0 h22)
    (cut8_4_10_up r 3 h24)
    (cut8_10_z_up r 10 4 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_3_z_up r 8 0 h23)
    (cut9_4_z_up r 8 3 h25)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed29706 (r : Model) : Yes (asgn r) (seeds 29706) :=
  moveClause r 29706 (sparseMask 0x1f01c0049704af04ea050f05b105ec066d069b06d00745075b076f079e08fd095709610ac10af90b4d30a330a930fd30ff3105313d314532393241324332b932bb33c533c735d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7189 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6793 r) rfl
  let h10 := neg h (eq6792 r) rfl
  let h11 := neg h (eq6733 r) rfl
  let h12 := neg h (eq6732 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6602 r) rfl
  let h16 := neg h (eq6574 r) rfl
  let h17 := neg h (eq6571 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6528 r) rfl
  let h20 := neg h (eq6525 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq953 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq730 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq589 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 0 3 6 4 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h20)
    (cut0_6_9_us r 3 h15)
    (cut0_4_9_6s r h8)
    (cut0_5_9_us r 4 h18)
    (cut0_9_z_5s r 9 h17)
    (cut3_0_z_9s r 0 h19)
    (cut3_6_z_us r 0 3 h25)
    (cut3_4_z_6s r 0 h12)
    (cut3_5_z_us r 0 4 h27)
    (cut3_9_z_5s r 0 h13)
    (cut6_0_z_9s r 3 h14)
    (cut6_3_z_us r 3 0 h29)
    (cut6_4_z_us r 3 6 h28)
    (cut6_5_z_us r 3 4 h26)
    (cut6_9_z_us r 3 5 h21)
    (cut4_0_6_9s r h7)
    (cut4_3_6_us r 0 h11)
    (cut4_6_z_us r 6 3 h24)
    (cut4_5_6_us r 4 h10)
    (cut4_9_6_5s r h6)
    (cut5_0_z_9s r 4 h16)
    (cut5_3_z_us r 4 0 h30)
    (cut5_6_z_us r 4 3 h23)
    (cut5_4_z_6s r 4 h9)
    (cut5_9_z_us r 4 5 h22)
    (cut9_0_z_up r 5 9 h31)
    (cut9_3_z_up r 5 0 h32)
    (cut9_6_z_up r 5 3 h35)
    (cut9_4_z_up r 5 6 h33)
    (cut9_5_z_up r 5 4 h34)

theorem seed29707 (r : Model) : Yes (asgn r) (seeds 29707) :=
  moveClause r 29707 (sparseMask 0x1f01aa01c004af04d904ea050f05b105db05ec0745075b0791079e08b308e308f60909096e0ac10af90b6b30a330a9313d314531b731b932413243327b32bf33c533c733f136df) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7323 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6606 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6528 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq1139 r) rfl
  let h21 := neg h (eq1115 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq943 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq601 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 3 6 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_6_9_us r 3 h17)
    (cut0_4_9_6s r h9)
    (cut0_8_9_us r 4 h15)
    (cut0_9_z_8s r 9 h14)
    (cut3_0_z_9s r 0 h18)
    (cut3_6_z_us r 0 3 h24)
    (cut3_4_z_6s r 0 h13)
    (cut3_8_z_us r 0 4 h21)
    (cut3_9_z_8s r 0 h11)
    (cut6_0_z_9s r 3 h16)
    (cut6_3_z_us r 3 0 h28)
    (cut6_4_z_us r 3 6 h26)
    (cut6_8_z_us r 3 4 h20)
    (cut6_9_z_8s r 3 h7)
    (cut4_0_6_9s r h8)
    (cut4_3_6_us r 0 h12)
    (cut4_6_z_us r 6 3 h23)
    (cut4_8_6_us r 4 h10)
    (cut4_9_6_8s r h6)
    (cut8_0_z_9p r 4 h29)
    (cut8_3_z_us r 4 0 h27)
    (cut8_6_z_us r 4 3 h22)
    (cut8_4_z_us r 4 6 h25)
    (cut8_9_z_up r 4 8 h35)
    (cut9_0_z_up r 8 9 h30)
    (cut9_3_z_up r 8 0 h31)
    (cut9_6_z_up r 8 3 h33)
    (cut9_4_z_up r 8 6 h32)
    (cut9_8_z_up r 8 4 h34)

theorem seed29708 (r : Model) : Yes (asgn r) (seeds 29708) :=
  moveClause r 29708 (sparseMask 0x2504af04ea050f05b105ec0745075b079e093d096109810ac10af90b7130af30b53147314f31f331f532413243329532c133c933cb340336eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6929 r) rfl
  let h9 := neg h (eq6928 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6693 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6534 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq1184 r) rfl
  let h22 := neg h (eq943 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq601 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 3 6 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h19)
    (cut0_6_10_us r 3 h17)
    (cut0_4_10_6s r h9)
    (cut0_9_10_us r 4 h15)
    (cut0_10_z_9s r 10 h14)
    (cut3_0_z_10s r 0 h18)
    (cut3_6_z_us r 0 3 h23)
    (cut3_4_z_6s r 0 h13)
    (cut3_9_z_us r 0 4 h21)
    (cut3_10_z_9s r 0 h11)
    (cut6_0_z_10s r 3 h16)
    (cut6_3_z_us r 3 0 h25)
    (cut6_4_z_us r 3 6 h24)
    (cut6_9_z_us r 3 4 h20)
    (cut6_10_z_9s r 3 h7)
    (cut4_0_6_10s r h8)
    (cut4_3_6_us r 0 h12)
    (cut4_6_z_us r 6 3 h22)
    (cut4_9_6_us r 4 h10)
    (cut4_10_6_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_3_z_up r 4 0 h26)
    (cut9_6_z_up r 4 3 h28)
    (cut9_4_z_up r 4 6 h27)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_6_z_up r 9 3)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed29709 (r : Model) : Yes (asgn r) (seeds 29709) :=
  moveClause r 29709 (sparseMask 0x25049704c5051505c7066d06af0807081b082d097109bf09cd0ac10b030b4d30af30b531073109310f3185318d323b3255325732c532c73433343535dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7194 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq6579 r) rfl
  let h17 := neg h (eq6576 r) rfl
  let h18 := neg h (eq6575 r) rfl
  let h19 := neg h (eq6534 r) rfl
  let h20 := neg h (eq6531 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq589 r) rfl
  sixTest r.q 0 3 7 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h20)
    (cut0_7_10_us r 3 h15)
    (cut0_4_10_7s r h8)
    (cut0_5_10_us r 4 h18)
    (cut0_10_z_5s r 10 h17)
    (cut3_0_z_10s r 0 h19)
    (cut3_7_z_us r 0 3 h25)
    (cut3_4_z_7s r 0 h12)
    (cut3_5_z_us r 0 4 h27)
    (cut3_10_z_5s r 0 h13)
    (cut7_0_z_10s r 3 h14)
    (cut7_3_z_us r 3 0 h29)
    (cut7_4_z_us r 3 7 h28)
    (cut7_5_z_us r 3 4 h26)
    (cut7_10_z_us r 3 5 h21)
    (cut4_0_7_10s r h7)
    (cut4_3_7_us r 0 h11)
    (cut4_7_z_us r 7 3 h24)
    (cut4_5_7_us r 4 h10)
    (cut4_10_7_5s r h6)
    (cut5_0_z_10s r 4 h16)
    (cut5_3_z_us r 4 0 h30)
    (cut5_7_z_us r 4 3 h23)
    (cut5_4_z_7s r 4 h9)
    (cut5_10_z_us r 4 5 h22)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_7_z_up r 5 3)
    (cut10_4_z_up r 5 7)
    (cut10_5_z_up r 5 4)

theorem seed29710 (r : Model) : Yes (asgn r) (seeds 29710) :=
  moveClause r 29710 (sparseMask 0x2504af04c5051505c7074507810807081b083d097509c709cd0ac10b030b5930af30b531473149314f3185318d324f3255325732c932cb3433343536d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6608 r) rfl
  let h18 := neg h (eq6607 r) rfl
  let h19 := neg h (eq6534 r) rfl
  let h20 := neg h (eq6531 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq932 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq601 r) rfl
  sixTest r.q 0 3 7 4 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h20)
    (cut0_7_10_us r 3 h15)
    (cut0_4_10_7s r h8)
    (cut0_6_10_us r 4 h18)
    (cut0_10_z_6s r 10 h17)
    (cut3_0_z_10s r 0 h19)
    (cut3_7_z_us r 0 3 h25)
    (cut3_4_z_7s r 0 h12)
    (cut3_6_z_us r 0 4 h27)
    (cut3_10_z_6s r 0 h13)
    (cut7_0_z_10s r 3 h14)
    (cut7_3_z_us r 3 0 h29)
    (cut7_4_z_us r 3 7 h28)
    (cut7_6_z_us r 3 4 h26)
    (cut7_10_z_us r 3 6 h21)
    (cut4_0_7_10s r h7)
    (cut4_3_7_us r 0 h11)
    (cut4_7_z_us r 7 3 h24)
    (cut4_6_7_us r 4 h10)
    (cut4_10_7_6s r h6)
    (cut6_0_z_10s r 4 h16)
    (cut6_3_z_us r 4 0 h30)
    (cut6_7_z_us r 4 3 h23)
    (cut6_4_z_7s r 4 h9)
    (cut6_10_z_us r 4 6 h22)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_7_z_up r 6 3)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)

theorem seed29711 (r : Model) : Yes (asgn r) (seeds 29711) :=
  moveClause r 29711 (sparseMask 0x1f01aa01c004c504d904ea051505c705db05ec0807081b084b085608b308ef08f609090968096e0ac10b030b6b30a330a9317b318331b731b932553257327b32cd342f343137cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7441 r) rfl
  let h7 := neg h (eq6980 r) rfl
  let h8 := neg h (eq6979 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6633 r) rfl
  let h17 := neg h (eq6528 r) rfl
  let h18 := neg h (eq6525 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1039 r) rfl
  let h23 := neg h (eq1029 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := pos h (eq214 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 3 7 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h18)
    (cut0_7_9_us r 3 h16)
    (cut0_4_9_7s r h8)
    (cut0_8_9_us r 4 h14)
    (cut0_9_z_8s r 9 h13)
    (cut3_0_z_9s r 0 h17)
    (cut3_7_z_us r 0 3 h23)
    (cut3_4_z_7s r 0 h12)
    (cut3_8_z_us r 0 4 h20)
    (cut3_9_z_8s r 0 h10)
    (cut7_0_z_9s r 3 h15)
    (cut7_3_z_us r 3 0 h27)
    (cut7_4_z_us r 3 7 h25)
    (cut7_8_z_us r 3 4 h19)
    (cut7_9_z_8p r 3 h34)
    (cut4_0_7_9s r h7)
    (cut4_3_7_us r 0 h11)
    (cut4_7_z_us r 7 3 h22)
    (cut4_8_7_us r 4 h9)
    (cut4_9_7_8s r h6)
    (cut8_0_z_9p r 4 h28)
    (cut8_3_z_us r 4 0 h26)
    (cut8_7_z_us r 4 3 h21)
    (cut8_4_z_us r 4 7 h24)
    (cut8_9_z_up r 4 8 h35)
    (cut9_0_z_up r 8 9 h29)
    (cut9_3_z_up r 8 0 h30)
    (cut9_7_z_up r 8 3 h32)
    (cut9_4_z_up r 8 7 h31)
    (cut9_8_z_up r 8 4 h33)

theorem seed29712 (r : Model) : Yes (asgn r) (seeds 29712) :=
  moveClause r 29712 (sparseMask 0x2504c504ea051505c705ec0807081b0856093d0969098109ca0ac10b030b7130af30b53185318d31f331f532553257329532cf3433343537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6982 r) rfl
  let h8 := neg h (eq6981 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6638 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6531 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1029 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq612 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 3 7 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h18)
    (cut0_7_10_us r 3 h16)
    (cut0_4_10_7s r h8)
    (cut0_9_10_us r 4 h14)
    (cut0_10_z_9s r 10 h13)
    (cut3_0_z_10s r 0 h17)
    (cut3_7_z_us r 0 3 h22)
    (cut3_4_z_7s r 0 h12)
    (cut3_9_z_us r 0 4 h20)
    (cut3_10_z_9s r 0 h10)
    (cut7_0_z_10s r 3 h15)
    (cut7_3_z_us r 3 0 h24)
    (cut7_4_z_us r 3 7 h23)
    (cut7_9_z_us r 3 4 h19)
    (cut7_10_z_9p r 3 h28)
    (cut4_0_7_10s r h7)
    (cut4_3_7_us r 0 h11)
    (cut4_7_z_us r 7 3 h21)
    (cut4_9_7_us r 4 h9)
    (cut4_10_7_9s r h6)
    (cut9_0_z_10p r 4)
    (cut9_3_z_up r 4 0 h25)
    (cut9_7_z_up r 4 3 h27)
    (cut9_4_z_up r 4 7 h26)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_3_z_up r 9 0)
    (cut10_7_z_up r 9 3)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

theorem seed29713 (r : Model) : Yes (asgn r) (seeds 29713) :=
  moveClause r 29713 (sparseMask 0x2501a6049704d9051b05db066d06c108b308c508d5097109bf09d00ac10b0b0b4d30af30b531073109310f31bf323b326b326d32d332d5346f347135e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7198 r) rfl
  let h7 := neg h (eq7012 r) rfl
  let h8 := neg h (eq7011 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6575 r) rfl
  let h18 := neg h (eq6534 r) rfl
  let h19 := neg h (eq6531 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq589 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 8 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h19)
    (cut0_8_10_us r 3 h14)
    (cut0_4_10_8s r h8)
    (cut0_5_10_us r 4 h17)
    (cut0_10_z_5s r 10 h16)
    (cut3_0_z_10s r 0 h18)
    (cut3_8_z_us r 0 3 h23)
    (cut3_4_z_8s r 0 h12)
    (cut3_5_z_us r 0 4 h25)
    (cut3_10_z_5s r 0 h13)
    (cut8_0_z_10p r 3 h29)
    (cut8_3_z_us r 3 0 h27)
    (cut8_4_z_us r 3 8 h26)
    (cut8_5_z_us r 3 4 h24)
    (cut8_10_z_up r 3 5 h30)
    (cut4_0_8_10s r h7)
    (cut4_3_8_us r 0 h11)
    (cut4_8_z_us r 8 3 h22)
    (cut4_5_8_us r 4 h10)
    (cut4_10_8_5s r h6)
    (cut5_0_z_10s r 4 h15)
    (cut5_3_z_us r 4 0 h28)
    (cut5_8_z_us r 4 3 h21)
    (cut5_4_z_8s r 4 h9)
    (cut5_10_z_us r 4 5 h20)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_8_z_up r 5 3)
    (cut10_4_z_up r 5 8)
    (cut10_5_z_up r 5 4)

theorem seed29714 (r : Model) : Yes (asgn r) (seeds 29714) :=
  moveClause r 29714 (sparseMask 0x2501a604d904ea052105da05ec08b308f6093d094b096e097d09d00ac10b110b6b30af30b531bf31c131f3327d3283328532ef349334953881) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq7030 r) rfl
  let h8 := neg h (eq7029 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6693 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6534 r) rfl
  let h17 := neg h (eq6531 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq1184 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := pos h (eq212 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 9 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_10_us r 0 h17)
    (cut0_9_10_us r 3 h13)
    (cut0_4_10_9s r h8)
    (cut0_8_10_us r 4 h15)
    (cut0_10_z_8s r 10 h14)
    (cut3_0_z_10s r 0 h16)
    (cut3_9_z_us r 0 3 h19)
    (cut3_4_z_9s r 0 h11)
    (cut3_8_z_us r 0 4 h20)
    (cut3_10_z_8s r 0 h12)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h23)
    (cut9_4_z_up r 3 9 h25)
    (cut9_8_z_up r 3 4 h26)
    (cut9_10_z_up r 3 8)
    (cut4_0_9_10s r h7)
    (cut4_3_9_us r 0 h10)
    (cut4_9_z_us r 9 3 h18)
    (cut4_8_9_us r 4 h9)
    (cut4_10_9_8s r h6)
    (cut8_0_z_10p r 4 h22)
    (cut8_3_z_us r 4 0 h21)
    (cut8_9_z_up r 4 3 h27)
    (cut8_4_z_9p r 4 h24)
    (cut8_10_z_up r 4 8 h28)
    (cut10_0_z_up r 8 10)
    (cut10_3_z_up r 8 0)
    (cut10_9_z_up r 8 3)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed29715 (r : Model) : Yes (asgn r) (seeds 29715) :=
  moveClause r 29715 (sparseMask 0x1f01c004af04ea05270745079e0901096109a909b509c70ac10b150b5930a330a9313d313f314531f5324d329b329d32f732f93493349536f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7334 r) rfl
  let h7 := neg h (eq7030 r) rfl
  let h8 := neg h (eq7029 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6528 r) rfl
  let h19 := neg h (eq6525 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq601 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 3 10 4 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h19)
    (cut0_10_9_us r 3 h14)
    (cut0_4_9_10s r h8)
    (cut0_6_9_us r 4 h17)
    (cut0_9_z_6s r 9 h16)
    (cut3_0_z_9s r 0 h18)
    (cut3_10_z_us r 0 3 h22)
    (cut3_4_z_10s r 0 h12)
    (cut3_6_z_us r 0 4 h24)
    (cut3_9_z_6s r 0 h13)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_9_z_up r 3 6)
    (cut4_0_10_9s r h7)
    (cut4_3_10_us r 0 h11)
    (cut4_10_z_us r 10 3 h21)
    (cut4_6_10_us r 4 h10)
    (cut4_9_10_6s r h6)
    (cut6_0_z_9s r 4 h15)
    (cut6_3_z_us r 4 0 h25)
    (cut6_10_z_us r 4 3 h20)
    (cut6_4_z_10s r 4 h9)
    (cut6_9_z_us r 4 6 h23)
    (cut9_0_z_up r 6 9 h26)
    (cut9_3_z_up r 6 0 h27)
    (cut9_10_z_up r 6 3)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h28)

theorem seed29716 (r : Model) : Yes (asgn r) (seeds 29716) :=
  moveClause r 29716 (sparseMask 0x1f01aa01c004d904ea052705d808b308f60909096e09a909b509d00ac10b150b6b30a330a931b731b931f5327b329b329d32ff34933495388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7538 r) rfl
  let h7 := neg h (eq7030 r) rfl
  let h8 := neg h (eq7029 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6528 r) rfl
  let h17 := neg h (eq6525 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := pos h (eq214 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 3 10 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_3_9_us r 0 h17)
    (cut0_10_9_us r 3 h13)
    (cut0_4_9_10s r h8)
    (cut0_8_9_us r 4 h15)
    (cut0_9_z_8s r 9 h14)
    (cut3_0_z_9s r 0 h16)
    (cut3_10_z_us r 0 3 h19)
    (cut3_4_z_10s r 0 h11)
    (cut3_8_z_us r 0 4 h20)
    (cut3_9_z_8s r 0 h12)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_9_z_up r 3 8)
    (cut4_0_10_9s r h7)
    (cut4_3_10_us r 0 h10)
    (cut4_10_z_us r 10 3 h18)
    (cut4_8_10_us r 4 h9)
    (cut4_9_10_8s r h6)
    (cut8_0_z_9p r 4 h22)
    (cut8_3_z_us r 4 0 h21)
    (cut8_10_z_up r 4 3 h28)
    (cut8_4_z_10p r 4 h25)
    (cut8_9_z_up r 4 8 h27)
    (cut9_0_z_up r 8 9 h23)
    (cut9_3_z_up r 8 0 h24)
    (cut9_10_z_up r 8 3)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h26)

theorem seed29717 (r : Model) : Yes (asgn r) (seeds 29717) :=
  moveClause r 29717 (sparseMask 0x2501a60267028102c30547059905db063d068506c1086508d5097d09d00a1d0b230b2530ab30b130cb30cd30f73107310f31c131c332b332e133713373) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq6546 r) rfl
  let h16 := neg h (eq6545 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1132 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq800 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq718 r) rfl
  let h25 := neg h (eq677 r) rfl
  let h26 := neg h (eq355 r) rfl
  let h27 := neg h (eq322 r) rfl
  let h28 := neg h (eq309 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 1 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h16)
    (cut0_1_10_us r 4 h18)
    (cut0_5_10_us r 1 h13)
    (cut0_8_10_5s r h7)
    (cut0_10_z_8s r 10 h11)
    (cut4_0_z_10s r 0 h15)
    (cut4_1_z_us r 0 4 h28)
    (cut4_5_z_us r 0 1 h21)
    (cut4_8_z_5s r 0 h9)
    (cut4_10_z_8s r 0 h8)
    (cut1_0_z_10s r 4 h17)
    (cut1_4_z_us r 4 0 h25)
    (cut1_5_z_us r 4 1 h22)
    (cut1_8_z_5s r 4 h14)
    (cut1_10_z_8s r 4 h10)
    (cut5_0_z_10s r 1 h12)
    (cut5_4_z_us r 1 0 h24)
    (cut5_1_z_us r 1 4 h27)
    (cut5_8_z_us r 1 5 h19)
    (cut5_10_z_8s r 1 h6)
    (cut8_0_z_10p r 5 h29)
    (cut8_4_z_us r 5 0 h23)
    (cut8_1_z_us r 5 4 h26)
    (cut8_5_z_us r 5 1 h20)
    (cut8_10_z_up r 5 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_1_z_up r 8 4)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)

theorem seed29718 (r : Model) : Yes (asgn r) (seeds 29718) :=
  moveClause r 29718 (sparseMask 0x25026702d4054705ec06f9079e0921094b096109750a490b230b2530ab30b130cb30cd3149314b31df31e331f332c332e732e93403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 4 1 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h18)
    (cut0_1_10_us r 4 h20)
    (cut0_9_10_us r 1 h12)
    (cut0_6_10_9s r h7)
    (cut0_10_z_6s r 10 h16)
    (cut4_0_z_10s r 0 h17)
    (cut4_1_z_us r 0 4 h25)
    (cut4_9_z_us r 0 1 h22)
    (cut4_6_z_9s r 0 h10)
    (cut4_10_z_6s r 0 h11)
    (cut1_0_z_10s r 4 h19)
    (cut1_4_z_us r 4 0 h24)
    (cut1_9_z_us r 4 1 h23)
    (cut1_6_z_9s r 4 h14)
    (cut1_10_z_6s r 4 h15)
    (cut9_0_z_10p r 1)
    (cut9_4_z_up r 1 0 h27)
    (cut9_1_z_up r 1 4 h26)
    (cut9_6_z_up r 1 9 h28)
    (cut9_10_z_up r 1 6)
    (cut6_0_9_10s r h6)
    (cut6_4_9_us r 0 h9)
    (cut6_1_9_us r 4 h13)
    (cut6_9_z_us r 9 1 h21)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_1_z_up r 6 4)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)

theorem seed29719 (r : Model) : Yes (asgn r) (seeds 29719) :=
  moveClause r 29719 (sparseMask 0x1f01c0026702d4054705ec062108fd099109b509bf0a4d0b230b25309f30a530c730c930ff310131f5320b320f32b532f332f5339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 4 1 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h18)
    (cut0_1_9_us r 4 h20)
    (cut0_10_9_us r 1 h14)
    (cut0_5_9_10s r h7)
    (cut0_9_z_5s r 9 h16)
    (cut4_0_z_9s r 0 h17)
    (cut4_1_z_us r 0 4 h25)
    (cut4_10_z_us r 0 1 h22)
    (cut4_5_z_10s r 0 h10)
    (cut4_9_z_5s r 0 h11)
    (cut1_0_z_9s r 4 h19)
    (cut1_4_z_us r 4 0 h24)
    (cut1_10_z_us r 4 1 h23)
    (cut1_5_z_10s r 4 h13)
    (cut1_9_z_5s r 4 h15)
    (cut10_0_z_up r 1 9)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut5_0_10_9s r h6)
    (cut5_4_10_us r 0 h9)
    (cut5_1_10_us r 4 h12)
    (cut5_10_z_us r 10 1 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h26)
    (cut9_4_z_up r 5 0 h28)
    (cut9_1_z_up r 5 4 h27)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)

theorem seed29720 (r : Model) : Yes (asgn r) (seeds 29720) :=
  moveClause r 29720 (sparseMask 0x1f01c0026702d4054705ec06ff0901099109b509c70a4d0b230b25309f30a530c730c9313f314131f53213321732c132f732f93411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq1154 r) rfl
  let h6 := neg h (eq7034 r) rfl
  let h7 := neg h (eq7033 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq309 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 0 4 1 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h18)
    (cut0_1_9_us r 4 h20)
    (cut0_10_9_us r 1 h14)
    (cut0_6_9_10s r h7)
    (cut0_9_z_6s r 9 h16)
    (cut4_0_z_9s r 0 h17)
    (cut4_1_z_us r 0 4 h25)
    (cut4_10_z_us r 0 1 h22)
    (cut4_6_z_10s r 0 h10)
    (cut4_9_z_6s r 0 h11)
    (cut1_0_z_9s r 4 h19)
    (cut1_4_z_us r 4 0 h24)
    (cut1_10_z_us r 4 1 h23)
    (cut1_6_z_10s r 4 h13)
    (cut1_9_z_6s r 4 h15)
    (cut10_0_z_up r 1 9)
    (cut10_4_z_up r 1 0)
    (cut10_1_z_up r 1 4)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut6_0_10_9s r h6)
    (cut6_4_10_us r 0 h9)
    (cut6_1_10_us r 4 h12)
    (cut6_10_z_us r 10 1 h21)
    (cut6_9_10_us r 6 h8)
    (cut9_0_z_up r 6 9 h26)
    (cut9_4_z_up r 6 0 h28)
    (cut9_1_z_up r 6 4 h27)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)

theorem seed29721 (r : Model) : Yes (asgn r) (seeds 29721) :=
  moveClause r 29721 (sparseMask 0x2501a60375038f03d10563059905db0655068506c1086508d5097d09d00a8b0b230b3330ad30b330cb30cd30f93107310f31c131c532b332e133713373) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6546 r) rfl
  let h16 := neg h (eq6545 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1132 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq812 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq718 r) rfl
  let h25 := neg h (eq691 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq444 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 2 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h16)
    (cut0_2_10_us r 4 h18)
    (cut0_5_10_us r 2 h13)
    (cut0_8_10_5s r h7)
    (cut0_10_z_8s r 10 h11)
    (cut4_0_z_10s r 0 h15)
    (cut4_2_z_us r 0 4 h28)
    (cut4_5_z_us r 0 2 h21)
    (cut4_8_z_5s r 0 h9)
    (cut4_10_z_8s r 0 h8)
    (cut2_0_z_10s r 4 h17)
    (cut2_4_z_us r 4 0 h25)
    (cut2_5_z_us r 4 2 h22)
    (cut2_8_z_5s r 4 h14)
    (cut2_10_z_8s r 4 h10)
    (cut5_0_z_10s r 2 h12)
    (cut5_4_z_us r 2 0 h24)
    (cut5_2_z_us r 2 4 h27)
    (cut5_8_z_us r 2 5 h19)
    (cut5_10_z_8s r 2 h6)
    (cut8_0_z_10p r 5 h29)
    (cut8_4_z_us r 5 0 h23)
    (cut8_2_z_us r 5 4 h26)
    (cut8_5_z_us r 5 2 h20)
    (cut8_10_z_up r 5 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_2_z_up r 8 4)
    (cut10_5_z_up r 8 2)
    (cut10_8_z_up r 8 5)

theorem seed29722 (r : Model) : Yes (asgn r) (seeds 29722) :=
  moveClause r 29722 (sparseMask 0x250375038f03e20563059905ec0655068506d008fd095709810a8b0b230b3330ad30b330cb30cd31033107310f31f531f932b532f133853387) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6894 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6546 r) rfl
  let h16 := neg h (eq6545 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq691 r) rfl
  let h24 := neg h (eq457 r) rfl
  let h25 := neg h (eq444 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 0 4 2 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h16)
    (cut0_2_10_us r 4 h18)
    (cut0_5_10_us r 2 h13)
    (cut0_9_10_5s r h7)
    (cut0_10_z_9s r 10 h11)
    (cut4_0_z_10s r 0 h15)
    (cut4_2_z_us r 0 4 h25)
    (cut4_5_z_us r 0 2 h20)
    (cut4_9_z_5s r 0 h9)
    (cut4_10_z_9s r 0 h8)
    (cut2_0_z_10s r 4 h17)
    (cut2_4_z_us r 4 0 h23)
    (cut2_5_z_us r 4 2 h21)
    (cut2_9_z_5s r 4 h14)
    (cut2_10_z_9s r 4 h10)
    (cut5_0_z_10s r 2 h12)
    (cut5_4_z_us r 2 0 h22)
    (cut5_2_z_us r 2 4 h24)
    (cut5_9_z_us r 2 5 h19)
    (cut5_10_z_9s r 2 h6)
    (cut9_0_z_10p r 5)
    (cut9_4_z_up r 5 0 h27)
    (cut9_2_z_up r 5 4 h26)
    (cut9_5_z_up r 5 2 h28)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_2_z_up r 9 4)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)

theorem seed29723 (r : Model) : Yes (asgn r) (seeds 29723) :=
  moveClause r 29723 (sparseMask 0x25037503d003e2056305da05ec087308f6092f094b096e097d0aaf0b230b3330ad30b330cb30cd31c131c531f131f332e132ef34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 0 4 2 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h14)
    (cut0_2_10_us r 4 h16)
    (cut0_9_10_us r 2 h9)
    (cut0_8_10_9s r h6)
    (cut0_10_z_8s r 10 h12)
    (cut4_0_z_10s r 0 h13)
    (cut4_2_z_us r 0 4 h20)
    (cut4_9_z_us r 0 2 h17)
    (cut4_8_z_9s r 0 h7)
    (cut4_10_z_8s r 0 h8)
    (cut2_0_z_10s r 4 h15)
    (cut2_4_z_us r 4 0 h19)
    (cut2_9_z_us r 4 2 h18)
    (cut2_8_z_9s r 4 h10)
    (cut2_10_z_8s r 4 h11)
    (cut9_0_z_10p r 2)
    (cut9_4_z_up r 2 0 h24)
    (cut9_2_z_up r 2 4 h22)
    (cut9_8_z_up r 2 9 h25)
    (cut9_10_z_up r 2 8)
    (cut8_0_9_10p r )
    (cut8_4_9_up r 0 h23)
    (cut8_2_9_up r 4 h21)
    (cut8_9_z_up r 9 2 h26)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_2_z_up r 8 4)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)

theorem seed29724 (r : Model) : Yes (asgn r) (seeds 29724) :=
  moveClause r 29724 (sparseMask 0x1f01c0037503ce03e2056305d805ec08790909099d09b509d00ab30b230b3330a130a730c730c931b931bd31f5322532df32ff34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7036 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq6527 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 2 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h14)
    (cut0_2_9_us r 4 h16)
    (cut0_10_9_us r 2 h10)
    (cut0_8_9_10s r h6)
    (cut0_9_z_8s r 9 h12)
    (cut4_0_z_9s r 0 h13)
    (cut4_2_z_us r 0 4 h20)
    (cut4_10_z_us r 0 2 h17)
    (cut4_8_z_10s r 0 h7)
    (cut4_9_z_8s r 0 h8)
    (cut2_0_z_9s r 4 h15)
    (cut2_4_z_us r 4 0 h19)
    (cut2_10_z_us r 4 2 h18)
    (cut2_8_z_10s r 4 h9)
    (cut2_9_z_8s r 4 h11)
    (cut10_0_z_up r 2 9)
    (cut10_4_z_up r 2 0)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut8_0_10_9p r )
    (cut8_4_10_up r 0 h24)
    (cut8_2_10_up r 4 h22)
    (cut8_10_z_up r 10 2 h26)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h21)
    (cut9_4_z_up r 8 0 h25)
    (cut9_2_z_up r 8 4 h23)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)

theorem seed29725 (r : Model) : Yes (asgn r) (seeds 29725) :=
  moveClause r 29725 (sparseMask 0x25040704af04c505b105c70745075b0781081b083d097909cd0b030b230b5930cb30cd3147314f31853187318d32413243324932d133b933bb33e736a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6638 r) rfl
  let h17 := neg h (eq6611 r) rfl
  let h18 := neg h (eq6607 r) rfl
  let h19 := neg h (eq6546 r) rfl
  let h20 := neg h (eq6545 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1039 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq932 r) rfl
  let h27 := neg h (eq741 r) rfl
  let h28 := neg h (eq730 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq601 r) rfl
  sixTest r.q 0 4 6 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h20)
    (cut0_6_10_us r 4 h18)
    (cut0_3_10_6s r h9)
    (cut0_7_10_us r 3 h16)
    (cut0_10_z_7s r 10 h15)
    (cut4_0_z_10s r 0 h19)
    (cut4_6_z_us r 0 4 h25)
    (cut4_3_z_6s r 0 h12)
    (cut4_7_z_us r 0 3 h23)
    (cut4_10_z_7s r 0 h10)
    (cut6_0_z_10s r 4 h17)
    (cut6_4_z_us r 4 0 h28)
    (cut6_3_z_us r 4 6 h30)
    (cut6_7_z_us r 4 3 h22)
    (cut6_10_z_7s r 4 h7)
    (cut3_0_6_10s r h8)
    (cut3_4_6_us r 0 h13)
    (cut3_6_z_us r 6 4 h26)
    (cut3_7_6_us r 3 h11)
    (cut3_10_6_7s r h6)
    (cut7_0_z_10s r 3 h14)
    (cut7_4_z_us r 3 0 h27)
    (cut7_6_z_us r 3 4 h24)
    (cut7_3_z_us r 3 6 h29)
    (cut7_10_z_us r 3 7 h21)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_6_z_up r 7 4)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed29726 (r : Model) : Yes (asgn r) (seeds 29726) :=
  moveClause r 29726 (sparseMask 0x1f01aa01c0040704af04d904ea05b105db05ec0745075b0791079e08c508e308f60909096e0b0b0b230b5930c730c9313d314531b731b932413243324b32df33b533b733f136af) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7299 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6919 r) rfl
  let h9 := neg h (eq6918 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6606 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6544 r) rfl
  let h19 := neg h (eq6543 r) rfl
  let h20 := neg h (eq1139 r) rfl
  let h21 := neg h (eq1124 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq943 r) rfl
  let h24 := neg h (eq932 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq601 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 4 6 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h19)
    (cut0_6_9_us r 4 h17)
    (cut0_3_9_6s r h9)
    (cut0_8_9_us r 3 h15)
    (cut0_9_z_8s r 9 h14)
    (cut4_0_z_9s r 0 h18)
    (cut4_6_z_us r 0 4 h23)
    (cut4_3_z_6s r 0 h12)
    (cut4_8_z_us r 0 3 h21)
    (cut4_9_z_8s r 0 h10)
    (cut6_0_z_9s r 4 h16)
    (cut6_4_z_us r 4 0 h26)
    (cut6_3_z_us r 4 6 h28)
    (cut6_8_z_us r 4 3 h20)
    (cut6_9_z_8s r 4 h7)
    (cut3_0_6_9s r h8)
    (cut3_4_6_us r 0 h13)
    (cut3_6_z_us r 6 4 h24)
    (cut3_8_6_us r 3 h11)
    (cut3_9_6_8s r h6)
    (cut8_0_z_9p r 3 h29)
    (cut8_4_z_us r 3 0 h25)
    (cut8_6_z_us r 3 4 h22)
    (cut8_3_z_us r 3 6 h27)
    (cut8_9_z_up r 3 8 h35)
    (cut9_0_z_up r 8 9 h30)
    (cut9_4_z_up r 8 0 h32)
    (cut9_6_z_up r 8 4 h33)
    (cut9_3_z_up r 8 6 h31)
    (cut9_8_z_up r 8 3 h34)

theorem seed29727 (r : Model) : Yes (asgn r) (seeds 29727) :=
  moveClause r 29727 (sparseMask 0x25040704af04ea05b105ec0745075b079e094b096109810b110b230b5930cb30cd3147314f31f331f532413243324d32f133b933bb340336bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6733 r) rfl
  let h13 := neg h (eq6732 r) rfl
  let h14 := neg h (eq6694 r) rfl
  let h15 := neg h (eq6693 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1202 r) rfl
  let h21 := neg h (eq1191 r) rfl
  let h22 := neg h (eq943 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq730 r) rfl
  let h25 := neg h (eq601 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 4 6 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_6_10_us r 4 h17)
    (cut0_3_10_6s r h9)
    (cut0_9_10_us r 3 h15)
    (cut0_10_z_9s r 10 h14)
    (cut4_0_z_10s r 0 h18)
    (cut4_6_z_us r 0 4 h22)
    (cut4_3_z_6s r 0 h12)
    (cut4_9_z_us r 0 3 h21)
    (cut4_10_z_9s r 0 h10)
    (cut6_0_z_10s r 4 h16)
    (cut6_4_z_us r 4 0 h24)
    (cut6_3_z_us r 4 6 h25)
    (cut6_9_z_us r 4 3 h20)
    (cut6_10_z_9s r 4 h7)
    (cut3_0_6_10s r h8)
    (cut3_4_6_us r 0 h13)
    (cut3_6_z_us r 6 4 h23)
    (cut3_9_6_us r 3 h11)
    (cut3_10_6_9s r h6)
    (cut9_0_z_10p r 3)
    (cut9_4_z_up r 3 0 h27)
    (cut9_6_z_up r 3 4 h28)
    (cut9_3_z_up r 3 6 h26)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_6_z_up r 9 4)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed29728 (r : Model) : Yes (asgn r) (seeds 29728) :=
  moveClause r 29728 (sparseMask 0x25040d04c505b105c7075b07810807081b083d097509c709cd0af90b230b6330cb30cd31473149314f3185318d32553257325d325f32c33427342936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6976 r) rfl
  let h8 := neg h (eq6975 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6608 r) rfl
  let h18 := neg h (eq6607 r) rfl
  let h19 := neg h (eq6546 r) rfl
  let h20 := neg h (eq6545 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq1029 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq612 r) rfl
  sixTest r.q 0 4 7 3 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h20)
    (cut0_7_10_us r 4 h15)
    (cut0_3_10_7s r h8)
    (cut0_6_10_us r 3 h18)
    (cut0_10_z_6s r 10 h17)
    (cut4_0_z_10s r 0 h19)
    (cut4_7_z_us r 0 4 h24)
    (cut4_3_z_7s r 0 h12)
    (cut4_6_z_us r 0 3 h27)
    (cut4_10_z_6s r 0 h9)
    (cut7_0_z_10s r 4 h14)
    (cut7_4_z_us r 4 0 h28)
    (cut7_3_z_us r 4 7 h30)
    (cut7_6_z_us r 4 3 h26)
    (cut7_10_z_us r 4 6 h21)
    (cut3_0_7_10s r h7)
    (cut3_4_7_us r 0 h13)
    (cut3_7_z_us r 7 4 h25)
    (cut3_6_7_us r 3 h11)
    (cut3_10_7_6s r h6)
    (cut6_0_z_10s r 3 h16)
    (cut6_4_z_us r 3 0 h29)
    (cut6_7_z_us r 3 4 h23)
    (cut6_3_z_7s r 3 h10)
    (cut6_10_z_us r 3 6 h22)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_7_z_up r 6 4)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed29729 (r : Model) : Yes (asgn r) (seeds 29729) :=
  moveClause r 29729 (sparseMask 0x1f01aa01c0040d04c504d904ea05c705db05ec0807081b084b085608c508ef08f609090968096e0b0b0b230b6330c730c9317b318331b731b932553257326132df34233425379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6974 r) rfl
  let h8 := neg h (eq6973 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6633 r) rfl
  let h17 := neg h (eq6544 r) rfl
  let h18 := neg h (eq6543 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1039 r) rfl
  let h23 := neg h (eq1029 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := pos h (eq214 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 4 7 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h18)
    (cut0_7_9_us r 4 h16)
    (cut0_3_9_7s r h8)
    (cut0_8_9_us r 3 h14)
    (cut0_9_z_8s r 9 h13)
    (cut4_0_z_9s r 0 h17)
    (cut4_7_z_us r 0 4 h22)
    (cut4_3_z_7s r 0 h11)
    (cut4_8_z_us r 0 3 h20)
    (cut4_9_z_8s r 0 h9)
    (cut7_0_z_9s r 4 h15)
    (cut7_4_z_us r 4 0 h25)
    (cut7_3_z_us r 4 7 h27)
    (cut7_8_z_us r 4 3 h19)
    (cut7_9_z_8p r 4 h34)
    (cut3_0_7_9s r h7)
    (cut3_4_7_us r 0 h12)
    (cut3_7_z_us r 7 4 h23)
    (cut3_8_7_us r 3 h10)
    (cut3_9_7_8s r h6)
    (cut8_0_z_9p r 3 h28)
    (cut8_4_z_us r 3 0 h24)
    (cut8_7_z_us r 3 4 h21)
    (cut8_3_z_us r 3 7 h26)
    (cut8_9_z_up r 3 8 h35)
    (cut9_0_z_up r 8 9 h29)
    (cut9_4_z_up r 8 0 h31)
    (cut9_7_z_up r 8 4 h32)
    (cut9_3_z_up r 8 7 h30)
    (cut9_8_z_up r 8 3 h33)

theorem seed29730 (r : Model) : Yes (asgn r) (seeds 29730) :=
  moveClause r 29730 (sparseMask 0x2501a6040d04c504d905c705db0807081b084b08c508ef097d09cc09d00b0b0b230b6330cb30cd3185318d31bf31c132553257326132e13427342937a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6976 r) rfl
  let h8 := neg h (eq6975 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6638 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq1039 r) rfl
  let h23 := neg h (eq1029 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq612 r) rfl
  let h28 := pos h (eq212 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 7 3 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h18)
    (cut0_7_10_us r 4 h16)
    (cut0_3_10_7s r h8)
    (cut0_8_10_us r 3 h14)
    (cut0_10_z_8s r 10 h13)
    (cut4_0_z_10s r 0 h17)
    (cut4_7_z_us r 0 4 h22)
    (cut4_3_z_7s r 0 h11)
    (cut4_8_z_us r 0 3 h20)
    (cut4_10_z_8s r 0 h9)
    (cut7_0_z_10s r 4 h15)
    (cut7_4_z_us r 4 0 h25)
    (cut7_3_z_us r 4 7 h27)
    (cut7_8_z_us r 4 3 h19)
    (cut7_10_z_8p r 4 h29)
    (cut3_0_7_10s r h7)
    (cut3_4_7_us r 0 h12)
    (cut3_7_z_us r 7 4 h23)
    (cut3_8_7_us r 3 h10)
    (cut3_10_7_8s r h6)
    (cut8_0_z_10p r 3 h28)
    (cut8_4_z_us r 3 0 h24)
    (cut8_7_z_us r 3 4 h21)
    (cut8_3_z_us r 3 7 h26)
    (cut8_10_z_up r 3 8 h30)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_7_z_up r 8 4)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed29731 (r : Model) : Yes (asgn r) (seeds 29731) :=
  moveClause r 29731 (sparseMask 0x25040d04c504ea05c705ec0807081b0856094b0969098109ca0b110b230b6330cb30cd3185318d31f331f532553257326332f13427342937b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6976 r) rfl
  let h8 := neg h (eq6975 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6743 r) rfl
  let h12 := neg h (eq6742 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6638 r) rfl
  let h17 := neg h (eq6546 r) rfl
  let h18 := neg h (eq6545 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1029 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq612 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 0 4 7 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h18)
    (cut0_7_10_us r 4 h16)
    (cut0_3_10_7s r h8)
    (cut0_9_10_us r 3 h14)
    (cut0_10_z_9s r 10 h13)
    (cut4_0_z_10s r 0 h17)
    (cut4_7_z_us r 0 4 h21)
    (cut4_3_z_7s r 0 h11)
    (cut4_9_z_us r 0 3 h20)
    (cut4_10_z_9s r 0 h9)
    (cut7_0_z_10s r 4 h15)
    (cut7_4_z_us r 4 0 h23)
    (cut7_3_z_us r 4 7 h24)
    (cut7_9_z_us r 4 3 h19)
    (cut7_10_z_9p r 4 h28)
    (cut3_0_7_10s r h7)
    (cut3_4_7_us r 0 h12)
    (cut3_7_z_us r 7 4 h22)
    (cut3_9_7_us r 3 h10)
    (cut3_10_7_9s r h6)
    (cut9_0_z_10p r 3)
    (cut9_4_z_up r 3 0 h26)
    (cut9_7_z_up r 3 4 h27)
    (cut9_3_z_up r 3 7 h25)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_7_z_up r 9 4)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed29732 (r : Model) : Yes (asgn r) (seeds 29732) :=
  moveClause r 29732 (sparseMask 0x1f01aa01c0030503d103e2059905db05ec068506c106d008a108c508d508f608fd0957096e0a8b0b230b6b30c730c930fd30ff31053199319d31a131a531b732b5345b345d356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7139 r) rfl
  let h7 := neg h (eq7002 r) rfl
  let h8 := neg h (eq7001 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6574 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6570 r) rfl
  let h18 := neg h (eq6544 r) rfl
  let h19 := neg h (eq6543 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq718 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 0 4 8 2 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h19)
    (cut0_8_9_us r 4 h10)
    (cut0_2_9_8s r h8)
    (cut0_5_9_us r 2 h17)
    (cut0_9_z_5s r 9 h16)
    (cut4_0_z_9s r 0 h18)
    (cut4_8_z_us r 0 4 h22)
    (cut4_2_z_8s r 0 h13)
    (cut4_5_z_us r 0 2 h25)
    (cut4_9_z_5s r 0 h9)
    (cut8_0_z_9p r 4 h29)
    (cut8_4_z_us r 4 0 h26)
    (cut8_2_z_us r 4 8 h28)
    (cut8_5_z_us r 4 2 h24)
    (cut8_9_z_up r 4 5 h35)
    (cut2_0_8_9s r h7)
    (cut2_4_8_us r 0 h14)
    (cut2_8_z_us r 8 4 h23)
    (cut2_5_8_us r 2 h12)
    (cut2_9_8_5s r h6)
    (cut5_0_z_9s r 2 h15)
    (cut5_4_z_us r 2 0 h27)
    (cut5_8_z_us r 2 4 h21)
    (cut5_2_z_8s r 2 h11)
    (cut5_9_z_us r 2 5 h20)
    (cut9_0_z_up r 5 9 h30)
    (cut9_4_z_up r 5 0 h32)
    (cut9_8_z_up r 5 4 h34)
    (cut9_2_z_up r 5 8 h31)
    (cut9_5_z_up r 5 2 h33)

theorem seed29733 (r : Model) : Yes (asgn r) (seeds 29733) :=
  moveClause r 29733 (sparseMask 0x2501a6030503d105b105db075b079108a108c508e3097509c709d00a970b230b6b30cb30cd31473149314f3199319d31a931ad31bf32c3345f34613671) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq7004 r) rfl
  let h8 := neg h (eq7003 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1139 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1106 r) rfl
  let h24 := neg h (eq970 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 8 2 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_8_10_us r 4 h10)
    (cut0_2_10_8s r h8)
    (cut0_6_10_us r 2 h17)
    (cut0_10_z_6s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_8_z_us r 0 4 h22)
    (cut4_2_z_8s r 0 h13)
    (cut4_6_z_us r 0 2 h25)
    (cut4_10_z_6s r 0 h9)
    (cut8_0_z_10p r 4 h29)
    (cut8_4_z_us r 4 0 h26)
    (cut8_2_z_us r 4 8 h28)
    (cut8_6_z_us r 4 2 h24)
    (cut8_10_z_up r 4 6 h30)
    (cut2_0_8_10s r h7)
    (cut2_4_8_us r 0 h14)
    (cut2_8_z_us r 8 4 h23)
    (cut2_6_8_us r 2 h12)
    (cut2_10_8_6s r h6)
    (cut6_0_z_10s r 2 h15)
    (cut6_4_z_us r 2 0 h27)
    (cut6_8_z_us r 2 4 h21)
    (cut6_2_z_8s r 2 h11)
    (cut6_10_z_us r 2 6 h20)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_8_z_up r 6 4)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed29734 (r : Model) : Yes (asgn r) (seeds 29734) :=
  moveClause r 29734 (sparseMask 0x2501a6041304d905c705db081b084b08b308c508ef097909cd09d00b030b230b6b30cb30cd31853187318d31bf326b326d3277327932d13467346937a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq7008 r) rfl
  let h8 := neg h (eq7007 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1145 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq741 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := pos h (eq212 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 8 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_8_10_us r 4 h14)
    (cut0_3_10_8s r h8)
    (cut0_7_10_us r 3 h17)
    (cut0_10_z_7s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_8_z_us r 0 4 h22)
    (cut4_3_z_8s r 0 h12)
    (cut4_7_z_us r 0 3 h25)
    (cut4_10_z_7s r 0 h9)
    (cut8_0_z_10p r 4 h29)
    (cut8_4_z_us r 4 0 h26)
    (cut8_3_z_us r 4 8 h28)
    (cut8_7_z_us r 4 3 h24)
    (cut8_10_z_up r 4 7 h30)
    (cut3_0_8_10s r h7)
    (cut3_4_8_us r 0 h13)
    (cut3_8_z_us r 8 4 h23)
    (cut3_7_8_us r 3 h11)
    (cut3_10_8_7s r h6)
    (cut7_0_z_10s r 3 h15)
    (cut7_4_z_us r 3 0 h27)
    (cut7_8_z_us r 3 4 h21)
    (cut7_3_z_8s r 3 h10)
    (cut7_10_z_us r 3 7 h20)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_8_z_up r 7 4)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)

theorem seed29735 (r : Model) : Yes (asgn r) (seeds 29735) :=
  moveClause r 29735 (sparseMask 0x2501a6041304d904ea05db05ec08b308c508f6094b096e09810b110b230b6b30cb30cd31bf31f331f5326b326d327b32f1346734693865) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq7008 r) rfl
  let h8 := neg h (eq7007 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6546 r) rfl
  let h17 := neg h (eq6545 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq1124 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := pos h (eq212 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  sixTest r.q 0 4 8 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h17)
    (cut0_8_10_us r 4 h15)
    (cut0_3_10_8s r h8)
    (cut0_9_10_us r 3 h14)
    (cut0_10_z_9s r 10 h13)
    (cut4_0_z_10s r 0 h16)
    (cut4_8_z_us r 0 4 h19)
    (cut4_3_z_8s r 0 h11)
    (cut4_9_z_us r 0 3 h18)
    (cut4_10_z_9s r 0 h9)
    (cut8_0_z_10p r 4 h23)
    (cut8_4_z_us r 4 0 h21)
    (cut8_3_z_us r 4 8 h22)
    (cut8_9_z_up r 4 3 h27)
    (cut8_10_z_9p r 4)
    (cut3_0_8_10s r h7)
    (cut3_4_8_us r 0 h12)
    (cut3_8_z_us r 8 4 h20)
    (cut3_9_8_us r 3 h10)
    (cut3_10_8_9s r h6)
    (cut9_0_z_10p r 3)
    (cut9_4_z_up r 3 0 h25)
    (cut9_8_z_up r 3 4 h26)
    (cut9_3_z_up r 3 8 h24)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_4_z_up r 9 0)
    (cut10_8_z_up r 9 4)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)

theorem seed29736 (r : Model) : Yes (asgn r) (seeds 29736) :=
  moveClause r 29736 (sparseMask 0x2501f702d405c705ec081b08560921094b0969097909cd0a370b230b7130cb30cd31853187318d31cf31d331e731eb31f332d134db34dd373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq7066 r) rfl
  let h8 := neg h (eq7065 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6677 r) rfl
  let h14 := neg h (eq6675 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 0 4 9 1 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_9_10_us r 4 h10)
    (cut0_1_10_9s r h8)
    (cut0_7_10_us r 1 h17)
    (cut0_10_z_7s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_9_z_us r 0 4 h22)
    (cut4_1_z_9s r 0 h13)
    (cut4_7_z_us r 0 1 h24)
    (cut4_10_z_7s r 0 h9)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h27)
    (cut9_1_z_up r 4 9 h26)
    (cut9_7_z_up r 4 1 h28)
    (cut9_10_z_up r 4 7)
    (cut1_0_9_10s r h7)
    (cut1_4_9_us r 0 h14)
    (cut1_9_z_us r 9 4 h23)
    (cut1_7_9_us r 1 h12)
    (cut1_10_9_7s r h6)
    (cut7_0_z_10s r 1 h15)
    (cut7_4_z_us r 1 0 h25)
    (cut7_9_z_us r 1 4 h21)
    (cut7_1_z_9s r 1 h11)
    (cut7_10_z_us r 1 7 h20)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_9_z_up r 7 4)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed29737 (r : Model) : Yes (asgn r) (seeds 29737) :=
  moveClause r 29737 (sparseMask 0x25030b03e205b105ec075b079e092f094b0961097509c70a970b230b7130cb30cd31473149314f31d131d531e131e531f332c3348b348d3683) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7277 r) rfl
  let h7 := neg h (eq7026 r) rfl
  let h8 := neg h (eq7025 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1177 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq730 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 4 9 2 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_9_10_us r 4 h10)
    (cut0_2_10_9s r h8)
    (cut0_6_10_us r 2 h17)
    (cut0_10_z_6s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_9_z_us r 0 4 h22)
    (cut4_2_z_9s r 0 h13)
    (cut4_6_z_us r 0 2 h24)
    (cut4_10_z_6s r 0 h9)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h27)
    (cut9_2_z_up r 4 9 h26)
    (cut9_6_z_up r 4 2 h28)
    (cut9_10_z_up r 4 6)
    (cut2_0_9_10s r h7)
    (cut2_4_9_us r 0 h14)
    (cut2_9_z_us r 9 4 h23)
    (cut2_6_9_us r 2 h12)
    (cut2_10_9_6s r h6)
    (cut6_0_z_10s r 2 h15)
    (cut6_4_z_us r 2 0 h25)
    (cut6_9_z_us r 2 4 h21)
    (cut6_2_z_9s r 2 h11)
    (cut6_10_z_us r 2 6 h20)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_9_z_up r 6 4)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed29738 (r : Model) : Yes (asgn r) (seeds 29738) :=
  moveClause r 29738 (sparseMask 0x25041904ea05b105ec075b079e093d094b0961097509c70af90b230b7130cb30cd31473149314f31f332833285328b328d32c3348f349136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq1212 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq7028 r) rfl
  let h8 := neg h (eq7027 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6611 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1253 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq730 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 0 4 9 3 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_9_10_us r 4 h14)
    (cut0_3_10_9s r h8)
    (cut0_6_10_us r 3 h17)
    (cut0_10_z_6s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_9_z_us r 0 4 h22)
    (cut4_3_z_9s r 0 h12)
    (cut4_6_z_us r 0 3 h24)
    (cut4_10_z_6s r 0 h9)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h27)
    (cut9_3_z_up r 4 9 h26)
    (cut9_6_z_up r 4 3 h28)
    (cut9_10_z_up r 4 6)
    (cut3_0_9_10s r h7)
    (cut3_4_9_us r 0 h13)
    (cut3_9_z_us r 9 4 h23)
    (cut3_6_9_us r 3 h11)
    (cut3_10_9_6s r h6)
    (cut6_0_z_10s r 3 h15)
    (cut6_4_z_us r 3 0 h25)
    (cut6_9_z_us r 3 4 h21)
    (cut6_3_z_9s r 3 h10)
    (cut6_10_z_us r 3 6 h20)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_9_z_up r 6 4)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)

theorem seed29739 (r : Model) : Yes (asgn r) (seeds 29739) :=
  moveClause r 29739 (sparseMask 0x25041904ea05c705ec081b0856093d094b0969097909cd0b030b230b7130cb30cd31853187318d31f332833285328f329132d1348f349137b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq7028 r) rfl
  let h8 := neg h (eq7027 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1206 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq741 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 0 4 9 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h19)
    (cut0_9_10_us r 4 h14)
    (cut0_3_10_9s r h8)
    (cut0_7_10_us r 3 h17)
    (cut0_10_z_7s r 10 h16)
    (cut4_0_z_10s r 0 h18)
    (cut4_9_z_us r 0 4 h22)
    (cut4_3_z_9s r 0 h12)
    (cut4_7_z_us r 0 3 h24)
    (cut4_10_z_7s r 0 h9)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h27)
    (cut9_3_z_up r 4 9 h26)
    (cut9_7_z_up r 4 3 h28)
    (cut9_10_z_up r 4 7)
    (cut3_0_9_10s r h7)
    (cut3_4_9_us r 0 h13)
    (cut3_9_z_us r 9 4 h23)
    (cut3_7_9_us r 3 h11)
    (cut3_10_9_7s r h6)
    (cut7_0_z_10s r 3 h15)
    (cut7_4_z_us r 3 0 h25)
    (cut7_9_z_us r 3 4 h21)
    (cut7_3_z_9s r 3 h10)
    (cut7_10_z_us r 3 7 h20)
    (cut10_0_z_up r 7 10)
    (cut10_4_z_up r 7 0)
    (cut10_9_z_up r 7 4)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)

theorem seed29740 (r : Model) : Yes (asgn r) (seeds 29740) :=
  moveClause r 29740 (sparseMask 0x2501a6041904d804ea05db05ec08c508f6093d094b096e097d09d00b0b0b230b7130cb30cd31bf31c131f332833285329332e1348f34913865) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq7028 r) rfl
  let h8 := neg h (eq7027 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6693 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6546 r) rfl
  let h17 := neg h (eq6545 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq1184 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := pos h (eq212 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 9 3 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_10_us r 0 h17)
    (cut0_9_10_us r 4 h13)
    (cut0_3_10_9s r h8)
    (cut0_8_10_us r 3 h15)
    (cut0_10_z_8s r 10 h14)
    (cut4_0_z_10s r 0 h16)
    (cut4_9_z_us r 0 4 h18)
    (cut4_3_z_9s r 0 h11)
    (cut4_8_z_us r 0 3 h20)
    (cut4_10_z_8s r 0 h9)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h25)
    (cut9_3_z_up r 4 9 h24)
    (cut9_8_z_up r 4 3 h26)
    (cut9_10_z_up r 4 8)
    (cut3_0_9_10s r h7)
    (cut3_4_9_us r 0 h12)
    (cut3_9_z_us r 9 4 h19)
    (cut3_8_9_us r 3 h10)
    (cut3_10_9_8s r h6)
    (cut8_0_z_10p r 3 h22)
    (cut8_4_z_us r 3 0 h21)
    (cut8_9_z_up r 3 4 h27)
    (cut8_3_z_9p r 3 h23)
    (cut8_10_z_up r 3 8 h28)
    (cut10_0_z_up r 8 10)
    (cut10_4_z_up r 8 0)
    (cut10_9_z_up r 8 4)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)

theorem seed29741 (r : Model) : Yes (asgn r) (seeds 29741) :=
  moveClause r 29741 (sparseMask 0x1f01aa01c0031103ce05db05ec08c508f60909096e099d09b509d00aa90b230b7530c730c931b731b931f532053209322532df348b348d3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7510 r) rfl
  let h7 := neg h (eq7026 r) rfl
  let h8 := neg h (eq7025 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6544 r) rfl
  let h17 := neg h (eq6543 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1232 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := pos h (eq214 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq488 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 10 2 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h17)
    (cut0_10_9_us r 4 h13)
    (cut0_2_9_10s r h8)
    (cut0_8_9_us r 2 h15)
    (cut0_9_z_8s r 9 h14)
    (cut4_0_z_9s r 0 h16)
    (cut4_10_z_us r 0 4 h18)
    (cut4_2_z_10s r 0 h11)
    (cut4_8_z_us r 0 2 h20)
    (cut4_9_z_8s r 0 h9)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_9_z_up r 4 8)
    (cut2_0_10_9s r h7)
    (cut2_4_10_us r 0 h12)
    (cut2_10_z_us r 10 4 h19)
    (cut2_8_10_us r 2 h10)
    (cut2_9_10_8s r h6)
    (cut8_0_z_9p r 2 h22)
    (cut8_4_z_us r 2 0 h21)
    (cut8_10_z_up r 2 4 h28)
    (cut8_2_z_10p r 2 h24)
    (cut8_9_z_up r 2 8 h27)
    (cut9_0_z_up r 8 9 h23)
    (cut9_4_z_up r 8 0 h25)
    (cut9_10_z_up r 8 4)
    (cut9_2_z_10p r 8)
    (cut9_8_z_up r 8 2 h26)

theorem seed29742 (r : Model) : Yes (asgn r) (seeds 29742) :=
  moveClause r 29742 (sparseMask 0x1f01aa01c0041f04d605db05ec08c508f60909096e09a909b509d00b0b0b230b7530c730c931b731b931f5329b329d32ab32df348f34913875) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7526 r) rfl
  let h7 := neg h (eq7028 r) rfl
  let h8 := neg h (eq7027 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6694 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6544 r) rfl
  let h17 := neg h (eq6543 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := pos h (eq214 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq620 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 0 4 10 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut0_4_9_us r 0 h17)
    (cut0_10_9_us r 4 h13)
    (cut0_3_9_10s r h8)
    (cut0_8_9_us r 3 h15)
    (cut0_9_z_8s r 9 h14)
    (cut4_0_z_9s r 0 h16)
    (cut4_10_z_us r 0 4 h18)
    (cut4_3_z_10s r 0 h11)
    (cut4_8_z_us r 0 3 h20)
    (cut4_9_z_8s r 0 h9)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_9_z_up r 4 8)
    (cut3_0_10_9s r h7)
    (cut3_4_10_us r 0 h12)
    (cut3_10_z_us r 10 4 h19)
    (cut3_8_10_us r 3 h10)
    (cut3_9_10_8s r h6)
    (cut8_0_z_9p r 3 h22)
    (cut8_4_z_us r 3 0 h21)
    (cut8_10_z_up r 3 4 h28)
    (cut8_3_z_10p r 3 h24)
    (cut8_9_z_up r 3 8 h27)
    (cut9_0_z_up r 8 9 h23)
    (cut9_4_z_up r 8 0 h25)
    (cut9_10_z_up r 8 4)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h26)

theorem seed29743 (r : Model) : Yes (asgn r) (seeds 29743) :=
  moveClause r 29743 (sparseMask 0x4b00a3018f01ab02c3031503bd03d106ed0781079107cb07f3083d084b086908ef0a4f0a5d0aa13093309931293131313531373139316b316f31af31b33267326933df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6752 r) rfl
  let h10 := neg h (eq6751 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq6599 r) rfl
  let h17 := neg h (eq6598 r) rfl
  let h18 := neg h (eq6596 r) rfl
  let h19 := neg h (eq6592 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1019 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq490 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq396 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 1 0 2 7 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h20)
    (cut1_2_8_us r 0 h10)
    (cut1_7_8_us r 2 h12)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h16)
    (cut0_1_z_8s r 1 h21)
    (cut0_2_z_us r 1 0 h31)
    (cut0_7_z_us r 1 2 h26)
    (cut0_6_z_7s r 1 h19)
    (cut0_8_z_6s r 1 h17)
    (cut2_1_z_8s r 0 h9)
    (cut2_0_z_us r 0 1 h35)
    (cut2_7_z_us r 0 2 h25)
    (cut2_6_z_7s r 0 h14)
    (cut2_8_z_6s r 0 h15)
    (cut7_1_z_8s r 2 h11)
    (cut7_0_z_us r 2 1 h34)
    (cut7_2_z_us r 2 0 h30)
    (cut7_6_z_us r 2 7 h28)
    (cut7_8_z_us r 2 6 h22)
    (cut6_1_7_8s r h6)
    (cut6_0_7_us r 1 h18)
    (cut6_2_7_us r 0 h13)
    (cut6_7_z_us r 7 2 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h32)
    (cut8_0_z_us r 6 1 h33)
    (cut8_2_z_us r 6 0 h29)
    (cut8_7_z_us r 6 2 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29744 (r : Model) : Yes (asgn r) (seeds 29744) :=
  moveClause r 29744 (sparseMask 0x4100a3018f01ab02af02c3031503bd03d1061506c107b1084b087d08a108d508ef0a4f0a5d0aa93087308d30eb30ed30ef30f330fb317531a131a5325132533369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq6569 r) rfl
  let h16 := neg h (eq6565 r) rfl
  let h17 := neg h (eq6563 r) rfl
  let h18 := neg h (eq6562 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1106 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq396 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 1 0 2 8 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_2_7_us r 0 h11)
    (cut1_8_7_us r 2 h14)
    (cut1_5_7_8s r h7)
    (cut1_7_z_5s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_2_z_us r 1 0 h30)
    (cut0_8_z_us r 1 2 h25)
    (cut0_5_z_8s r 1 h16)
    (cut0_7_z_5s r 1 h19)
    (cut2_1_z_7s r 0 h10)
    (cut2_0_z_us r 0 1 h35)
    (cut2_8_z_us r 0 2 h24)
    (cut2_5_z_8s r 0 h13)
    (cut2_7_z_5s r 0 h17)
    (cut8_1_z_us r 2 7 h31)
    (cut8_0_z_us r 2 1 h33)
    (cut8_2_z_us r 2 0 h28)
    (cut8_5_z_us r 2 8 h27)
    (cut8_7_z_us r 2 5 h26)
    (cut5_1_8_7s r h6)
    (cut5_0_8_us r 1 h15)
    (cut5_2_8_us r 0 h12)
    (cut5_8_z_us r 8 2 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_1_z_us r 5 7 h32)
    (cut7_0_z_us r 5 1 h34)
    (cut7_2_z_us r 5 0 h29)
    (cut7_8_z_us r 5 2 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29745 (r : Model) : Yes (asgn r) (seeds 29745) :=
  moveClause r 29745 (sparseMask 0x4100a3018f01ab02af02c3031503bd03d106f3079107b5084b087d08a108e308ef0a4f0a5d0aa93087308d312b312d312f3133313b317531a931ad3251325333eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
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
  sixTest r.q 1 0 2 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_2_7_us r 0 h11)
    (cut1_8_7_us r 2 h14)
    (cut1_6_7_8s r h7)
    (cut1_7_z_6s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_2_z_us r 1 0 h30)
    (cut0_8_z_us r 1 2 h25)
    (cut0_6_z_8s r 1 h16)
    (cut0_7_z_6s r 1 h19)
    (cut2_1_z_7s r 0 h10)
    (cut2_0_z_us r 0 1 h35)
    (cut2_8_z_us r 0 2 h24)
    (cut2_6_z_8s r 0 h13)
    (cut2_7_z_6s r 0 h17)
    (cut8_1_z_us r 2 7 h31)
    (cut8_0_z_us r 2 1 h33)
    (cut8_2_z_us r 2 0 h28)
    (cut8_6_z_us r 2 8 h27)
    (cut8_7_z_us r 2 6 h26)
    (cut6_1_8_7s r h6)
    (cut6_0_8_us r 1 h15)
    (cut6_2_8_us r 0 h12)
    (cut6_8_z_us r 8 2 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_1_z_us r 6 7 h32)
    (cut7_0_z_us r 6 1 h34)
    (cut7_2_z_us r 6 0 h29)
    (cut7_8_z_us r 6 2 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29746 (r : Model) : Yes (asgn r) (seeds 29746) :=
  moveClause r 29746 (sparseMask 0x5f00a301c0031503e2061b06d00913092f095709710a4f0a5d0aaf30ab30b130fd31053109310b310d31d931dd322732973299338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq1210 r) rfl
  let h6 := neg h (eq7554 r) rfl
  let h7 := neg h (eq7553 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6776 r) rfl
  let h10 := neg h (eq6775 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6574 r) rfl
  let h18 := neg h (eq6570 r) rfl
  let h19 := neg h (eq6532 r) rfl
  let h20 := neg h (eq6529 r) rfl
  let h21 := neg h (eq1197 r) rfl
  let h22 := neg h (eq1177 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq396 r) rfl
  let h25 := neg h (eq83 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 1 0 2 9 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h19)
    (cut1_2_10_us r 0 h10)
    (cut1_9_10_us r 2 h11)
    (cut1_5_10_9s r h7)
    (cut1_10_z_5s r 10 h15)
    (cut0_1_z_10s r 1 h20)
    (cut0_2_z_us r 1 0 h24)
    (cut0_9_z_us r 1 2 h23)
    (cut0_5_z_9s r 1 h18)
    (cut0_10_z_5s r 1 h16)
    (cut2_1_z_10s r 0 h9)
    (cut2_0_z_us r 0 1 h25)
    (cut2_9_z_us r 0 2 h22)
    (cut2_5_z_9s r 0 h13)
    (cut2_10_z_5s r 0 h14)
    (cut9_1_z_10p r 2)
    (cut9_0_z_up r 2 1 h26)
    (cut9_2_z_up r 2 0 h27)
    (cut9_5_z_up r 2 9 h28)
    (cut9_10_z_up r 2 5)
    (cut5_1_9_10s r h6)
    (cut5_0_9_us r 1 h17)
    (cut5_2_9_us r 0 h12)
    (cut5_9_z_us r 9 2 h21)
    (cut5_10_9_us r 5 h8)
    (cut10_1_z_up r 5 10)
    (cut10_0_z_up r 5 1)
    (cut10_2_z_up r 5 0)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed29747 (r : Model) : Yes (asgn r) (seeds 29747) :=
  moveClause r 29747 (sparseMask 0x5500a301c002d4031503e2062108fd0985099d09bf0a4f0a5d0ab3309f30a530ff310131033107310f31f7320d3211327f3281339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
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
  sixTest r.q 1 0 2 10 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_2_9_us r 0 h10)
    (cut1_10_9_us r 2 h13)
    (cut1_5_9_10s r h7)
    (cut1_9_z_5s r 9 h17)
    (cut0_1_z_9s r 1 h20)
    (cut0_2_z_us r 1 0 h24)
    (cut0_10_z_us r 1 2 h23)
    (cut0_5_z_10s r 1 h15)
    (cut0_9_z_5s r 1 h18)
    (cut2_1_z_9s r 0 h9)
    (cut2_0_z_us r 0 1 h25)
    (cut2_10_z_us r 0 2 h22)
    (cut2_5_z_10s r 0 h12)
    (cut2_9_z_5s r 0 h16)
    (cut10_1_z_up r 2 9)
    (cut10_0_z_up r 2 1)
    (cut10_2_z_up r 2 0)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_1_10_9s r h6)
    (cut5_0_10_us r 1 h14)
    (cut5_2_10_us r 0 h11)
    (cut5_10_z_us r 10 2 h21)
    (cut5_9_10_us r 5 h8)
    (cut9_1_z_up r 5 9 h27)
    (cut9_0_z_up r 5 1 h26)
    (cut9_2_z_up r 5 0 h28)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed29748 (r : Model) : Yes (asgn r) (seeds 29748) :=
  moveClause r 29748 (sparseMask 0x5f00dd014501c00423049704ea0625066d06d008fd095709810a4f0ac10aed30ab30b130ff31f531f731fb31ff320b320f3239329533873541) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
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
  sixTest r.q 1 0 3 5 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h17)
    (cut1_3_10_us r 0 h13)
    (cut1_5_10_us r 3 h11)
    (cut1_9_10_5s r h6)
    (cut1_10_z_9s r 10 h14)
    (cut0_1_z_10s r 1 h18)
    (cut0_3_z_us r 1 0 h23)
    (cut0_5_z_us r 1 3 h21)
    (cut0_9_z_5s r 1 h16)
    (cut0_10_z_9s r 1 h15)
    (cut3_1_z_10s r 0 h12)
    (cut3_0_z_us r 0 1 h25)
    (cut3_5_z_us r 0 3 h20)
    (cut3_9_z_5s r 0 h9)
    (cut3_10_z_9s r 0 h8)
    (cut5_1_z_10s r 3 h10)
    (cut5_0_z_us r 3 1 h24)
    (cut5_3_z_us r 3 0 h22)
    (cut5_9_z_us r 3 5 h19)
    (cut5_10_z_9s r 3 h7)
    (cut9_1_z_10p r 5)
    (cut9_0_z_up r 5 1 h26)
    (cut9_3_z_up r 5 0 h27)
    (cut9_5_z_up r 5 3 h28)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_0_z_up r 9 1)
    (cut10_3_z_up r 9 0)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)

theorem seed29749 (r : Model) : Yes (asgn r) (seeds 29749) :=
  moveClause r 29749 (sparseMask 0x4100dd016d018f02af042304af04c50609069b06af07030745076f078107b1083d0a4f0ac10af93087308d30df30e730eb30ed315131553169316d323532453247334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq601 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 0 3 6 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_3_7_us r 0 h15)
    (cut1_6_7_us r 3 h13)
    (cut1_5_7_6s r h7)
    (cut1_7_z_5s r 7 h16)
    (cut0_1_z_7s r 1 h21)
    (cut0_3_z_us r 1 0 h31)
    (cut0_6_z_us r 1 3 h26)
    (cut0_5_z_6s r 1 h19)
    (cut0_7_z_5s r 1 h17)
    (cut3_1_z_7s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_6_z_us r 0 3 h25)
    (cut3_5_z_6s r 0 h10)
    (cut3_7_z_5s r 0 h11)
    (cut6_1_z_7s r 3 h12)
    (cut6_0_z_us r 3 1 h34)
    (cut6_3_z_us r 3 0 h30)
    (cut6_5_z_us r 3 6 h28)
    (cut6_7_z_us r 3 5 h22)
    (cut5_1_6_7s r h6)
    (cut5_0_6_us r 1 h18)
    (cut5_3_6_us r 0 h9)
    (cut5_6_z_us r 6 3 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_1_z_us r 5 7 h32)
    (cut7_0_z_us r 5 1 h33)
    (cut7_3_z_us r 5 0 h29)
    (cut7_6_z_us r 5 3 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed29750 (r : Model) : Yes (asgn r) (seeds 29750) :=
  moveClause r 29750 (sparseMask 0x4b00dd016d01ab02c3042304af04d90609069b06c107030745076f0791086508e30a4f0ac10af93093309930df30e730f530f7318f319331a731ab32373245324733453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6645 r) rfl
  let h15 := neg h (eq6643 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6520 r) rfl
  let h21 := neg h (eq6517 r) rfl
  let h22 := neg h (eq1139 r) rfl
  let h23 := neg h (eq970 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq601 r) rfl
  let h31 := neg h (eq531 r) rfl
  let h32 := neg h (eq355 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 0 3 6 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h20)
    (cut1_3_8_us r 0 h15)
    (cut1_6_8_us r 3 h13)
    (cut1_5_8_6s r h7)
    (cut1_8_z_5s r 8 h16)
    (cut0_1_z_8s r 1 h21)
    (cut0_3_z_us r 1 0 h31)
    (cut0_6_z_us r 1 3 h26)
    (cut0_5_z_6s r 1 h19)
    (cut0_8_z_5s r 1 h17)
    (cut3_1_z_8s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_6_z_us r 0 3 h25)
    (cut3_5_z_6s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut6_1_z_8s r 3 h12)
    (cut6_0_z_us r 3 1 h34)
    (cut6_3_z_us r 3 0 h30)
    (cut6_5_z_us r 3 6 h28)
    (cut6_8_z_us r 3 5 h22)
    (cut5_1_6_8s r h6)
    (cut5_0_6_us r 1 h18)
    (cut5_3_6_us r 0 h9)
    (cut5_6_z_us r 6 3 h24)
    (cut5_8_6_us r 5 h8)
    (cut8_1_z_us r 5 8 h32)
    (cut8_0_z_us r 5 1 h33)
    (cut8_3_z_us r 5 0 h29)
    (cut8_6_z_us r 5 3 h23)
    (cut8_5_z_us r 5 6 h27)

theorem seed29751 (r : Model) : Yes (asgn r) (seeds 29751) :=
  moveClause r 29751 (sparseMask 0x5500dd016d018f01c002d4042304af04c504ea070307450781079e07b5083d0856090509690a4f0ac10af9309f30a5312b317d317f31c731cb31df31e331eb3249326333e33633) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7237 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6634 r) rfl
  let h17 := neg h (eq6593 r) rfl
  let h18 := neg h (eq6526 r) rfl
  let h19 := neg h (eq6523 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := neg h (eq1056 r) rfl
  let h22 := neg h (eq962 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq899 r) rfl
  let h25 := neg h (eq612 r) rfl
  let h26 := neg h (eq601 r) rfl
  let h27 := neg h (eq531 r) rfl
  let h28 := neg h (eq201 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq112 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 1 0 3 6 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h18)
    (cut1_3_9_us r 0 h14)
    (cut1_6_9_us r 3 h12)
    (cut1_7_9_6s r h6)
    (cut1_9_z_7s r 9 h15)
    (cut0_1_z_9s r 1 h19)
    (cut0_3_z_us r 1 0 h27)
    (cut0_6_z_us r 1 3 h24)
    (cut0_7_z_6s r 1 h17)
    (cut0_9_z_7s r 1 h16)
    (cut3_1_z_9s r 0 h13)
    (cut3_0_z_us r 0 1 h30)
    (cut3_6_z_us r 0 3 h23)
    (cut3_7_z_6s r 0 h9)
    (cut3_9_z_7s r 0 h8)
    (cut6_1_z_9s r 3 h11)
    (cut6_0_z_us r 3 1 h29)
    (cut6_3_z_us r 3 0 h26)
    (cut6_7_z_us r 3 6 h21)
    (cut6_9_z_7s r 3 h7)
    (cut7_1_z_9s r 6 h10)
    (cut7_0_z_us r 6 1 h28)
    (cut7_3_z_us r 6 0 h25)
    (cut7_6_z_us r 6 3 h22)
    (cut7_9_z_us r 6 7 h20)
    (cut9_1_z_up r 7 9 h32)
    (cut9_0_z_up r 7 1 h31)
    (cut9_3_z_up r 7 0 h33)
    (cut9_6_z_up r 7 3 h34)
    (cut9_7_z_up r 7 6 h35)

theorem seed29752 (r : Model) : Yes (asgn r) (seeds 29752) :=
  moveClause r 29752 (sparseMask 0x5f00dd016d018f042304af04c507030745078107b5083d097909cd0a4f0ac10af930ab30b1312b3187318931fb31ff32133217321f3249326533e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7248 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6640 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6593 r) rfl
  let h18 := neg h (eq6532 r) rfl
  let h19 := neg h (eq6529 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1056 r) rfl
  let h22 := neg h (eq962 r) rfl
  let h23 := neg h (eq932 r) rfl
  let h24 := neg h (eq899 r) rfl
  let h25 := neg h (eq612 r) rfl
  let h26 := neg h (eq601 r) rfl
  let h27 := neg h (eq531 r) rfl
  let h28 := neg h (eq201 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq112 r) rfl
  sixTest r.q 1 0 3 6 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h18)
    (cut1_3_10_us r 0 h14)
    (cut1_6_10_us r 3 h12)
    (cut1_7_10_6s r h6)
    (cut1_10_z_7s r 10 h15)
    (cut0_1_z_10s r 1 h19)
    (cut0_3_z_us r 1 0 h27)
    (cut0_6_z_us r 1 3 h24)
    (cut0_7_z_6s r 1 h17)
    (cut0_10_z_7s r 1 h16)
    (cut3_1_z_10s r 0 h13)
    (cut3_0_z_us r 0 1 h30)
    (cut3_6_z_us r 0 3 h23)
    (cut3_7_z_6s r 0 h9)
    (cut3_10_z_7s r 0 h8)
    (cut6_1_z_10s r 3 h11)
    (cut6_0_z_us r 3 1 h29)
    (cut6_3_z_us r 3 0 h26)
    (cut6_7_z_us r 3 6 h21)
    (cut6_10_z_7s r 3 h7)
    (cut7_1_z_10s r 6 h10)
    (cut7_0_z_us r 6 1 h28)
    (cut7_3_z_us r 6 0 h25)
    (cut7_6_z_us r 6 3 h22)
    (cut7_10_z_us r 6 7 h20)
    (cut10_1_z_up r 7 10)
    (cut10_0_z_up r 7 1)
    (cut10_3_z_up r 7 0)
    (cut10_6_z_up r 7 3)
    (cut10_7_z_up r 7 6)

theorem seed29753 (r : Model) : Yes (asgn r) (seeds 29753) :=
  moveClause r 29753 (sparseMask 0x5500dd016d01ab01c002c202d4042304af04d904ea070307450791079e086908e308f60909096e0a4f0ac10af9309f30a5313531b931bb31c731cb31df31e3324b327b33f13635) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7238 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6665 r) rfl
  let h15 := neg h (eq6664 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6526 r) rfl
  let h18 := neg h (eq6523 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq899 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq215 r) rfl
  let h27 := neg h (eq184 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 3 6 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h17)
    (cut1_3_9_us r 0 h13)
    (cut1_6_9_us r 3 h11)
    (cut1_8_9_6s r h6)
    (cut1_9_z_8s r 9 h14)
    (cut0_1_z_9s r 1 h18)
    (cut0_3_z_us r 1 0 h25)
    (cut0_6_z_us r 1 3 h22)
    (cut0_8_z_6s r 1 h16)
    (cut0_9_z_8s r 1 h15)
    (cut3_1_z_9s r 0 h12)
    (cut3_0_z_us r 0 1 h28)
    (cut3_6_z_us r 0 3 h21)
    (cut3_8_z_6s r 0 h9)
    (cut3_9_z_8s r 0 h8)
    (cut6_1_z_9s r 3 h10)
    (cut6_0_z_us r 3 1 h27)
    (cut6_3_z_us r 3 0 h24)
    (cut6_8_z_us r 3 6 h19)
    (cut6_9_z_8s r 3 h7)
    (cut8_1_z_9p r 6 h30)
    (cut8_0_z_us r 6 1 h26)
    (cut8_3_z_us r 6 0 h23)
    (cut8_6_z_us r 6 3 h20)
    (cut8_9_z_up r 6 8 h35)
    (cut9_1_z_up r 8 9 h31)
    (cut9_0_z_up r 8 1 h29)
    (cut9_3_z_up r 8 0 h32)
    (cut9_6_z_up r 8 3 h33)
    (cut9_8_z_up r 8 6 h34)

theorem seed29754 (r : Model) : Yes (asgn r) (seeds 29754) :=
  moveClause r 29754 (sparseMask 0x5f00dd016d01ab02c0042304af04d9070307450791086908e3097d09d00a4f0ac10af930ab30b1313531c131c331fb31ff32133217324b327d33f5364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7249 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6669 r) rfl
  let h15 := neg h (eq6668 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6532 r) rfl
  let h18 := neg h (eq6529 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq899 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq601 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq215 r) rfl
  let h27 := neg h (eq184 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq353 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 1 0 3 6 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_10_us r 1 h17)
    (cut1_3_10_us r 0 h13)
    (cut1_6_10_us r 3 h11)
    (cut1_8_10_6s r h6)
    (cut1_10_z_8s r 10 h14)
    (cut0_1_z_10s r 1 h18)
    (cut0_3_z_us r 1 0 h25)
    (cut0_6_z_us r 1 3 h22)
    (cut0_8_z_6s r 1 h16)
    (cut0_10_z_8s r 1 h15)
    (cut3_1_z_10s r 0 h12)
    (cut3_0_z_us r 0 1 h28)
    (cut3_6_z_us r 0 3 h21)
    (cut3_8_z_6s r 0 h9)
    (cut3_10_z_8s r 0 h8)
    (cut6_1_z_10s r 3 h10)
    (cut6_0_z_us r 3 1 h27)
    (cut6_3_z_us r 3 0 h24)
    (cut6_8_z_us r 3 6 h19)
    (cut6_10_z_8s r 3 h7)
    (cut8_1_z_10p r 6 h29)
    (cut8_0_z_us r 6 1 h26)
    (cut8_3_z_us r 6 0 h23)
    (cut8_6_z_us r 6 3 h20)
    (cut8_10_z_up r 6 8 h30)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_3_z_up r 8 0)
    (cut10_6_z_up r 8 3)
    (cut10_8_z_up r 8 6)

theorem seed29755 (r : Model) : Yes (asgn r) (seeds 29755) :=
  moveClause r 29755 (sparseMask 0x3700dd016d018f029902af042304af04c5060f06af06e7078107cb0807082d083d0a4f0ac10b03307b308130e130e330e930f131113115312d32333259325b3351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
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
  sixTest r.q 1 0 3 7 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_6_us r 1 h20)
    (cut1_3_6_us r 0 h15)
    (cut1_7_6_us r 3 h13)
    (cut1_5_6_7s r h7)
    (cut1_6_z_5s r 6 h18)
    (cut0_1_z_6s r 1 h21)
    (cut0_3_z_us r 1 0 h30)
    (cut0_7_z_us r 1 3 h25)
    (cut0_5_z_7s r 1 h17)
    (cut0_6_z_5s r 1 h19)
    (cut3_1_z_6s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_7_z_us r 0 3 h24)
    (cut3_5_z_7s r 0 h11)
    (cut3_6_z_5s r 0 h12)
    (cut7_1_z_us r 3 6 h31)
    (cut7_0_z_us r 3 1 h33)
    (cut7_3_z_us r 3 0 h28)
    (cut7_5_z_us r 3 7 h27)
    (cut7_6_z_us r 3 5 h26)
    (cut5_1_7_6s r h6)
    (cut5_0_7_us r 1 h16)
    (cut5_3_7_us r 0 h10)
    (cut5_7_z_us r 7 3 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_1_z_us r 5 6 h32)
    (cut6_0_z_us r 5 1 h34)
    (cut6_3_z_us r 5 0 h29)
    (cut6_7_z_us r 5 3 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed29756 (r : Model) : Yes (asgn r) (seeds 29756) :=
  moveClause r 29756 (sparseMask 0x4b00dd018f01ab02c3042304c504d9060f06af06c107cb0807082d084b086508ef0a4f0ac10b033093309930e930f130f530f7318f319331af31b332373259325b3357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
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
  sixTest r.q 1 0 3 7 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h20)
    (cut1_3_8_us r 0 h15)
    (cut1_7_8_us r 3 h13)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h16)
    (cut0_1_z_8s r 1 h21)
    (cut0_3_z_us r 1 0 h31)
    (cut0_7_z_us r 1 3 h26)
    (cut0_5_z_7s r 1 h19)
    (cut0_8_z_5s r 1 h17)
    (cut3_1_z_8s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_7_z_us r 0 3 h25)
    (cut3_5_z_7s r 0 h10)
    (cut3_8_z_5s r 0 h11)
    (cut7_1_z_8s r 3 h12)
    (cut7_0_z_us r 3 1 h34)
    (cut7_3_z_us r 3 0 h30)
    (cut7_5_z_us r 3 7 h28)
    (cut7_8_z_us r 3 5 h22)
    (cut5_1_7_8s r h6)
    (cut5_0_7_us r 1 h18)
    (cut5_3_7_us r 0 h9)
    (cut5_7_z_us r 7 3 h24)
    (cut5_8_7_us r 5 h8)
    (cut8_1_z_us r 5 8 h32)
    (cut8_0_z_us r 5 1 h33)
    (cut8_3_z_us r 5 0 h29)
    (cut8_7_z_us r 5 3 h23)
    (cut8_5_z_us r 5 7 h27)

theorem seed29757 (r : Model) : Yes (asgn r) (seeds 29757) :=
  moveClause r 29757 (sparseMask 0x4b00dd018f01ab02c3042304c504d906ed0781079107cb0807083d084b086908ef0a4f0ac10b03309330993129313131353137318f319331af31b3324b325d325f33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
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
  sixTest r.q 1 0 3 7 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_8_us r 1 h20)
    (cut1_3_8_us r 0 h15)
    (cut1_7_8_us r 3 h13)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h16)
    (cut0_1_z_8s r 1 h21)
    (cut0_3_z_us r 1 0 h31)
    (cut0_7_z_us r 1 3 h26)
    (cut0_6_z_7s r 1 h19)
    (cut0_8_z_6s r 1 h17)
    (cut3_1_z_8s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_7_z_us r 0 3 h25)
    (cut3_6_z_7s r 0 h10)
    (cut3_8_z_6s r 0 h11)
    (cut7_1_z_8s r 3 h12)
    (cut7_0_z_us r 3 1 h34)
    (cut7_3_z_us r 3 0 h30)
    (cut7_6_z_us r 3 7 h28)
    (cut7_8_z_us r 3 6 h22)
    (cut6_1_7_8s r h6)
    (cut6_0_7_us r 1 h18)
    (cut6_3_7_us r 0 h9)
    (cut6_7_z_us r 7 3 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_1_z_us r 6 8 h32)
    (cut8_0_z_us r 6 1 h33)
    (cut8_3_z_us r 6 0 h29)
    (cut8_7_z_us r 6 3 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29758 (r : Model) : Yes (asgn r) (seeds 29758) :=
  moveClause r 29758 (sparseMask 0x4100dd018f01ab02af02c3042304c504d9061506c107b1084b087d08b308d508ef0a4f0ac10b0b3087308d30eb30ed30f330fb3151315531753235326f32713369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6562 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6514 r) rfl
  let h21 := neg h (eq6511 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1115 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq531 r) rfl
  let h31 := neg h (eq355 r) rfl
  let h32 := neg h (eq345 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq112 r) rfl
  sixTest r.q 1 0 3 8 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_7_us r 1 h20)
    (cut1_3_7_us r 0 h15)
    (cut1_8_7_us r 3 h13)
    (cut1_5_7_8s r h7)
    (cut1_7_z_5s r 7 h18)
    (cut0_1_z_7s r 1 h21)
    (cut0_3_z_us r 1 0 h30)
    (cut0_8_z_us r 1 3 h25)
    (cut0_5_z_8s r 1 h17)
    (cut0_7_z_5s r 1 h19)
    (cut3_1_z_7s r 0 h14)
    (cut3_0_z_us r 0 1 h35)
    (cut3_8_z_us r 0 3 h24)
    (cut3_5_z_8s r 0 h11)
    (cut3_7_z_5s r 0 h12)
    (cut8_1_z_us r 3 7 h31)
    (cut8_0_z_us r 3 1 h33)
    (cut8_3_z_us r 3 0 h28)
    (cut8_5_z_us r 3 8 h27)
    (cut8_7_z_us r 3 5 h26)
    (cut5_1_8_7s r h6)
    (cut5_0_8_us r 1 h16)
    (cut5_3_8_us r 0 h10)
    (cut5_8_z_us r 8 3 h23)
    (cut5_7_8_us r 5 h9)
    (cut7_1_z_us r 5 7 h32)
    (cut7_0_z_us r 5 1 h34)
    (cut7_3_z_us r 5 0 h29)
    (cut7_8_z_us r 5 3 h22)
    (cut7_5_z_8s r 5 h8)

theorem seed29759 (r : Model) : Yes (asgn r) (seeds 29759) :=
  moveClause r 29759 (sparseMask 0x5500dd01ab01c002c202d4042304d904ea061506c106d0087d08b308d508f608fd096e0a4f0ac10b0b309f30a530f330fb30ff310131c731cb31ef3239326f3271336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq1152 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6569 r) rfl
  let h18 := neg h (eq6565 r) rfl
  let h19 := neg h (eq6526 r) rfl
  let h20 := neg h (eq6523 r) rfl
  let h21 := neg h (eq1132 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1088 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq531 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 1 0 3 8 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut1_0_9_us r 1 h19)
    (cut1_3_9_us r 0 h14)
    (cut1_8_9_us r 3 h12)
    (cut1_5_9_8s r h7)
    (cut1_9_z_5s r 9 h15)
    (cut0_1_z_9s r 1 h20)
    (cut0_3_z_us r 1 0 h26)
    (cut0_8_z_us r 1 3 h23)
    (cut0_5_z_8s r 1 h18)
    (cut0_9_z_5s r 1 h16)
    (cut3_1_z_9s r 0 h13)
    (cut3_0_z_us r 0 1 h28)
    (cut3_8_z_us r 0 3 h22)
    (cut3_5_z_8s r 0 h10)
    (cut3_9_z_5s r 0 h11)
    (cut8_1_z_9p r 3 h30)
    (cut8_0_z_us r 3 1 h27)
    (cut8_3_z_us r 3 0 h25)
    (cut8_5_z_us r 3 8 h24)
    (cut8_9_z_up r 3 5 h35)
    (cut5_1_8_9s r h6)
    (cut5_0_8_us r 1 h17)
    (cut5_3_8_us r 0 h9)
    (cut5_8_z_us r 8 3 h21)
    (cut5_9_8_us r 5 h8)
    (cut9_1_z_up r 5 9 h31)
    (cut9_0_z_up r 5 1 h29)
    (cut9_3_z_up r 5 0 h32)
    (cut9_8_z_up r 5 3 h34)
    (cut9_5_z_up r 5 8 h33)

end ElevenFiveSAT
