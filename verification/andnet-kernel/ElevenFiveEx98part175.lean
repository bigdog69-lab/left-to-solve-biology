import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28000 (r : Model) : Yes (asgn r) (seeds 28000) :=
  moveClause r 28000 (sparseMask 0x2500c9029904af071907450985099109c709e10a2b0b1530ab30b1311131153147314f324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 3 10 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_0_6_10s r h5)
    (cut3_1_6_us r 0 h10)
    (cut3_6_z_us r 6 1 h17)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_6_z_up r 3 1)
    (cut0_3_10_6s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_6_10_us r 1 h9)
    (cut1_3_z_6s r 0 h11)
    (cut1_10_z_us r 0 3 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut6_3_z_us r 1 6 h19)
    (cut6_10_z_us r 1 3 h14)
    (cut6_0_z_10s r 1 h8)
    (cut6_1_z_us r 1 0 h20)

theorem seed28001 (r : Model) : Yes (asgn r) (seeds 28001) :=
  moveClause r 28001 (sparseMask 0x2500cd02af04c507df08070985099109cd09e10a370b1530ab30b1315131553185318d326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 10 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_0_7_10s r h5)
    (cut3_1_7_us r 0 h10)
    (cut3_7_z_us r 7 1 h17)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_7_z_up r 3 1)
    (cut0_3_10_7s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_7_10_us r 1 h9)
    (cut1_3_z_7s r 0 h11)
    (cut1_10_z_us r 0 3 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut7_3_z_us r 1 7 h19)
    (cut7_10_z_us r 1 3 h14)
    (cut7_0_z_10s r 1 h8)
    (cut7_1_z_us r 1 0 h20)

theorem seed28002 (r : Model) : Yes (asgn r) (seeds 28002) :=
  moveClause r 28002 (sparseMask 0x2500d502d404ea0921093d0985099109e10a490b1530ab30b131c731cb31f33295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 10 0 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_0_9_10s r h5)
    (cut3_1_9_us r 0 h9)
    (cut3_9_z_us r 9 1 h15)
    (cut10_3_z_up r 3 9)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_9_z_up r 3 1)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut0_1_10_us r 0 h12)
    (cut0_9_10_us r 1 h8)
    (cut1_3_z_9s r 0 h10)
    (cut1_10_z_us r 0 3 h13)
    (cut1_0_z_10s r 0 h11)
    (cut1_9_z_us r 0 1 h16)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_0_z_10p r 1)
    (cut9_1_z_up r 1 0 h17)

theorem seed28003 (r : Model) : Yes (asgn r) (seeds 28003) :=
  moveClause r 28003 (sparseMask 0x2500c5038f04970655066d0985099d09bf0a5d0a8b0b1530ad30b330d130d53107310f323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 3 10 0 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h7)
    (cut3_0_5_10s r h5)
    (cut3_2_5_us r 0 h10)
    (cut3_5_z_us r 5 2 h17)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_5_z_up r 3 2)
    (cut0_3_10_5s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_5_10_us r 2 h9)
    (cut2_3_z_5s r 0 h11)
    (cut2_10_z_us r 0 3 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut5_3_z_us r 2 5 h19)
    (cut5_10_z_us r 2 3 h14)
    (cut5_0_z_10s r 2 h8)
    (cut5_2_z_us r 2 0 h20)

theorem seed28004 (r : Model) : Yes (asgn r) (seeds 28004) :=
  moveClause r 28004 (sparseMask 0x2500c903a704af072f07450985099d09c70a5d0a970b1530ad30b3311331173147314f324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 3 10 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_0_6_10s r h5)
    (cut3_2_6_us r 0 h10)
    (cut3_6_z_us r 6 2 h17)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_6_z_up r 3 2)
    (cut0_3_10_6s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_6_10_us r 2 h9)
    (cut2_3_z_6s r 0 h11)
    (cut2_10_z_us r 0 3 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut6_3_z_us r 2 6 h19)
    (cut6_10_z_us r 2 3 h14)
    (cut6_0_z_10s r 2 h8)
    (cut6_2_z_us r 2 0 h20)

theorem seed28005 (r : Model) : Yes (asgn r) (seeds 28005) :=
  moveClause r 28005 (sparseMask 0x2500cd03bd04c507f308070985099d09cd0a5d0aa10b1530ad30b3315331573185318d326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 10 0 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_0_7_10s r h5)
    (cut3_2_7_us r 0 h10)
    (cut3_7_z_us r 7 2 h17)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_7_z_up r 3 2)
    (cut0_3_10_7s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_7_10_us r 2 h9)
    (cut2_3_z_7s r 0 h11)
    (cut2_10_z_us r 0 3 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_7_z_us r 0 2 h18)
    (cut7_3_z_us r 2 7 h19)
    (cut7_10_z_us r 2 3 h14)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h20)

theorem seed28006 (r : Model) : Yes (asgn r) (seeds 28006) :=
  moveClause r 28006 (sparseMask 0x2500d101a603d104d908a108b30985099d09d00a5d0aa90b1530ad30b33191319531bf327d34673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_0_8_10s r h5)
    (cut3_2_8_us r 0 h9)
    (cut3_8_z_us r 8 2 h15)
    (cut10_3_z_up r 3 8)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_8_z_up r 3 2)
    (cut0_3_10_8s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_8_10_us r 2 h8)
    (cut2_3_z_8s r 0 h10)
    (cut2_10_z_us r 0 3 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_8_z_us r 0 2 h16)
    (cut8_3_z_us r 2 8 h17)
    (cut8_10_z_up r 2 3 h20)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h18)

theorem seed28007 (r : Model) : Yes (asgn r) (seeds 28007) :=
  moveClause r 28007 (sparseMask 0x2500d503e204ea092f093d0985099d0a5d0aaf0b1530ad30b331c931cd31f33295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_0_9_10s r h5)
    (cut3_2_9_us r 0 h9)
    (cut3_9_z_us r 9 2 h15)
    (cut10_3_z_up r 3 9)
    (cut10_0_z_up r 3 10)
    (cut10_2_z_up r 3 0)
    (cut10_9_z_up r 3 2)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h8)
    (cut2_3_z_9s r 0 h10)
    (cut2_10_z_us r 0 3 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h16)
    (cut9_3_z_up r 2 9 h18)
    (cut9_10_z_up r 2 3)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)

theorem seed28008 (r : Model) : Yes (asgn r) (seeds 28008) :=
  moveClause r 28008 (sparseMask 0x2500c504970599066d0685098509b509bf0b150b230b4d30cb30cd3107310f322f3231323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 3 10 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h7)
    (cut3_0_5_10s r h5)
    (cut3_4_5_us r 0 h9)
    (cut3_5_z_us r 5 4 h18)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_5_z_up r 3 4)
    (cut0_3_10_5s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_4_10_us r 0 h13)
    (cut0_5_10_us r 4 h11)
    (cut4_3_z_5s r 0 h8)
    (cut4_10_z_us r 0 3 h15)
    (cut4_0_z_10s r 0 h12)
    (cut4_5_z_us r 0 4 h17)
    (cut5_3_z_us r 4 5 h20)
    (cut5_10_z_us r 4 3 h14)
    (cut5_0_z_10s r 4 h10)
    (cut5_4_z_us r 4 0 h19)

theorem seed28009 (r : Model) : Yes (asgn r) (seeds 28009) :=
  moveClause r 28009 (sparseMask 0x2500c904af05b10745075b098509b509c70b150b230b5930cb30cd3147314f32413243324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_0_6_10s r h5)
    (cut3_4_6_us r 0 h9)
    (cut3_6_z_us r 6 4 h18)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_6_z_up r 3 4)
    (cut0_3_10_6s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_4_10_us r 0 h13)
    (cut0_6_10_us r 4 h11)
    (cut4_3_z_6s r 0 h8)
    (cut4_10_z_us r 0 3 h15)
    (cut4_0_z_10s r 0 h12)
    (cut4_6_z_us r 0 4 h17)
    (cut6_3_z_us r 4 6 h20)
    (cut6_10_z_us r 4 3 h14)
    (cut6_0_z_10s r 4 h10)
    (cut6_4_z_us r 4 0 h19)

theorem seed28010 (r : Model) : Yes (asgn r) (seeds 28010) :=
  moveClause r 28010 (sparseMask 0x2500cd04c505c70807081b098509b509cd0b150b230b6330cb30cd3185318d32553257326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_0_7_10s r h5)
    (cut3_4_7_us r 0 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_7_z_up r 3 4)
    (cut0_3_10_7s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_4_10_us r 0 h13)
    (cut0_7_10_us r 4 h11)
    (cut4_3_z_7s r 0 h8)
    (cut4_10_z_us r 0 3 h15)
    (cut4_0_z_10s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut7_3_z_us r 4 7 h20)
    (cut7_10_z_us r 4 3 h14)
    (cut7_0_z_10s r 4 h10)
    (cut7_4_z_us r 4 0 h19)

theorem seed28011 (r : Model) : Yes (asgn r) (seeds 28011) :=
  moveClause r 28011 (sparseMask 0x2500d101a604d905db08b308c5098509b509d00b150b230b6b30cb30cd31bf326b326d327d34673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_0_8_10s r h5)
    (cut3_4_8_us r 0 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut10_3_z_up r 3 8)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_8_z_up r 3 4)
    (cut0_3_10_8s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_8_10_us r 4 h10)
    (cut4_3_z_8s r 0 h8)
    (cut4_10_z_us r 0 3 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_8_z_us r 0 4 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_0_z_10p r 4 h19)
    (cut8_4_z_us r 4 0 h17)

theorem seed28012 (r : Model) : Yes (asgn r) (seeds 28012) :=
  moveClause r 28012 (sparseMask 0x2500d504ea05ec093d094b098509b50b150b230b7130cb30cd31f3328332853295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 3 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_0_9_10s r h5)
    (cut3_4_9_us r 0 h9)
    (cut3_9_z_us r 9 4 h16)
    (cut10_3_z_up r 3 9)
    (cut10_0_z_up r 3 10)
    (cut10_4_z_up r 3 0)
    (cut10_9_z_up r 3 4)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h14)
    (cut0_4_10_us r 0 h12)
    (cut0_9_10_us r 4 h10)
    (cut4_3_z_9s r 0 h8)
    (cut4_10_z_us r 0 3 h13)
    (cut4_0_z_10s r 0 h11)
    (cut4_9_z_us r 0 4 h15)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h18)

theorem seed28013 (r : Model) : Yes (asgn r) (seeds 28013) :=
  moveClause r 28013 (sparseMask 0x2500c904af069b06e7076f098509bf09c70b150b813107310f314f323332453247324f334b33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6865 r) rfl
  let h8 := neg h (eq6739 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 0 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h8)
    (cut3_0_6_10s r h5)
    (cut3_5_6_us r 0 h10)
    (cut3_6_z_5s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_5_z_up r 3 0)
    (cut10_6_z_up r 3 5)
    (cut0_3_10_6s r h6)
    (cut0_10_z_us r 10 3 h17)
    (cut0_5_10_us r 0 h14)
    (cut0_6_10_5s r h7)
    (cut5_3_z_6s r 0 h9)
    (cut5_10_z_us r 0 3 h16)
    (cut5_0_z_10s r 0 h13)
    (cut5_6_z_us r 0 5 h18)
    (cut6_3_z_us r 5 6 h20)
    (cut6_10_z_us r 5 3 h15)
    (cut6_0_z_10s r 5 h12)
    (cut6_5_z_us r 5 0 h19)

theorem seed28014 (r : Model) : Yes (asgn r) (seeds 28014) :=
  moveClause r 28014 (sparseMask 0x2500d101a604d906c1086508d5098509bf09d00b150b813107310f3237326f3271327d337134673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h8)
    (cut3_0_8_10s r h5)
    (cut3_5_8_us r 0 h10)
    (cut3_8_z_5s r 8 h11)
    (cut10_3_z_up r 3 8)
    (cut10_0_z_up r 3 10)
    (cut10_5_z_up r 3 0)
    (cut10_8_z_up r 3 5)
    (cut0_3_10_8s r h6)
    (cut0_10_z_us r 10 3 h15)
    (cut0_5_10_us r 0 h13)
    (cut0_8_10_5s r h7)
    (cut5_3_z_8s r 0 h9)
    (cut5_10_z_us r 0 3 h14)
    (cut5_0_z_10s r 0 h12)
    (cut5_8_z_us r 0 5 h16)
    (cut8_3_z_us r 5 8 h18)
    (cut8_10_z_up r 5 3 h20)
    (cut8_0_z_10p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed28015 (r : Model) : Yes (asgn r) (seeds 28015) :=
  moveClause r 28015 (sparseMask 0x2500cd04c5078107b5083d098509c709cd0b150bc73147314f318d3249325d325f326533e534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 0 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h8)
    (cut3_0_7_10s r h5)
    (cut3_6_7_us r 0 h10)
    (cut3_7_z_6s r 7 h11)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_6_z_up r 3 0)
    (cut10_7_z_up r 3 6)
    (cut0_3_10_7s r h6)
    (cut0_10_z_us r 10 3 h17)
    (cut0_6_10_us r 0 h14)
    (cut0_7_10_6s r h7)
    (cut6_3_z_7s r 0 h9)
    (cut6_10_z_us r 0 3 h16)
    (cut6_0_z_10s r 0 h13)
    (cut6_7_z_us r 0 6 h18)
    (cut7_3_z_us r 6 7 h20)
    (cut7_10_z_us r 6 3 h15)
    (cut7_0_z_10s r 6 h12)
    (cut7_6_z_us r 6 0 h19)

theorem seed28016 (r : Model) : Yes (asgn r) (seeds 28016) :=
  moveClause r 28016 (sparseMask 0x2500c504c5060f06af082d098509cd0b150c0b3185318d3235323b3259325b33273329335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6848 r) rfl
  let h9 := neg h (eq6847 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 0 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_0_5_10s r h8)
    (cut3_7_5_us r 0 h13)
    (cut3_5_z_7s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_5_z_up r 3 7)
    (cut0_3_10_5s r h9)
    (cut0_10_z_us r 10 3 h17)
    (cut0_7_10_us r 0 h15)
    (cut0_5_10_7s r h6)
    (cut7_3_z_us r 0 5 h20)
    (cut7_10_z_us r 0 3 h16)
    (cut7_0_z_10s r 0 h14)
    (cut7_5_z_us r 0 7 h19)
    (cut5_3_7_us r 5 h10)
    (cut5_10_7_us r 3 h7)
    (cut5_0_7_10s r h5)
    (cut5_7_z_us r 7 0 h18)

theorem seed28017 (r : Model) : Yes (asgn r) (seeds 28017) :=
  moveClause r 28017 (sparseMask 0x2500c904c506ed0781083d098509cd0b150c0b3185318d3249324f325d325f33b933bb33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 0 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_0_6_10s r h8)
    (cut3_7_6_us r 0 h13)
    (cut3_6_z_7s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_6_z_up r 3 7)
    (cut0_3_10_6s r h9)
    (cut0_10_z_us r 10 3 h17)
    (cut0_7_10_us r 0 h15)
    (cut0_6_10_7s r h6)
    (cut7_3_z_us r 0 6 h20)
    (cut7_10_z_us r 0 3 h16)
    (cut7_0_z_10s r 0 h14)
    (cut7_6_z_us r 0 7 h19)
    (cut6_3_7_us r 6 h10)
    (cut6_10_7_us r 3 h7)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h18)

theorem seed28018 (r : Model) : Yes (asgn r) (seeds 28018) :=
  moveClause r 28018 (sparseMask 0x2500c501a604d9061506c108d5098509d00b150c4d31bf3237323b326f327133273329337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6848 r) rfl
  let h9 := neg h (eq6847 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_0_5_10s r h8)
    (cut3_8_5_us r 0 h13)
    (cut3_5_z_8s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_5_z_up r 3 8)
    (cut0_3_10_5s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut0_8_10_us r 0 h14)
    (cut0_5_10_8s r h6)
    (cut8_3_z_us r 0 5 h18)
    (cut8_10_z_up r 0 3 h20)
    (cut8_0_z_10p r 0 h19)
    (cut8_5_z_us r 0 8 h17)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h7)
    (cut5_0_8_10s r h5)
    (cut5_8_z_us r 8 0 h16)

theorem seed28019 (r : Model) : Yes (asgn r) (seeds 28019) :=
  moveClause r 28019 (sparseMask 0x2500c901a604d906f3079108e3098509d00b150c4d31bf324b324f3273327533b933bb33f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_0_6_10s r h8)
    (cut3_8_6_us r 0 h13)
    (cut3_6_z_8s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_6_z_up r 3 8)
    (cut0_3_10_6s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut0_8_10_us r 0 h14)
    (cut0_6_10_8s r h6)
    (cut8_3_z_us r 0 6 h18)
    (cut8_10_z_up r 0 3 h20)
    (cut8_0_z_10p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_3_8_us r 6 h10)
    (cut6_10_8_us r 3 h7)
    (cut6_0_8_10s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed28020 (r : Model) : Yes (asgn r) (seeds 28020) :=
  moveClause r 28020 (sparseMask 0x2500cd018a01a604d907bb084b08ef098509cc09d00b150c4d31bf3261326532773279342734293485) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h10)
    (cut3_0_7_10s r h6)
    (cut3_8_7_us r 0 h11)
    (cut3_7_z_8s r 7 h9)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_7_z_up r 3 8)
    (cut0_3_10_7s r h7)
    (cut0_10_z_us r 10 3 h13)
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut8_3_z_us r 0 7 h16)
    (cut8_10_z_up r 0 3 h20)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_3_8_us r 7 h8)
    (cut7_10_8_up r 3 h19)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed28021 (r : Model) : Yes (asgn r) (seeds 28021) :=
  moveClause r 28021 (sparseMask 0x2500d501a604d804ea08f60909096e098509d00b150c4d31bf327b329332953487348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq7023 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 0 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h8)
    (cut3_0_9_10s r h5)
    (cut3_8_9_us r 0 h9)
    (cut3_9_z_8s r 9 h10)
    (cut10_3_z_up r 3 9)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_9_z_up r 3 8)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h12)
    (cut0_8_10_us r 0 h11)
    (cut0_9_10_8s r h7)
    (cut8_3_z_9p r 0 h14)
    (cut8_10_z_up r 0 3 h18)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut9_3_z_up r 8 9 h15)
    (cut9_10_z_up r 8 3)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)

theorem seed28022 (r : Model) : Yes (asgn r) (seeds 28022) :=
  moveClause r 28022 (sparseMask 0x2500c504ea061b06d0095709850b150c8d31f33239323b3287328933273329338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6848 r) rfl
  let h9 := neg h (eq6847 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 10 0 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_0_5_10s r h8)
    (cut3_9_5_us r 0 h13)
    (cut3_5_z_9s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_5_z_up r 3 9)
    (cut0_3_10_5s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut0_9_10_us r 0 h14)
    (cut0_5_10_9s r h6)
    (cut9_3_z_up r 0 5 h17)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h18)
    (cut5_3_9_us r 5 h10)
    (cut5_10_9_us r 3 h7)
    (cut5_0_9_10s r h5)
    (cut5_9_z_us r 9 0 h16)

theorem seed28023 (r : Model) : Yes (asgn r) (seeds 28023) :=
  moveClause r 28023 (sparseMask 0x2500c904ea06f9079e096109850b150c8d31f3324d324f328b328d33b933bb3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 10 0 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_0_6_10s r h8)
    (cut3_9_6_us r 0 h13)
    (cut3_6_z_9s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_6_z_up r 3 9)
    (cut0_3_10_6s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut0_9_10_us r 0 h14)
    (cut0_6_10_9s r h6)
    (cut9_3_z_up r 0 6 h17)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h18)
    (cut6_3_9_us r 6 h10)
    (cut6_10_9_us r 3 h7)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h16)

theorem seed28024 (r : Model) : Yes (asgn r) (seeds 28024) :=
  moveClause r 28024 (sparseMask 0x2500cd018604ea07c108560969098509ca0b150c8d31f332633265328f329134273429349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 3 10 0 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h10)
    (cut3_0_7_10s r h6)
    (cut3_9_7_us r 0 h11)
    (cut3_7_z_9s r 7 h9)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_7_z_up r 3 9)
    (cut0_3_10_7s r h7)
    (cut0_10_z_us r 10 3 h13)
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut9_3_z_up r 0 7 h16)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut7_3_9_us r 7 h8)
    (cut7_10_9_up r 3 h18)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)

theorem seed28025 (r : Model) : Yes (asgn r) (seeds 28025) :=
  moveClause r 28025 (sparseMask 0x2500d104d804ea087308f6096e09850b150c8d31f3327b327d32933467346934a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7008 r) rfl
  let h7 := neg h (eq7007 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 10 0 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h9)
    (cut3_0_8_10s r h6)
    (cut3_9_8_us r 0 h10)
    (cut3_8_z_9s r 8 h8)
    (cut10_3_z_up r 3 8)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_8_z_up r 3 9)
    (cut0_3_10_8s r h7)
    (cut0_10_z_us r 10 3 h12)
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut9_3_z_up r 0 8 h14)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)

theorem seed28026 (r : Model) : Yes (asgn r) (seeds 28026) :=
  moveClause r 28026 (sparseMask 0x5f00c5014504970625066d0985099109bf0a4f0b150b813073307930ab30b1320b320f323b35333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAlt r.q 3 10 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h7)
    (cut3_1_5_10s r h5)
    (cut3_0_5_us r 1 h12)
    (cut3_5_z_us r 5 0 h17)
    (cut10_3_z_up r 3 5)
    (cut10_1_z_up r 3 10)
    (cut10_0_z_up r 3 1)
    (cut10_5_z_up r 3 0)
    (cut1_3_10_5s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut1_0_10_us r 1 h10)
    (cut1_5_10_us r 0 h9)
    (cut0_3_z_5s r 1 h13)
    (cut0_10_z_us r 1 3 h16)
    (cut0_1_z_10s r 1 h11)
    (cut0_5_z_us r 1 0 h18)
    (cut5_3_z_us r 0 5 h19)
    (cut5_10_z_us r 0 3 h14)
    (cut5_1_z_10s r 0 h8)
    (cut5_0_z_us r 0 1 h20)

theorem seed28027 (r : Model) : Yes (asgn r) (seeds 28027) :=
  moveClause r 28027 (sparseMask 0x5f00c9016d04af070307450985099109c70a4f0b150bc7307f308530ab30b132133217324f363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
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
  fiveTestAlt r.q 3 10 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_1_6_10s r h5)
    (cut3_0_6_us r 1 h12)
    (cut3_6_z_us r 6 0 h17)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_0_z_up r 3 1)
    (cut10_6_z_up r 3 0)
    (cut1_3_10_6s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut1_0_10_us r 1 h10)
    (cut1_6_10_us r 0 h9)
    (cut0_3_z_6s r 1 h13)
    (cut0_10_z_us r 1 3 h16)
    (cut0_1_z_10s r 1 h11)
    (cut0_6_z_us r 1 0 h18)
    (cut6_3_z_us r 0 6 h19)
    (cut6_10_z_us r 0 3 h14)
    (cut6_1_z_10s r 0 h8)
    (cut6_0_z_us r 0 1 h20)

theorem seed28028 (r : Model) : Yes (asgn r) (seeds 28028) :=
  moveClause r 28028 (sparseMask 0x5f00cd018f04c507cb08070985099109cd0a4f0b150c0b308b309130ab30b1321b321f326537433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 10 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_1_7_10s r h5)
    (cut3_0_7_us r 1 h12)
    (cut3_7_z_us r 7 0 h17)
    (cut10_3_z_up r 3 7)
    (cut10_1_z_up r 3 10)
    (cut10_0_z_up r 3 1)
    (cut10_7_z_up r 3 0)
    (cut1_3_10_7s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut1_0_10_us r 1 h10)
    (cut1_7_10_us r 0 h9)
    (cut0_3_z_7s r 1 h13)
    (cut0_10_z_us r 1 3 h16)
    (cut0_1_z_10s r 1 h11)
    (cut0_7_z_us r 1 0 h18)
    (cut7_3_z_us r 0 7 h19)
    (cut7_10_z_us r 0 3 h14)
    (cut7_1_z_10s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed28029 (r : Model) : Yes (asgn r) (seeds 28029) :=
  moveClause r 28029 (sparseMask 0x5f00d501c004ea0913093d098509910a4f0b150c8d30a330a930ab30b13227329538a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_1_9_10s r h5)
    (cut3_0_9_us r 1 h11)
    (cut3_9_z_us r 9 0 h15)
    (cut10_3_z_up r 3 9)
    (cut10_1_z_up r 3 10)
    (cut10_0_z_up r 3 1)
    (cut10_9_z_up r 3 0)
    (cut1_3_10_9s r h6)
    (cut1_10_z_us r 10 3 h13)
    (cut1_0_10_us r 1 h9)
    (cut1_9_10_us r 0 h8)
    (cut0_3_z_9s r 1 h12)
    (cut0_10_z_us r 1 3 h14)
    (cut0_1_z_10s r 1 h10)
    (cut0_9_z_us r 1 0 h16)
    (cut9_3_z_up r 0 9 h18)
    (cut9_10_z_up r 0 3)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h17)

theorem seed28030 (r : Model) : Yes (asgn r) (seeds 28030) :=
  moveClause r 28030 (sparseMask 0x5f00c903a704af072f07450991099d09c709e30a970b153113311732133217324f32973299363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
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
  fiveTestAlt r.q 3 10 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h9)
    (cut3_1_6_10s r h5)
    (cut3_2_6_us r 1 h12)
    (cut3_6_z_us r 6 2 h17)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_2_z_up r 3 1)
    (cut10_6_z_up r 3 2)
    (cut1_3_10_6s r h6)
    (cut1_10_z_us r 10 3 h16)
    (cut1_2_10_us r 1 h8)
    (cut1_6_10_us r 2 h11)
    (cut2_3_z_6s r 1 h13)
    (cut2_10_z_us r 1 3 h15)
    (cut2_1_z_10s r 1 h7)
    (cut2_6_z_us r 1 2 h18)
    (cut6_3_z_us r 2 6 h19)
    (cut6_10_z_us r 2 3 h14)
    (cut6_1_z_10s r 2 h10)
    (cut6_2_z_us r 2 1 h20)

theorem seed28031 (r : Model) : Yes (asgn r) (seeds 28031) :=
  moveClause r 28031 (sparseMask 0x5f00d102c003d104d908a108b30991099d09d009e30aa90b15319131953223327d32973299381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 1 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h9)
    (cut3_1_8_10s r h5)
    (cut3_2_8_us r 1 h11)
    (cut3_8_z_us r 8 2 h15)
    (cut10_3_z_up r 3 8)
    (cut10_1_z_up r 3 10)
    (cut10_2_z_up r 3 1)
    (cut10_8_z_up r 3 2)
    (cut1_3_10_8s r h6)
    (cut1_10_z_us r 10 3 h14)
    (cut1_2_10_us r 1 h8)
    (cut1_8_10_us r 2 h10)
    (cut2_3_z_8s r 1 h12)
    (cut2_10_z_us r 1 3 h13)
    (cut2_1_z_10s r 1 h7)
    (cut2_8_z_us r 1 2 h16)
    (cut8_3_z_us r 2 8 h17)
    (cut8_10_z_up r 2 3 h20)
    (cut8_1_z_10p r 2 h19)
    (cut8_2_z_us r 2 1 h18)

theorem seed28032 (r : Model) : Yes (asgn r) (seeds 28032) :=
  moveClause r 28032 (sparseMask 0x5f00c904af05b10745075b099109b509c70a0d0b150b59320332073213321732413243324f363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 1 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_1_6_10s r h5)
    (cut3_4_6_us r 1 h9)
    (cut3_6_z_us r 6 4 h18)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_4_z_up r 3 1)
    (cut10_6_z_up r 3 4)
    (cut1_3_10_6s r h6)
    (cut1_10_z_us r 10 3 h16)
    (cut1_4_10_us r 1 h13)
    (cut1_6_10_us r 4 h11)
    (cut4_3_z_6s r 1 h8)
    (cut4_10_z_us r 1 3 h15)
    (cut4_1_z_10s r 1 h12)
    (cut4_6_z_us r 1 4 h17)
    (cut6_3_z_us r 4 6 h20)
    (cut6_10_z_us r 4 3 h14)
    (cut6_1_z_10s r 4 h10)
    (cut6_4_z_us r 4 1 h19)

theorem seed28033 (r : Model) : Yes (asgn r) (seeds 28033) :=
  moveClause r 28033 (sparseMask 0x5f00cd04c505c70807081b099109b509cd0a0d0b150b6332033207321b321f32553257326537433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_1_7_10s r h5)
    (cut3_4_7_us r 1 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut10_3_z_up r 3 7)
    (cut10_1_z_up r 3 10)
    (cut10_4_z_up r 3 1)
    (cut10_7_z_up r 3 4)
    (cut1_3_10_7s r h6)
    (cut1_10_z_us r 10 3 h16)
    (cut1_4_10_us r 1 h13)
    (cut1_7_10_us r 4 h11)
    (cut4_3_z_7s r 1 h8)
    (cut4_10_z_us r 1 3 h15)
    (cut4_1_z_10s r 1 h12)
    (cut4_7_z_us r 1 4 h17)
    (cut7_3_z_us r 4 7 h20)
    (cut7_10_z_us r 4 3 h14)
    (cut7_1_z_10s r 4 h10)
    (cut7_4_z_us r 4 1 h19)

theorem seed28034 (r : Model) : Yes (asgn r) (seeds 28034) :=
  moveClause r 28034 (sparseMask 0x5f00d102c004d905db08b308c5099109b509d00a0d0b150b6b320332073223326b326d327d381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_1_8_10s r h5)
    (cut3_4_8_us r 1 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut10_3_z_up r 3 8)
    (cut10_1_z_up r 3 10)
    (cut10_4_z_up r 3 1)
    (cut10_8_z_up r 3 4)
    (cut1_3_10_8s r h6)
    (cut1_10_z_us r 10 3 h14)
    (cut1_4_10_us r 1 h12)
    (cut1_8_10_us r 4 h10)
    (cut4_3_z_8s r 1 h8)
    (cut4_10_z_us r 1 3 h13)
    (cut4_1_z_10s r 1 h11)
    (cut4_8_z_us r 1 4 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h17)

theorem seed28035 (r : Model) : Yes (asgn r) (seeds 28035) :=
  moveClause r 28035 (sparseMask 0x5f00d504ea05ec093d094b099109b50a0d0b150b7132033207322732833285329538a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 3 10 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_1_9_10s r h5)
    (cut3_4_9_us r 1 h9)
    (cut3_9_z_us r 9 4 h16)
    (cut10_3_z_up r 3 9)
    (cut10_1_z_up r 3 10)
    (cut10_4_z_up r 3 1)
    (cut10_9_z_up r 3 4)
    (cut1_3_10_9s r h6)
    (cut1_10_z_us r 10 3 h14)
    (cut1_4_10_us r 1 h12)
    (cut1_9_10_us r 4 h10)
    (cut4_3_z_9s r 1 h8)
    (cut4_10_z_us r 1 3 h13)
    (cut4_1_z_10s r 1 h11)
    (cut4_9_z_us r 1 4 h15)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h18)

theorem seed28036 (r : Model) : Yes (asgn r) (seeds 28036) :=
  moveClause r 28036 (sparseMask 0x5f00c904af069b06e7076f099109bf09c70a1d0b15320b320f3217323332453247324f353b363d363f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7243 r) rfl
  let h6 := neg h (eq7242 r) rfl
  let h7 := neg h (eq7113 r) rfl
  let h8 := neg h (eq6739 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6707 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 1 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h8)
    (cut3_1_6_10s r h5)
    (cut3_5_6_us r 1 h10)
    (cut3_6_z_5s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_5_z_up r 3 1)
    (cut10_6_z_up r 3 5)
    (cut1_3_10_6s r h6)
    (cut1_10_z_us r 10 3 h17)
    (cut1_5_10_us r 1 h14)
    (cut1_6_10_5s r h7)
    (cut5_3_z_6s r 1 h9)
    (cut5_10_z_us r 1 3 h16)
    (cut5_1_z_10s r 1 h13)
    (cut5_6_z_us r 1 5 h18)
    (cut6_3_z_us r 5 6 h20)
    (cut6_10_z_us r 5 3 h15)
    (cut6_1_z_10s r 5 h12)
    (cut6_5_z_us r 5 1 h19)

theorem seed28037 (r : Model) : Yes (asgn r) (seeds 28037) :=
  moveClause r 28037 (sparseMask 0x5f00c904c506ed0781083d099109cd0a370b15321b321f3249324f325d325f33e7363d363f374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7243 r) rfl
  let h8 := neg h (eq7242 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 3 10 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_1_6_10s r h7)
    (cut3_7_6_us r 1 h13)
    (cut3_6_z_7s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_6_z_up r 3 7)
    (cut1_3_10_6s r h8)
    (cut1_10_z_us r 10 3 h17)
    (cut1_7_10_us r 1 h15)
    (cut1_6_10_7s r h6)
    (cut7_3_z_us r 1 6 h20)
    (cut7_10_z_us r 1 3 h16)
    (cut7_1_z_10s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut6_3_7_us r 6 h10)
    (cut6_10_7_us r 3 h9)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)

theorem seed28038 (r : Model) : Yes (asgn r) (seeds 28038) :=
  moveClause r 28038 (sparseMask 0x5f00c902c004d906f3079108e3099109d00a410b153223324b324f3273327533f5363d363f38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7243 r) rfl
  let h8 := neg h (eq7242 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 1 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_1_6_10s r h7)
    (cut3_8_6_us r 1 h13)
    (cut3_6_z_8s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_6_z_up r 3 8)
    (cut1_3_10_6s r h8)
    (cut1_10_z_us r 10 3 h15)
    (cut1_8_10_us r 1 h14)
    (cut1_6_10_8s r h6)
    (cut8_3_z_us r 1 6 h18)
    (cut8_10_z_up r 1 3 h20)
    (cut8_1_z_10p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut6_3_8_us r 6 h10)
    (cut6_10_8_us r 3 h9)
    (cut6_1_8_10s r h5)
    (cut6_8_z_us r 8 1 h16)

theorem seed28039 (r : Model) : Yes (asgn r) (seeds 28039) :=
  moveClause r 28039 (sparseMask 0x5f00cd02ac02c004d907bb084b08ef099109cc09d00a410b153223326132653277327937433745382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 1 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h10)
    (cut3_1_7_10s r h6)
    (cut3_8_7_us r 1 h11)
    (cut3_7_z_8s r 7 h9)
    (cut10_3_z_up r 3 7)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_7_z_up r 3 8)
    (cut1_3_10_7s r h7)
    (cut1_10_z_us r 10 3 h13)
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut8_3_z_us r 1 7 h16)
    (cut8_10_z_up r 1 3 h20)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut7_3_8_us r 7 h8)
    (cut7_10_8_up r 3 h19)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)

theorem seed28040 (r : Model) : Yes (asgn r) (seeds 28040) :=
  moveClause r 28040 (sparseMask 0x5f00cd02aa04ea07c108560969099109ca0a490b15322732633265328f32913743374538b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 3 10 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h10)
    (cut3_1_7_10s r h6)
    (cut3_9_7_us r 1 h11)
    (cut3_7_z_9s r 7 h9)
    (cut10_3_z_up r 3 7)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_7_z_up r 3 9)
    (cut1_3_10_7s r h7)
    (cut1_10_z_us r 10 3 h13)
    (cut1_9_10_us r 1 h12)
    (cut1_7_10_9s r h5)
    (cut9_3_z_up r 1 7 h16)
    (cut9_10_z_up r 1 3)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut7_3_9_us r 7 h8)
    (cut7_10_9_up r 3 h18)
    (cut7_1_9_10p r h15)
    (cut7_9_z_us r 9 1 h14)

theorem seed28041 (r : Model) : Yes (asgn r) (seeds 28041) :=
  moveClause r 28041 (sparseMask 0x5f00d104d804ea087308f6096e09910a490b153227327b327d3293381b381d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTestAlt r.q 3 10 1 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h9)
    (cut3_1_8_10s r h6)
    (cut3_9_8_us r 1 h10)
    (cut3_8_z_9s r 8 h8)
    (cut10_3_z_up r 3 8)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_8_z_up r 3 9)
    (cut1_3_10_8s r h7)
    (cut1_10_z_us r 10 3 h12)
    (cut1_9_10_us r 1 h11)
    (cut1_8_10_9s r h5)
    (cut9_3_z_up r 1 8 h14)
    (cut9_10_z_up r 1 3)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)

theorem seed28042 (r : Model) : Yes (asgn r) (seeds 28042) :=
  moveClause r 28042 (sparseMask 0x9f00c9016d04af070307450985099d09c709d10b150bc7307f308530ad30b332153219324f36853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTestAlt r.q 3 10 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h7)
    (cut3_2_6_10s r h5)
    (cut3_0_6_us r 2 h12)
    (cut3_6_z_us r 6 0 h17)
    (cut10_3_z_up r 3 6)
    (cut10_2_z_up r 3 10)
    (cut10_0_z_up r 3 2)
    (cut10_6_z_up r 3 0)
    (cut2_3_10_6s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut2_0_10_us r 2 h10)
    (cut2_6_10_us r 0 h9)
    (cut0_3_z_6s r 2 h13)
    (cut0_10_z_us r 2 3 h16)
    (cut0_2_z_10s r 2 h11)
    (cut0_6_z_us r 2 0 h18)
    (cut6_3_z_us r 0 6 h19)
    (cut6_10_z_us r 0 3 h14)
    (cut6_2_z_10s r 0 h8)
    (cut6_0_z_us r 0 2 h20)

theorem seed28043 (r : Model) : Yes (asgn r) (seeds 28043) :=
  moveClause r 28043 (sparseMask 0x9f00cd018f04c507cb08070985099d09cd09d10b150c0b308b309130ad30b3321d32213265377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 3 10 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h7)
    (cut3_2_7_10s r h5)
    (cut3_0_7_us r 2 h12)
    (cut3_7_z_us r 7 0 h17)
    (cut10_3_z_up r 3 7)
    (cut10_2_z_up r 3 10)
    (cut10_0_z_up r 3 2)
    (cut10_7_z_up r 3 0)
    (cut2_3_10_7s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut2_0_10_us r 2 h10)
    (cut2_7_10_us r 0 h9)
    (cut0_3_z_7s r 2 h13)
    (cut0_10_z_us r 2 3 h16)
    (cut0_2_z_10s r 2 h11)
    (cut0_7_z_us r 2 0 h18)
    (cut7_3_z_us r 0 7 h19)
    (cut7_10_z_us r 0 3 h14)
    (cut7_2_z_10s r 0 h8)
    (cut7_0_z_us r 0 2 h20)

theorem seed28044 (r : Model) : Yes (asgn r) (seeds 28044) :=
  moveClause r 28044 (sparseMask 0x9f00d101ab03ce04d9087d08b30985099d09d009d10b150c4d3097309d30ad30b33225327d38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_2_8_10s r h5)
    (cut3_0_8_us r 2 h11)
    (cut3_8_z_us r 8 0 h15)
    (cut10_3_z_up r 3 8)
    (cut10_2_z_up r 3 10)
    (cut10_0_z_up r 3 2)
    (cut10_8_z_up r 3 0)
    (cut2_3_10_8s r h6)
    (cut2_10_z_us r 10 3 h13)
    (cut2_0_10_us r 2 h9)
    (cut2_8_10_us r 0 h8)
    (cut0_3_z_8s r 2 h12)
    (cut0_10_z_us r 2 3 h14)
    (cut0_2_z_10s r 2 h10)
    (cut0_8_z_us r 2 0 h16)
    (cut8_3_z_us r 0 8 h17)
    (cut8_10_z_up r 0 3 h20)
    (cut8_2_z_10p r 0 h19)
    (cut8_0_z_us r 0 2 h18)

theorem seed28045 (r : Model) : Yes (asgn r) (seeds 28045) :=
  moveClause r 28045 (sparseMask 0x9f00d501c004ea0913093d0985099d09d10b150c8d30a330a930ad30b33229329538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 10 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_2_9_10s r h5)
    (cut3_0_9_us r 2 h11)
    (cut3_9_z_us r 9 0 h15)
    (cut10_3_z_up r 3 9)
    (cut10_2_z_up r 3 10)
    (cut10_0_z_up r 3 2)
    (cut10_9_z_up r 3 0)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h13)
    (cut2_0_10_us r 2 h9)
    (cut2_9_10_us r 0 h8)
    (cut0_3_z_9s r 2 h12)
    (cut0_10_z_us r 2 3 h14)
    (cut0_2_z_10s r 2 h10)
    (cut0_9_z_us r 2 0 h16)
    (cut9_3_z_up r 0 9 h18)
    (cut9_10_z_up r 0 3)
    (cut9_2_z_10p r 0)
    (cut9_0_z_up r 0 2 h17)

theorem seed28046 (r : Model) : Yes (asgn r) (seeds 28046) :=
  moveClause r 28046 (sparseMask 0x9f00c9029904af071907450991099d09c70a2b0a5f0b153111311532153219324f3297329936853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 3 10 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h9)
    (cut3_2_6_10s r h5)
    (cut3_1_6_us r 2 h12)
    (cut3_6_z_us r 6 1 h17)
    (cut10_3_z_up r 3 6)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut10_6_z_up r 3 1)
    (cut2_3_10_6s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut2_1_10_us r 2 h7)
    (cut2_6_10_us r 1 h11)
    (cut1_3_z_6s r 2 h13)
    (cut1_10_z_us r 2 3 h16)
    (cut1_2_z_10s r 2 h8)
    (cut1_6_z_us r 2 1 h18)
    (cut6_3_z_us r 1 6 h19)
    (cut6_10_z_us r 1 3 h14)
    (cut6_2_z_10s r 1 h10)
    (cut6_1_z_us r 1 2 h20)

theorem seed28047 (r : Model) : Yes (asgn r) (seeds 28047) :=
  moveClause r 28047 (sparseMask 0x9f00cd02af04c507df08070991099d09cd0a370a5f0b1531513155321d3221326532973299377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 3 10 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h9)
    (cut3_2_7_10s r h5)
    (cut3_1_7_us r 2 h12)
    (cut3_7_z_us r 7 1 h17)
    (cut10_3_z_up r 3 7)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut10_7_z_up r 3 1)
    (cut2_3_10_7s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut2_1_10_us r 2 h7)
    (cut2_7_10_us r 1 h11)
    (cut1_3_z_7s r 2 h13)
    (cut1_10_z_us r 2 3 h16)
    (cut1_2_z_10s r 2 h8)
    (cut1_7_z_us r 2 1 h18)
    (cut7_3_z_us r 1 7 h19)
    (cut7_10_z_us r 1 3 h14)
    (cut7_2_z_10s r 1 h10)
    (cut7_1_z_us r 1 2 h20)

theorem seed28048 (r : Model) : Yes (asgn r) (seeds 28048) :=
  moveClause r 28048 (sparseMask 0x9f00d102c303ce04d9088f08b30991099d09d00a410a5f0b15318f31933225327d3297329938433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 2 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h9)
    (cut3_2_8_10s r h5)
    (cut3_1_8_us r 2 h11)
    (cut3_8_z_us r 8 1 h15)
    (cut10_3_z_up r 3 8)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut10_8_z_up r 3 1)
    (cut2_3_10_8s r h6)
    (cut2_10_z_us r 10 3 h13)
    (cut2_1_10_us r 2 h7)
    (cut2_8_10_us r 1 h10)
    (cut1_3_z_8s r 2 h12)
    (cut1_10_z_us r 2 3 h14)
    (cut1_2_z_10s r 2 h8)
    (cut1_8_z_us r 2 1 h16)
    (cut8_3_z_us r 1 8 h17)
    (cut8_10_z_up r 1 3 h20)
    (cut8_2_z_10p r 1 h19)
    (cut8_1_z_us r 1 2 h18)

theorem seed28049 (r : Model) : Yes (asgn r) (seeds 28049) :=
  moveClause r 28049 (sparseMask 0x9f00d502d404ea0921093d0991099d0a490a5f0b1531c731cb322932953297329938b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 10 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h9)
    (cut3_2_9_10s r h5)
    (cut3_1_9_us r 2 h11)
    (cut3_9_z_us r 9 1 h15)
    (cut10_3_z_up r 3 9)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut10_9_z_up r 3 1)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h13)
    (cut2_1_10_us r 2 h7)
    (cut2_9_10_us r 1 h10)
    (cut1_3_z_9s r 2 h12)
    (cut1_10_z_us r 2 3 h14)
    (cut1_2_z_10s r 2 h8)
    (cut1_9_z_us r 2 1 h16)
    (cut9_3_z_up r 1 9 h18)
    (cut9_10_z_up r 1 3)
    (cut9_2_z_10p r 1)
    (cut9_1_z_up r 1 2 h17)

theorem seed28050 (r : Model) : Yes (asgn r) (seeds 28050) :=
  moveClause r 28050 (sparseMask 0x9f00d103ce04d905db08b308c5099d09b509d00a7d0b150b6b320532093225326b326d327d38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_2_8_10s r h5)
    (cut3_4_8_us r 2 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut10_3_z_up r 3 8)
    (cut10_2_z_up r 3 10)
    (cut10_4_z_up r 3 2)
    (cut10_8_z_up r 3 4)
    (cut2_3_10_8s r h6)
    (cut2_10_z_us r 10 3 h14)
    (cut2_4_10_us r 2 h12)
    (cut2_8_10_us r 4 h10)
    (cut4_3_z_8s r 2 h8)
    (cut4_10_z_us r 2 3 h13)
    (cut4_2_z_10s r 2 h11)
    (cut4_8_z_us r 2 4 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_2_z_10p r 4 h19)
    (cut8_4_z_us r 4 2 h17)

theorem seed28051 (r : Model) : Yes (asgn r) (seeds 28051) :=
  moveClause r 28051 (sparseMask 0x9f00d504ea05ec093d094b099d09b50a7d0b150b7132053209322932833285329538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 3 10 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_2_9_10s r h5)
    (cut3_4_9_us r 2 h9)
    (cut3_9_z_us r 9 4 h16)
    (cut10_3_z_up r 3 9)
    (cut10_2_z_up r 3 10)
    (cut10_4_z_up r 3 2)
    (cut10_9_z_up r 3 4)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h14)
    (cut2_4_10_us r 2 h12)
    (cut2_9_10_us r 4 h10)
    (cut4_3_z_9s r 2 h8)
    (cut4_10_z_us r 2 3 h13)
    (cut4_2_z_10s r 2 h11)
    (cut4_9_z_us r 2 4 h15)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h18)

theorem seed28052 (r : Model) : Yes (asgn r) (seeds 28052) :=
  moveClause r 28052 (sparseMask 0x9f00c904af069b06e7076f099d09bf09c70a8b0b15320d32113219323332453247324f358b36853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7153 r) rfl
  let h8 := neg h (eq6739 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6708 r) rfl
  let h14 := neg h (eq6706 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 2 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h8)
    (cut3_2_6_10s r h5)
    (cut3_5_6_us r 2 h10)
    (cut3_6_z_5s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut10_6_z_up r 3 5)
    (cut2_3_10_6s r h6)
    (cut2_10_z_us r 10 3 h17)
    (cut2_5_10_us r 2 h14)
    (cut2_6_10_5s r h7)
    (cut5_3_z_6s r 2 h9)
    (cut5_10_z_us r 2 3 h16)
    (cut5_2_z_10s r 2 h13)
    (cut5_6_z_us r 2 5 h18)
    (cut6_3_z_us r 5 6 h20)
    (cut6_10_z_us r 5 3 h15)
    (cut6_2_z_10s r 5 h12)
    (cut6_5_z_us r 5 2 h19)

theorem seed28053 (r : Model) : Yes (asgn r) (seeds 28053) :=
  moveClause r 28053 (sparseMask 0x40d04c5052706af07b1082d09b509bf09cd0b150b4d32353259325b326532f332f532fd35f137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7204 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h11)
    (cut3_4_7_10s r h6)
    (cut3_5_7_us r 4 h13)
    (cut3_7_z_5s r 7 h14)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut10_7_z_up r 3 5)
    (cut4_3_10_7s r h5)
    (cut4_10_z_us r 10 3 h17)
    (cut4_5_10_us r 4 h10)
    (cut4_7_10_5s r h7)
    (cut5_3_z_7s r 4 h12)
    (cut5_10_z_us r 4 3 h16)
    (cut5_4_z_10s r 4 h9)
    (cut5_7_z_us r 4 5 h18)
    (cut7_3_z_us r 5 7 h20)
    (cut7_10_z_us r 5 3 h15)
    (cut7_4_z_10s r 5 h8)
    (cut7_5_z_us r 5 4 h19)

theorem seed28054 (r : Model) : Yes (asgn r) (seeds 28054) :=
  moveClause r 28054 (sparseMask 0x41304d9052705d806c1086508d509b509bf09d00b150b4d3237326f3271327d32f332f535f338673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7205 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_4_8_10s r h6)
    (cut3_5_8_us r 4 h12)
    (cut3_8_z_5s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut10_8_z_up r 3 5)
    (cut4_3_10_8s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_5_10_us r 4 h9)
    (cut4_8_10_5s r h7)
    (cut5_3_z_8s r 4 h11)
    (cut5_10_z_us r 4 3 h14)
    (cut5_4_z_10s r 4 h8)
    (cut5_8_z_us r 4 5 h16)
    (cut8_3_z_us r 5 8 h18)
    (cut8_10_z_up r 5 3 h20)
    (cut8_4_z_10p r 5 h19)
    (cut8_5_z_us r 5 4 h17)

theorem seed28055 (r : Model) : Yes (asgn r) (seeds 28055) :=
  moveClause r 28055 (sparseMask 0x41904ea052706d008fd095709b509bf0b150b4d323932873289329532f332f535f538cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7206 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 10 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h10)
    (cut3_4_9_10s r h6)
    (cut3_5_9_us r 4 h12)
    (cut3_9_z_5s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut10_9_z_up r 3 5)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_5_10_us r 4 h9)
    (cut4_9_10_5s r h7)
    (cut5_3_z_9s r 4 h11)
    (cut5_10_z_us r 4 3 h14)
    (cut5_4_z_10s r 4 h8)
    (cut5_9_z_us r 4 5 h16)
    (cut9_3_z_up r 5 9 h17)
    (cut9_10_z_up r 5 3)
    (cut9_4_z_10p r 5)
    (cut9_5_z_up r 5 4 h18)

theorem seed28056 (r : Model) : Yes (asgn r) (seeds 28056) :=
  moveClause r 28056 (sparseMask 0x40d04c50527078107b5083d09b509c709cd0b150b593249325d325f326532f732f932fd36f137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7332 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h11)
    (cut3_4_7_10s r h6)
    (cut3_6_7_us r 4 h13)
    (cut3_7_z_6s r 7 h14)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_7_z_up r 3 6)
    (cut4_3_10_7s r h5)
    (cut4_10_z_us r 10 3 h17)
    (cut4_6_10_us r 4 h10)
    (cut4_7_10_6s r h7)
    (cut6_3_z_7s r 4 h12)
    (cut6_10_z_us r 4 3 h16)
    (cut6_4_z_10s r 4 h9)
    (cut6_7_z_us r 4 6 h18)
    (cut7_3_z_us r 6 7 h20)
    (cut7_10_z_us r 6 3 h15)
    (cut7_4_z_10s r 6 h8)
    (cut7_6_z_us r 6 4 h19)

theorem seed28057 (r : Model) : Yes (asgn r) (seeds 28057) :=
  moveClause r 28057 (sparseMask 0x41304d9052705d80791086908e309b509c709d00b150b59324b32733275327d32f732f936f338673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7333 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_4_8_10s r h6)
    (cut3_6_8_us r 4 h12)
    (cut3_8_z_6s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_8_z_up r 3 6)
    (cut4_3_10_8s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_6_10_us r 4 h9)
    (cut4_8_10_6s r h7)
    (cut6_3_z_8s r 4 h11)
    (cut6_10_z_us r 4 3 h14)
    (cut6_4_z_10s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_3_z_us r 6 8 h18)
    (cut8_10_z_up r 6 3 h20)
    (cut8_4_z_10p r 6 h19)
    (cut8_6_z_us r 6 4 h17)

theorem seed28058 (r : Model) : Yes (asgn r) (seeds 28058) :=
  moveClause r 28058 (sparseMask 0x41904ea0527079e0901096109b509c70b150b59324d328b328d329532f732f936f538cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7334 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 10 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h10)
    (cut3_4_9_10s r h6)
    (cut3_6_9_us r 4 h12)
    (cut3_9_z_6s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut10_9_z_up r 3 6)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_6_10_us r 4 h9)
    (cut4_9_10_6s r h7)
    (cut6_3_z_9s r 4 h11)
    (cut6_10_z_us r 4 3 h14)
    (cut6_4_z_10s r 4 h8)
    (cut6_9_z_us r 4 6 h16)
    (cut9_3_z_up r 6 9 h17)
    (cut9_10_z_up r 6 3)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h18)

theorem seed28059 (r : Model) : Yes (asgn r) (seeds 28059) :=
  moveClause r 28059 (sparseMask 0x40704c5052706ed0781083d09b509cd0b150b633249324f325d325f32fb32fd33e736c136c337df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h14)
    (cut3_4_6_10s r h8)
    (cut3_7_6_us r 4 h15)
    (cut3_6_z_7s r 6 h13)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_6_z_up r 3 7)
    (cut4_3_10_6s r h7)
    (cut4_10_z_us r 10 3 h17)
    (cut4_7_10_us r 4 h11)
    (cut4_6_10_7s r h6)
    (cut7_3_z_us r 4 6 h20)
    (cut7_10_z_us r 4 3 h16)
    (cut7_4_z_10s r 4 h10)
    (cut7_6_z_us r 4 7 h19)
    (cut6_3_7_us r 6 h12)
    (cut6_10_7_us r 3 h9)
    (cut6_4_7_10s r h5)
    (cut6_7_z_us r 7 4 h18)

theorem seed28060 (r : Model) : Yes (asgn r) (seeds 28060) :=
  moveClause r 28060 (sparseMask 0x41304d9052705d8084b086d08ef09b509cd09d00b150b63326132773279327d32fb32fd37e338673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7453 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_4_8_10s r h6)
    (cut3_7_8_us r 4 h12)
    (cut3_8_z_7s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_8_z_up r 3 7)
    (cut4_3_10_8s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_7_10_us r 4 h9)
    (cut4_8_10_7s r h7)
    (cut7_3_z_8s r 4 h11)
    (cut7_10_z_us r 4 3 h14)
    (cut7_4_z_10s r 4 h8)
    (cut7_8_z_us r 4 7 h16)
    (cut8_3_z_us r 7 8 h18)
    (cut8_10_z_up r 7 3 h20)
    (cut8_4_z_10p r 7 h19)
    (cut8_7_z_us r 7 4 h17)

theorem seed28061 (r : Model) : Yes (asgn r) (seeds 28061) :=
  moveClause r 28061 (sparseMask 0x41904ea052708560905096909b509cd0b150b633263328f3291329532fb32fd37e538cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7454 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6771 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 10 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h10)
    (cut3_4_9_10s r h6)
    (cut3_7_9_us r 4 h12)
    (cut3_9_z_7s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_9_z_up r 3 7)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h15)
    (cut4_7_10_us r 4 h9)
    (cut4_9_10_7s r h7)
    (cut7_3_z_9s r 4 h11)
    (cut7_10_z_us r 4 3 h14)
    (cut7_4_z_10s r 4 h8)
    (cut7_9_z_us r 4 7 h16)
    (cut9_3_z_up r 7 9 h17)
    (cut9_10_z_up r 7 3)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h18)

theorem seed28062 (r : Model) : Yes (asgn r) (seeds 28062) :=
  moveClause r 28062 (sparseMask 0x40104d9052705d8061506c108d509b509d00b150b6b3237323b326f327132ff337335c335c538833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h13)
    (cut3_4_5_10s r h8)
    (cut3_8_5_us r 4 h14)
    (cut3_5_z_8s r 5 h12)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_5_z_up r 3 8)
    (cut4_3_10_5s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_5_10_8s r h6)
    (cut8_3_z_us r 4 5 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_5_z_us r 4 8 h17)
    (cut5_3_8_us r 5 h11)
    (cut5_10_8_us r 3 h9)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed28063 (r : Model) : Yes (asgn r) (seeds 28063) :=
  moveClause r 28063 (sparseMask 0xc9011304d905d806f3079108e309b509d00b150b6b324b324f3273327532ff33f536c136c338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq139 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 4 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h13)
    (cut3_4_6_10s r h8)
    (cut3_8_6_us r 4 h14)
    (cut3_6_z_8s r 6 h12)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_6_z_up r 3 8)
    (cut4_3_10_6s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_6_10_8s r h6)
    (cut8_3_z_us r 4 6 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut6_3_8_us r 6 h11)
    (cut6_10_8_us r 3 h9)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed28064 (r : Model) : Yes (asgn r) (seeds 28064) :=
  moveClause r 28064 (sparseMask 0x40d04d9052705c405d807bb084b08ef09b509cc09d00b150b6b326132653277327932ff37b337b5388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h11)
    (cut3_4_7_10s r h7)
    (cut3_8_7_us r 4 h12)
    (cut3_7_z_8s r 7 h10)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_7_z_up r 3 8)
    (cut4_3_10_7s r h6)
    (cut4_10_z_us r 10 3 h13)
    (cut4_8_10_us r 4 h8)
    (cut4_7_10_8s r h5)
    (cut8_3_z_us r 4 7 h16)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h18)
    (cut8_7_z_us r 4 8 h15)
    (cut7_3_8_us r 7 h9)
    (cut7_10_8_up r 3 h19)
    (cut7_4_8_10p r h17)
    (cut7_8_z_us r 8 4 h14)

theorem seed28065 (r : Model) : Yes (asgn r) (seeds 28065) :=
  moveClause r 28065 (sparseMask 0x41904d804ea052705d808f60909096e09b509d00b150b6b327b3293329532ff388d38cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7538 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h9)
    (cut3_4_9_10s r h6)
    (cut3_8_9_us r 4 h10)
    (cut3_9_z_8s r 9 h11)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_9_z_up r 3 8)
    (cut4_3_10_9s r h5)
    (cut4_10_z_us r 10 3 h12)
    (cut4_8_10_us r 4 h8)
    (cut4_9_10_8s r h7)
    (cut8_3_z_9p r 4 h13)
    (cut8_10_z_up r 4 3 h18)
    (cut8_4_z_10p r 4 h15)
    (cut8_9_z_up r 4 8 h17)
    (cut9_3_z_up r 8 9 h14)
    (cut9_10_z_up r 8 3)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h16)

theorem seed28066 (r : Model) : Yes (asgn r) (seeds 28066) :=
  moveClause r 28066 (sparseMask 0x40104ea0527061b06d0095709b50b150b713239323b328732893301338735c335c538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 10 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h13)
    (cut3_4_5_10s r h8)
    (cut3_9_5_us r 4 h14)
    (cut3_5_z_9s r 5 h12)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_5_z_up r 3 9)
    (cut4_3_10_5s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_5_10_9s r h6)
    (cut9_3_z_up r 4 5 h17)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h18)
    (cut5_3_9_us r 5 h11)
    (cut5_10_9_us r 3 h9)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed28067 (r : Model) : Yes (asgn r) (seeds 28067) :=
  moveClause r 28067 (sparseMask 0x40704ea052706f9079e096109b50b150b71324d324f328b328d3301340336c136c338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 10 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h13)
    (cut3_4_6_10s r h8)
    (cut3_9_6_us r 4 h14)
    (cut3_6_z_9s r 6 h12)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_6_z_up r 3 9)
    (cut4_3_10_6s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_6_10_9s r h6)
    (cut9_3_z_up r 4 6 h17)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h18)
    (cut6_3_9_us r 6 h11)
    (cut6_10_9_us r 3 h9)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed28068 (r : Model) : Yes (asgn r) (seeds 28068) :=
  moveClause r 28068 (sparseMask 0x40d04ea052705c207c10856096909b509ca0b150b7132633265328f3291330137b337b538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 10 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h11)
    (cut3_4_7_10s r h7)
    (cut3_9_7_us r 4 h12)
    (cut3_7_z_9s r 7 h10)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_7_z_up r 3 9)
    (cut4_3_10_7s r h6)
    (cut4_10_z_us r 10 3 h13)
    (cut4_9_10_us r 4 h8)
    (cut4_7_10_9s r h5)
    (cut9_3_z_up r 4 7 h15)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut7_3_9_us r 7 h9)
    (cut7_10_9_up r 3 h18)
    (cut7_4_9_10p r h16)
    (cut7_9_z_us r 9 4 h14)

theorem seed28069 (r : Model) : Yes (asgn r) (seeds 28069) :=
  moveClause r 28069 (sparseMask 0x41304d804ea0527087308f6096e09b50b150b71327b327d329333013867386938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7520 r) rfl
  let h7 := neg h (eq7519 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 10 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_4_8_10s r h7)
    (cut3_9_8_us r 4 h11)
    (cut3_8_z_9s r 8 h9)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_8_z_up r 3 9)
    (cut4_3_10_8s r h6)
    (cut4_10_z_us r 10 3 h12)
    (cut4_9_10_us r 4 h8)
    (cut4_8_10_9s r h5)
    (cut9_3_z_up r 4 8 h14)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)

theorem seed28070 (r : Model) : Yes (asgn r) (seeds 28070) :=
  moveClause r 28070 (sparseMask 0x41904ea050905ec0621093d09bf0b150b71329532b532b732f332f5339b35b735b938cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7176 r) rfl
  let h8 := neg h (eq7175 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6774 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 10 5 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h14)
    (cut3_5_9_10s r h6)
    (cut3_4_9_5s r h8)
    (cut3_9_z_us r 9 4 h16)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut10_4_z_up r 3 5)
    (cut10_9_z_up r 3 4)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut4_3_5_9s r h7)
    (cut4_10_5_us r 3 h12)
    (cut4_5_z_10s r 5 h11)
    (cut4_9_5_us r 4 h13)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_5_z_10p r 4)
    (cut9_4_z_up r 4 5 h18)

theorem seed28071 (r : Model) : Yes (asgn r) (seeds 28071) :=
  moveClause r 28071 (sparseMask 0x40d04c5062106e7078107b5083d09bf09c709cd0b153249325f3265338b338d339335a3370937b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7344 r) rfl
  let h8 := neg h (eq7165 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_5_7_10s r h6)
    (cut3_6_7_5s r h8)
    (cut3_7_z_6s r 7 h14)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut10_6_z_up r 3 5)
    (cut10_7_z_up r 3 6)
    (cut5_3_10_7s r h5)
    (cut5_10_z_us r 10 3 h17)
    (cut5_6_10_us r 5 h11)
    (cut5_7_10_6s r h7)
    (cut6_3_z_7s r 5 h13)
    (cut6_10_z_us r 5 3 h16)
    (cut6_5_z_10s r 5 h10)
    (cut6_7_z_us r 5 6 h18)
    (cut7_3_z_us r 6 7 h20)
    (cut7_10_z_us r 6 3 h15)
    (cut7_5_z_10s r 6 h9)
    (cut7_6_z_us r 6 5 h19)

theorem seed28072 (r : Model) : Yes (asgn r) (seeds 28072) :=
  moveClause r 28072 (sparseMask 0x41304d9062106be06e70791086908e309bf09c709d00b15324b3275327d338b338d35af370b386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7345 r) rfl
  let h8 := neg h (eq7171 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_5_8_10s r h6)
    (cut3_6_8_5s r h8)
    (cut3_8_z_6s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut10_6_z_up r 3 5)
    (cut10_8_z_up r 3 6)
    (cut5_3_10_8s r h5)
    (cut5_10_z_us r 10 3 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_8_10_6s r h7)
    (cut6_3_z_8s r 5 h12)
    (cut6_10_z_us r 5 3 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_8_z_us r 5 6 h16)
    (cut8_3_z_us r 6 8 h18)
    (cut8_10_z_up r 6 3 h20)
    (cut8_5_z_10p r 6 h19)
    (cut8_6_z_us r 6 5 h17)

theorem seed28073 (r : Model) : Yes (asgn r) (seeds 28073) :=
  moveClause r 28073 (sparseMask 0x41904ea062106e7079e0901096109bf09c70b15324d328d3295338b338d35bb370d38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq7177 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 10 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h11)
    (cut3_5_9_10s r h6)
    (cut3_6_9_5s r h8)
    (cut3_9_z_6s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut10_6_z_up r 3 5)
    (cut10_9_z_up r 3 6)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_9_10_6s r h7)
    (cut6_3_z_9s r 5 h12)
    (cut6_10_z_us r 5 3 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_9_z_us r 5 6 h16)
    (cut9_3_z_up r 6 9 h17)
    (cut9_10_z_up r 6 3)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h18)

theorem seed28074 (r : Model) : Yes (asgn r) (seeds 28074) :=
  moveClause r 28074 (sparseMask 0x4c5051505c7062107b109a909bf09cd0b150b41323532553257329f32a132b132d13391339337db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h18)
    (cut3_5_z_10s r 4 h12)
    (cut3_7_z_5s r 4 h15)
    (cut3_4_z_7s r 4 h14)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut10_4_z_up r 3 7)
    (cut5_3_10_us r 4 h11)
    (cut5_10_z_us r 10 3 h17)
    (cut5_7_10_us r 5 h8)
    (cut5_4_10_7s r h5)
    (cut7_3_z_us r 5 4 h20)
    (cut7_10_z_us r 5 3 h16)
    (cut7_5_z_10s r 5 h7)
    (cut7_4_z_us r 5 7 h19)
    (cut4_3_7_us r 4 h13)
    (cut4_10_7_us r 3 h9)
    (cut4_5_7_10s r h6)
    (cut4_7_z_5s r 7 h10)

theorem seed28075 (r : Model) : Yes (asgn r) (seeds 28075) :=
  moveClause r 28075 (sparseMask 0x41304d9062106be07b1084b086d08ef09bf09cd09d00b1532613279327d3391339335b137fb386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq7172 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_5_8_10s r h6)
    (cut3_7_8_5s r h8)
    (cut3_8_z_7s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut10_8_z_up r 3 7)
    (cut5_3_10_8s r h5)
    (cut5_10_z_us r 10 3 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_8_10_7s r h7)
    (cut7_3_z_8s r 5 h12)
    (cut7_10_z_us r 5 3 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_3_z_us r 7 8 h18)
    (cut8_10_z_up r 7 3 h20)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)

theorem seed28076 (r : Model) : Yes (asgn r) (seeds 28076) :=
  moveClause r 28076 (sparseMask 0x41904ea062107b108560905096909bf09cd0b153263329132953391339335bd37fd38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7466 r) rfl
  let h8 := neg h (eq7178 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 10 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h11)
    (cut3_5_9_10s r h6)
    (cut3_7_9_5s r h8)
    (cut3_9_z_7s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut10_9_z_up r 3 7)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_9_10_7s r h7)
    (cut7_3_z_9s r 5 h12)
    (cut7_10_z_us r 5 3 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_9_z_us r 5 7 h16)
    (cut9_3_z_up r 7 9 h17)
    (cut9_10_z_up r 7 3)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h18)

theorem seed28077 (r : Model) : Yes (asgn r) (seeds 28077) :=
  moveClause r 28077 (sparseMask 0x4d9051b05db062106be086509a909bf09d00b150b413237326b326d329f32a132b332e1339738833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h16)
    (cut3_5_z_10s r 4 h11)
    (cut3_8_z_5s r 4 h14)
    (cut3_4_z_8s r 4 h13)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut10_4_z_up r 3 8)
    (cut5_3_10_us r 4 h10)
    (cut5_10_z_us r 10 3 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_4_10_8s r h5)
    (cut8_3_z_us r 5 4 h18)
    (cut8_10_z_up r 5 3 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_4_z_us r 5 8 h17)
    (cut4_3_8_us r 4 h12)
    (cut4_10_8_us r 3 h8)
    (cut4_5_8_10s r h6)
    (cut4_8_z_5s r 8 h9)

theorem seed28078 (r : Model) : Yes (asgn r) (seeds 28078) :=
  moveClause r 28078 (sparseMask 0x41904d804ea062106be086508f60909096e09bf09d00b15327b3295339735bf389d38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7546 r) rfl
  let h8 := neg h (eq7179 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h10)
    (cut3_5_9_10s r h6)
    (cut3_8_9_5s r h8)
    (cut3_9_z_8s r 9 h11)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut10_9_z_up r 3 8)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h12)
    (cut5_8_10_us r 5 h9)
    (cut5_9_10_8s r h7)
    (cut8_3_z_9p r 5 h13)
    (cut8_10_z_up r 5 3 h18)
    (cut8_5_z_10p r 5 h15)
    (cut8_9_z_up r 5 8 h17)
    (cut9_3_z_up r 8 9 h14)
    (cut9_10_z_up r 8 3)
    (cut9_5_z_10p r 8)
    (cut9_8_z_up r 8 5 h16)

theorem seed28079 (r : Model) : Yes (asgn r) (seeds 28079) :=
  moveClause r 28079 (sparseMask 0x4ea052105ec062108fd09a909bf0b150b41323932833285329f32a132b532f1339b38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 10 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h16)
    (cut3_5_z_10s r 4 h11)
    (cut3_9_z_5s r 4 h14)
    (cut3_4_z_9s r 4 h13)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_4_z_up r 3 9)
    (cut5_3_10_us r 4 h10)
    (cut5_10_z_us r 10 3 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_4_10_9s r h5)
    (cut9_3_z_up r 5 4 h17)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)
    (cut9_4_z_up r 5 9 h18)
    (cut4_3_9_us r 4 h12)
    (cut4_10_9_us r 3 h8)
    (cut4_5_9_10s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed28080 (r : Model) : Yes (asgn r) (seeds 28080) :=
  moveClause r 28080 (sparseMask 0x40704ea062106f9079e08fd096109bf0b15324f328b328d339b3403359b36c536c738e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7311 r) rfl
  let h8 := neg h (eq7310 r) rfl
  let h9 := neg h (eq7161 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6905 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 10 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h14)
    (cut3_5_6_10s r h8)
    (cut3_9_6_5s r h9)
    (cut3_6_z_9s r 6 h13)
    (cut10_3_z_up r 3 6)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_6_z_up r 3 9)
    (cut5_3_10_6s r h7)
    (cut5_10_z_us r 10 3 h15)
    (cut5_9_10_us r 5 h11)
    (cut5_6_10_9s r h6)
    (cut9_3_z_up r 5 6 h17)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h18)
    (cut6_3_9_us r 6 h12)
    (cut6_10_9_us r 3 h10)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h16)

theorem seed28081 (r : Model) : Yes (asgn r) (seeds 28081) :=
  moveClause r 28081 (sparseMask 0x40d04ea062106aa07c1085608fd096909bf09ca0b153265328f3291339b35a737b737b938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq7167 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 10 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_5_7_10s r h7)
    (cut3_9_7_5s r h8)
    (cut3_7_z_9s r 7 h11)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_7_z_up r 3 9)
    (cut5_3_10_7s r h6)
    (cut5_10_z_us r 10 3 h13)
    (cut5_9_10_us r 5 h9)
    (cut5_7_10_9s r h5)
    (cut9_3_z_up r 5 7 h15)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut7_3_9_us r 7 h10)
    (cut7_10_9_up r 3 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)

theorem seed28082 (r : Model) : Yes (asgn r) (seeds 28082) :=
  moveClause r 28082 (sparseMask 0xcd014104ea06aa07c1085608fd096909bf09ca0b153265328f3291339b35a737b737b938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq7167 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 3 10 5 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_5_7_10s r h7)
    (cut3_9_7_5s r h8)
    (cut3_7_z_9s r 7 h11)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_7_z_up r 3 9)
    (cut5_3_10_7s r h6)
    (cut5_10_z_us r 10 3 h13)
    (cut5_9_10_us r 5 h9)
    (cut5_7_10_9s r h5)
    (cut9_3_z_up r 5 7 h15)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut7_3_9_us r 7 h10)
    (cut7_10_9_up r 3 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)

theorem seed28083 (r : Model) : Yes (asgn r) (seeds 28083) :=
  moveClause r 28083 (sparseMask 0x41304d804ea0621087308f608fd096e09bf0b15327d3293339b35b3386b386d38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7522 r) rfl
  let h7 := neg h (eq7521 r) rfl
  let h8 := neg h (eq7173 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 10 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_5_8_10s r h7)
    (cut3_9_8_5s r h8)
    (cut3_8_z_9s r 8 h10)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_8_z_up r 3 9)
    (cut5_3_10_8s r h6)
    (cut5_10_z_us r 10 3 h12)
    (cut5_9_10_us r 5 h9)
    (cut5_8_10_9s r h5)
    (cut9_3_z_up r 5 8 h14)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h15)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)

theorem seed28084 (r : Model) : Yes (asgn r) (seeds 28084) :=
  moveClause r 28084 (sparseMask 0xc5016901e50497066d09bf09c70a1d0b1531213125314b32133217323b32a5338b338d34e334e535c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1296 r) rfl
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
  fiveTestAlt r.q 3 10 6 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h11)
    (cut3_6_5_10s r h5)
    (cut3_1_5_6s r h6)
    (cut3_5_z_us r 5 1 h19)
    (cut10_3_z_up r 3 5)
    (cut10_6_z_up r 3 10)
    (cut10_1_z_up r 3 6)
    (cut10_5_z_up r 3 1)
    (cut6_3_10_us r 5 h10)
    (cut6_10_z_us r 10 3 h17)
    (cut6_1_10_us r 6 h12)
    (cut6_5_10_us r 1 h8)
    (cut1_3_6_5s r h7)
    (cut1_10_6_us r 3 h14)
    (cut1_6_z_10s r 6 h13)
    (cut1_5_6_us r 1 h16)
    (cut5_3_z_us r 1 5 h20)
    (cut5_10_z_us r 1 3 h18)
    (cut5_6_z_10s r 1 h9)
    (cut5_1_z_6s r 1 h15)

theorem seed28085 (r : Model) : Yes (asgn r) (seeds 28085) :=
  moveClause r 28085 (sparseMask 0xcd016902f903bd04c5080709c709cd0aa10b15312f314d32153219326534073409364f365137bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7252 r) rfl
  let h8 := neg h (eq7251 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 3 10 6 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h11)
    (cut3_6_7_10s r h6)
    (cut3_2_7_6s r h7)
    (cut3_7_z_us r 7 2 h18)
    (cut10_3_z_up r 3 7)
    (cut10_6_z_up r 3 10)
    (cut10_2_z_up r 3 6)
    (cut10_7_z_up r 3 2)
    (cut6_3_10_7s r h5)
    (cut6_10_z_us r 10 3 h17)
    (cut6_2_10_us r 6 h12)
    (cut6_7_10_us r 2 h10)
    (cut2_3_6_7s r h8)
    (cut2_10_6_us r 3 h14)
    (cut2_6_z_10s r 6 h13)
    (cut2_7_6_us r 2 h15)
    (cut7_3_z_us r 2 7 h19)
    (cut7_10_z_us r 2 3 h16)
    (cut7_6_z_10s r 2 h9)
    (cut7_2_z_us r 2 6 h20)

theorem seed28086 (r : Model) : Yes (asgn r) (seeds 28086) :=
  moveClause r 28086 (sparseMask 0x41304d9050f05db06ff078e08b309c709d00b150b6b327d32bf32c332f732f9340d36a536a7386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6762 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 6 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h14)
    (cut3_6_8_10s r h6)
    (cut3_4_8_6s r h8)
    (cut3_8_z_us r 8 4 h16)
    (cut10_3_z_up r 3 8)
    (cut10_6_z_up r 3 10)
    (cut10_4_z_up r 3 6)
    (cut10_8_z_up r 3 4)
    (cut6_3_10_8s r h5)
    (cut6_10_z_us r 10 3 h15)
    (cut6_4_10_us r 6 h10)
    (cut6_8_10_us r 4 h9)
    (cut4_3_6_8s r h7)
    (cut4_10_6_us r 3 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_8_6_us r 4 h13)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_6_z_10p r 4 h19)
    (cut8_4_z_us r 4 6 h17)

theorem seed28087 (r : Model) : Yes (asgn r) (seeds 28087) :=
  moveClause r 28087 (sparseMask 0x41904ea050f05ec06ff093d09c70b150b71329532c132c332f732f9341136b336b538d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7302 r) rfl
  let h8 := neg h (eq7301 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6774 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 10 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h14)
    (cut3_6_9_10s r h6)
    (cut3_4_9_6s r h8)
    (cut3_9_z_us r 9 4 h16)
    (cut10_3_z_up r 3 9)
    (cut10_6_z_up r 3 10)
    (cut10_4_z_up r 3 6)
    (cut10_9_z_up r 3 4)
    (cut6_3_10_9s r h5)
    (cut6_10_z_us r 10 3 h15)
    (cut6_4_10_us r 6 h10)
    (cut6_9_10_us r 4 h9)
    (cut4_3_6_9s r h7)
    (cut4_10_6_us r 3 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_9_6_us r 4 h13)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h18)

theorem seed28088 (r : Model) : Yes (asgn r) (seeds 28088) :=
  moveClause r 28088 (sparseMask 0x4c5051505c706ff07b509a909c709cd0b150b4132493255325732a332a532bd32d13407340937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 3 10 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h18)
    (cut3_6_z_10s r 4 h12)
    (cut3_7_z_6s r 4 h15)
    (cut3_4_z_7s r 4 h14)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut10_7_z_up r 3 6)
    (cut10_4_z_up r 3 7)
    (cut6_3_10_us r 4 h11)
    (cut6_10_z_us r 10 3 h17)
    (cut6_7_10_us r 6 h8)
    (cut6_4_10_7s r h5)
    (cut7_3_z_us r 6 4 h20)
    (cut7_10_z_us r 6 3 h16)
    (cut7_6_z_10s r 6 h7)
    (cut7_4_z_us r 6 7 h19)
    (cut4_3_7_us r 4 h13)
    (cut4_10_7_us r 3 h9)
    (cut4_6_7_10s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed28089 (r : Model) : Yes (asgn r) (seeds 28089) :=
  moveClause r 28089 (sparseMask 0x41304d906ff078e07b5084b086d08e008ef09c709cd09d00b1532613279327d3407340936ad386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7298 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_6_8_10s r h6)
    (cut3_7_8_6s r h7)
    (cut3_8_z_7s r 8 h12)
    (cut10_3_z_up r 3 8)
    (cut10_6_z_up r 3 10)
    (cut10_7_z_up r 3 6)
    (cut10_8_z_up r 3 7)
    (cut6_3_10_8s r h5)
    (cut6_10_z_us r 10 3 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_8_10_7p r h19)
    (cut7_3_z_8s r 6 h11)
    (cut7_10_z_us r 6 3 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_3_z_us r 7 8 h17)
    (cut8_10_z_up r 7 3 h20)
    (cut8_6_z_10p r 7 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed28090 (r : Model) : Yes (asgn r) (seeds 28090) :=
  moveClause r 28090 (sparseMask 0x4d9051b05db06ff078e086909a909c709d00b150b41324b326b326d32a332a532bf32e1340d38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h16)
    (cut3_6_z_10s r 4 h11)
    (cut3_8_z_6s r 4 h14)
    (cut3_4_z_8s r 4 h13)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut10_8_z_up r 3 6)
    (cut10_4_z_up r 3 8)
    (cut6_3_10_us r 4 h10)
    (cut6_10_z_us r 10 3 h15)
    (cut6_8_10_us r 6 h7)
    (cut6_4_10_8s r h5)
    (cut8_3_z_us r 6 4 h18)
    (cut8_10_z_up r 6 3 h20)
    (cut8_6_z_10p r 6 h19)
    (cut8_4_z_us r 6 8 h17)
    (cut4_3_8_us r 4 h12)
    (cut4_10_8_us r 3 h8)
    (cut4_6_8_10s r h6)
    (cut4_8_z_6s r 8 h9)

theorem seed28091 (r : Model) : Yes (asgn r) (seeds 28091) :=
  moveClause r 28091 (sparseMask 0x4ea052105ec06ff090109a909c70b150b41324d3283328532a332a532c132f1341138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 10 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h16)
    (cut3_6_z_10s r 4 h11)
    (cut3_9_z_6s r 4 h14)
    (cut3_4_z_9s r 4 h13)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut10_4_z_up r 3 9)
    (cut6_3_10_us r 4 h10)
    (cut6_10_z_us r 10 3 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_4_10_9s r h5)
    (cut9_3_z_up r 6 4 h17)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)
    (cut9_4_z_up r 6 9 h18)
    (cut4_3_9_us r 4 h12)
    (cut4_10_9_us r 3 h8)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed28092 (r : Model) : Yes (asgn r) (seeds 28092) :=
  moveClause r 28092 (sparseMask 0x41304d804ea06ff087308de08f60901096e09c70b15327d3293341136af386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq621 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 10 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h10)
    (cut3_6_8_10s r h6)
    (cut3_9_8_6s r h7)
    (cut3_8_z_9s r 8 h9)
    (cut10_3_z_up r 3 8)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut10_8_z_up r 3 9)
    (cut6_3_10_8s r h5)
    (cut6_10_z_us r 10 3 h11)
    (cut6_9_10_us r 6 h8)
    (cut6_8_10_9p r h14)
    (cut9_3_z_up r 6 8 h13)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h15)
    (cut8_3_9_up r 8 h12)
    (cut8_10_9_up r 3)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h16)

theorem seed28093 (r : Model) : Yes (asgn r) (seeds 28093) :=
  moveClause r 28093 (sparseMask 0x4700c9018b04af074509c709cd0b150bc73129313131853187318d324f32a933ad33af3407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6639 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h11)
    (cut3_7_6_10s r h5)
    (cut3_0_6_7s r h8)
    (cut3_6_z_us r 6 0 h19)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_0_z_up r 3 7)
    (cut10_6_z_up r 3 0)
    (cut7_3_10_us r 6 h10)
    (cut7_10_z_us r 10 3 h17)
    (cut7_0_10_us r 7 h12)
    (cut7_6_10_us r 0 h6)
    (cut0_3_7_6s r h9)
    (cut0_10_7_us r 3 h13)
    (cut0_7_z_10s r 7 h14)
    (cut0_6_7_us r 0 h16)
    (cut6_3_z_us r 0 6 h20)
    (cut6_10_z_us r 0 3 h18)
    (cut6_7_z_10s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed28094 (r : Model) : Yes (asgn r) (seeds 28094) :=
  moveClause r 28094 (sparseMask 0xc9018b01eb04af074509c709cd0a2b0b153169316d3189321b321f324f32a93407340935fb35fd36c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7210 r) rfl
  let h7 := neg h (eq7209 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 7 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h11)
    (cut3_7_6_10s r h5)
    (cut3_1_6_7s r h6)
    (cut3_6_z_us r 6 1 h19)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_1_z_up r 3 7)
    (cut10_6_z_up r 3 1)
    (cut7_3_10_us r 6 h10)
    (cut7_10_z_us r 10 3 h17)
    (cut7_1_10_us r 7 h12)
    (cut7_6_10_us r 1 h8)
    (cut1_3_7_6s r h7)
    (cut1_10_7_us r 3 h14)
    (cut1_7_z_10s r 7 h13)
    (cut1_6_7_us r 1 h16)
    (cut6_3_z_us r 1 6 h20)
    (cut6_10_z_us r 1 3 h18)
    (cut6_7_z_10s r 1 h9)
    (cut6_1_z_7s r 1 h15)

theorem seed28095 (r : Model) : Yes (asgn r) (seeds 28095) :=
  moveClause r 28095 (sparseMask 0xc5018b04970515066d09bf09cd0b150b4d323b32a932c532c732d132fb32fd33913393359f35a135c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq7164 r) rfl
  let h7 := neg h (eq7163 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6799 r) rfl
  let h14 := neg h (eq6798 r) rfl
  let h15 := neg h (eq6784 r) rfl
  let h16 := neg h (eq6729 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 3 10 7 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h16)
    (cut3_7_5_10s r h5)
    (cut3_4_5_7s r h7)
    (cut3_5_z_us r 5 4 h19)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_5_z_up r 3 4)
    (cut7_3_10_us r 5 h15)
    (cut7_10_z_us r 10 3 h17)
    (cut7_4_10_us r 7 h10)
    (cut7_5_10_us r 4 h8)
    (cut4_3_7_5s r h6)
    (cut4_10_7_us r 3 h12)
    (cut4_7_z_10s r 7 h11)
    (cut4_5_7_us r 4 h14)
    (cut5_3_z_us r 4 5 h20)
    (cut5_10_z_us r 4 3 h18)
    (cut5_7_z_10s r 4 h9)
    (cut5_4_z_7s r 4 h13)

theorem seed28096 (r : Model) : Yes (asgn r) (seeds 28096) :=
  moveClause r 28096 (sparseMask 0x40704af0515074507c709c709cd0b150b59324f32a932c932cb32d132fb32fd340734093697369936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6801 r) rfl
  let h14 := neg h (eq6800 r) rfl
  let h15 := neg h (eq6784 r) rfl
  let h16 := neg h (eq6739 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 3 10 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h16)
    (cut3_7_6_10s r h5)
    (cut3_4_6_7s r h7)
    (cut3_6_z_us r 6 4 h19)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_6_z_up r 3 4)
    (cut7_3_10_us r 6 h15)
    (cut7_10_z_us r 10 3 h17)
    (cut7_4_10_us r 7 h10)
    (cut7_6_10_us r 4 h8)
    (cut4_3_7_6s r h6)
    (cut4_10_7_us r 3 h12)
    (cut4_7_z_10s r 7 h11)
    (cut4_6_7_us r 4 h14)
    (cut6_3_z_us r 4 6 h20)
    (cut6_10_z_us r 4 3 h18)
    (cut6_7_z_10s r 4 h9)
    (cut6_4_z_7s r 4 h13)

theorem seed28097 (r : Model) : Yes (asgn r) (seeds 28097) :=
  moveClause r 28097 (sparseMask 0xc9018b04af0515074509c709cd0b150b59324f32a932c932cb32d132fb32fd340734093697369936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6801 r) rfl
  let h14 := neg h (eq6800 r) rfl
  let h15 := neg h (eq6784 r) rfl
  let h16 := neg h (eq6739 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 7 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h16)
    (cut3_7_6_10s r h5)
    (cut3_4_6_7s r h7)
    (cut3_6_z_us r 6 4 h19)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_6_z_up r 3 4)
    (cut7_3_10_us r 6 h15)
    (cut7_10_z_us r 10 3 h17)
    (cut7_4_10_us r 7 h10)
    (cut7_6_10_us r 4 h8)
    (cut4_3_7_6s r h6)
    (cut4_10_7_us r 3 h12)
    (cut4_7_z_10s r 7 h11)
    (cut4_6_7_us r 4 h14)
    (cut6_3_z_us r 4 6 h20)
    (cut6_10_z_us r 4 3 h18)
    (cut6_7_z_10s r 4 h9)
    (cut6_4_z_7s r 4 h13)

theorem seed28098 (r : Model) : Yes (asgn r) (seeds 28098) :=
  moveClause r 28098 (sparseMask 0x41304c204d9051505db07c7084808b308ec09cd09d00b150b6b327d32cd32d132fb32fd379337953873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h12)
    (cut3_7_8_10s r h5)
    (cut3_4_8_7s r h7)
    (cut3_8_z_us r 8 4 h14)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_8_z_up r 3 4)
    (cut7_3_10_8p r h17)
    (cut7_10_z_us r 10 3 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut4_3_7_8s r h6)
    (cut4_10_7_us r 3 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_3_z_us r 4 8 h16)
    (cut8_10_z_up r 4 3 h20)
    (cut8_7_z_10p r 4 h18)
    (cut8_4_z_us r 4 7 h15)

theorem seed28099 (r : Model) : Yes (asgn r) (seeds 28099) :=
  moveClause r 28099 (sparseMask 0x41904c004ea051505ec07c7093d096609cd0b150b71329532cf32d132fb32fd37a337a538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h12)
    (cut3_7_9_10s r h5)
    (cut3_4_9_7s r h7)
    (cut3_9_z_us r 9 4 h14)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_9_z_up r 3 4)
    (cut7_3_10_9p r h15)
    (cut7_10_z_us r 10 3 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_3_7_9s r h6)
    (cut4_10_7_us r 3 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_3_z_up r 4 9 h16)
    (cut9_10_z_up r 4 3)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed28100 (r : Model) : Yes (asgn r) (seeds 28100) :=
  moveClause r 28100 (sparseMask 0x41304c204d9060f06c107c70848086508ec09cd09d00b153237327d3357335f33913393379737993873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h12)
    (cut3_7_8_10s r h5)
    (cut3_5_8_7s r h7)
    (cut3_8_z_5s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut10_8_z_up r 3 5)
    (cut7_3_10_8p r h17)
    (cut7_10_z_us r 10 3 h14)
    (cut7_5_10_us r 7 h8)
    (cut7_8_10_up r 5 h19)
    (cut5_3_7_8s r h6)
    (cut5_10_7_us r 3 h10)
    (cut5_7_z_10s r 7 h9)
    (cut5_8_7_us r 5 h11)
    (cut8_3_z_us r 5 8 h16)
    (cut8_10_z_up r 5 3 h20)
    (cut8_7_z_10p r 5 h18)
    (cut8_5_z_us r 5 7 h15)

theorem seed28101 (r : Model) : Yes (asgn r) (seeds 28101) :=
  moveClause r 28101 (sparseMask 0x41904c004ea060f06d007c708fd096609cd0b1532393295335b335f3391339337a737a938d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h12)
    (cut3_7_9_10s r h5)
    (cut3_5_9_7s r h7)
    (cut3_9_z_5s r 9 h13)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut10_9_z_up r 3 5)
    (cut7_3_10_9p r h15)
    (cut7_10_z_us r 10 3 h14)
    (cut7_5_10_us r 7 h8)
    (cut7_9_10_up r 5 h18)
    (cut5_3_7_9s r h6)
    (cut5_10_7_us r 3 h10)
    (cut5_7_z_10s r 7 h9)
    (cut5_9_7_us r 5 h11)
    (cut9_3_z_up r 5 9 h16)
    (cut9_10_z_up r 5 3)
    (cut9_7_z_10p r 5)
    (cut9_5_z_up r 5 7 h17)

theorem seed28102 (r : Model) : Yes (asgn r) (seeds 28102) :=
  moveClause r 28102 (sparseMask 0x401060906ed07c709cd0b15323b32453247325f32a9334d33513353339333e73407340935a335c93709) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7165 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq6784 r) rfl
  let h16 := neg h (eq6747 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq6729 r) rfl
  let h20 := neg h (eq1256 r) rfl
  fiveTest r.q 3 10 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h19)
    (cut3_7_5_10s r h6)
    (cut3_6_5_7s r h7)
    (cut3_5_z_6s r 5 h18)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut10_6_z_up r 3 7)
    (cut10_5_z_up r 3 6)
    (cut7_3_10_us r 5 h15)
    (cut7_10_z_us r 10 3 h20)
    (cut7_6_10_us r 7 h8)
    (cut7_5_10_us r 6 h11)
    (cut6_3_7_us r 5 h16)
    (cut6_10_7_us r 3 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_5_7_us r 6 h12)
    (cut5_3_6_us r 5 h17)
    (cut5_10_6_us r 3 h14)
    (cut5_7_6_10s r h5)
    (cut5_6_z_7s r 6 h13)

theorem seed28103 (r : Model) : Yes (asgn r) (seeds 28103) :=
  moveClause r 28103 (sparseMask 0x41304c204d906ed079107c70848086908ec09cd09d00b15324b327d33df33e734073409379b379d3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7418 r) rfl
  let h7 := neg h (eq7417 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h12)
    (cut3_7_8_10s r h5)
    (cut3_6_8_7s r h7)
    (cut3_8_z_6s r 8 h13)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut10_6_z_up r 3 7)
    (cut10_8_z_up r 3 6)
    (cut7_3_10_8p r h17)
    (cut7_10_z_us r 10 3 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut6_3_7_8s r h6)
    (cut6_10_7_us r 3 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_3_z_us r 6 8 h16)
    (cut8_10_z_up r 6 3 h20)
    (cut8_7_z_10p r 6 h18)
    (cut8_6_z_us r 6 7 h15)

theorem seed28104 (r : Model) : Yes (asgn r) (seeds 28104) :=
  moveClause r 28104 (sparseMask 0x4d9051b05c405db07c70848086d08ec09a909cd09d00b150b413261326b326d32a732a932cd32e1388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h14)
    (cut3_7_z_10s r 4 h9)
    (cut3_8_z_7s r 4 h12)
    (cut3_4_z_8s r 4 h11)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut10_8_z_up r 3 7)
    (cut10_4_z_up r 3 8)
    (cut7_3_10_us r 4 h8)
    (cut7_10_z_us r 10 3 h13)
    (cut7_8_10_up r 7 h19)
    (cut7_4_10_8p r h17)
    (cut8_3_z_us r 7 4 h16)
    (cut8_10_z_up r 7 3 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_4_z_us r 7 8 h15)
    (cut4_3_8_us r 4 h10)
    (cut4_10_8_us r 3 h6)
    (cut4_7_8_10s r h5)
    (cut4_8_z_7s r 8 h7)

theorem seed28105 (r : Model) : Yes (asgn r) (seeds 28105) :=
  moveClause r 28105 (sparseMask 0x40104d9061506ac06c107c70848086d08ec09cd09d00b15323b326f327132a93357337335a535c9389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7166 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h13)
    (cut3_7_5_10s r h6)
    (cut3_8_5_7s r h7)
    (cut3_5_z_8s r 5 h12)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut10_8_z_up r 3 7)
    (cut10_5_z_up r 3 8)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h14)
    (cut7_8_10_up r 7 h19)
    (cut7_5_10_8p r h17)
    (cut8_3_z_us r 7 5 h16)
    (cut8_10_z_up r 7 3 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_5_z_us r 7 8 h15)
    (cut5_3_8_us r 5 h11)
    (cut5_10_8_us r 3 h8)
    (cut5_7_8_10s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed28106 (r : Model) : Yes (asgn r) (seeds 28106) :=
  moveClause r 28106 (sparseMask 0x4ea052105c205ec07c70905096609a909cd0b150b4132633283328532a732a932cf32f138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h14)
    (cut3_7_z_10s r 4 h9)
    (cut3_9_z_7s r 4 h12)
    (cut3_4_z_9s r 4 h11)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_4_z_up r 3 9)
    (cut7_3_10_us r 4 h8)
    (cut7_10_z_us r 10 3 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_4_10_9p r h16)
    (cut9_3_z_up r 7 4 h15)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)
    (cut9_4_z_up r 7 9 h17)
    (cut4_3_9_us r 4 h10)
    (cut4_10_9_us r 3 h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed28107 (r : Model) : Yes (asgn r) (seeds 28107) :=
  moveClause r 28107 (sparseMask 0x40104ea061b06aa06d007c70905096609cd0b15323b3287328932a9335b338735a735c938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h13)
    (cut3_7_5_10s r h6)
    (cut3_9_5_7s r h7)
    (cut3_5_z_9s r 5 h12)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_5_z_up r 3 9)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h14)
    (cut7_9_10_up r 7 h18)
    (cut7_5_10_9p r h16)
    (cut9_3_z_up r 7 5 h15)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)
    (cut9_5_z_up r 7 9 h17)
    (cut5_3_9_us r 5 h11)
    (cut5_10_9_us r 3 h8)
    (cut5_7_9_10s r h5)
    (cut5_9_z_7s r 9 h9)

theorem seed28108 (r : Model) : Yes (asgn r) (seeds 28108) :=
  moveClause r 28108 (sparseMask 0xc9018b04ea06f9077c079e08380905096609cd0b15324f328b328d32a933e3340336a136c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 3 10 7 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_6_us r 3 h12)
    (cut3_7_6_10s r h5)
    (cut3_9_6_7s r h6)
    (cut3_6_z_9s r 6 h11)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_6_z_up r 3 9)
    (cut7_3_10_us r 6 h9)
    (cut7_10_z_us r 10 3 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_6_10_9p r h15)
    (cut9_3_z_up r 7 6 h14)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)
    (cut9_6_z_up r 7 9 h16)
    (cut6_3_9_us r 6 h10)
    (cut6_10_9_us r 3 h7)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)

theorem seed28109 (r : Model) : Yes (asgn r) (seeds 28109) :=
  moveClause r 28109 (sparseMask 0x41304c204d804ea07c7087308f609050966096e09cd0b15327d3293379f3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq610 r) rfl
  let h11 := pos h (eq621 r) rfl
  let h12 := pos h (eq630 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 3 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h8)
    (cut3_7_8_10s r h5)
    (cut3_9_8_7s r h6)
    (cut3_8_z_9s r 8 h7)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_8_z_up r 3 9)
    (cut7_3_10_8p r h10)
    (cut7_10_z_us r 10 3 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_3_z_up r 7 8 h12)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_3_9_up r 8 h11)
    (cut8_10_9_up r 3)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed28110 (r : Model) : Yes (asgn r) (seeds 28110) :=
  moveClause r 28110 (sparseMask 0xd1018b04c204d804ea087308f609050966096e09cd0b15327d3293379f3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq610 r) rfl
  let h11 := pos h (eq621 r) rfl
  let h12 := pos h (eq630 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 10 7 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_8_us r 3 h8)
    (cut3_7_8_10s r h5)
    (cut3_9_8_7s r h6)
    (cut3_8_z_9s r 8 h7)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_8_z_up r 3 9)
    (cut7_3_10_8p r h10)
    (cut7_10_z_us r 10 3 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_3_z_up r 7 8 h12)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_3_9_up r 8 h11)
    (cut8_10_9_up r 3)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed28111 (r : Model) : Yes (asgn r) (seeds 28111) :=
  moveClause r 28111 (sparseMask 0x5100cd01a601a704c504d60807084808ec09cd09d00b150c0b3171317931bf31c13265341f342137bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 8 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h8)
    (cut3_8_7_10s r h5)
    (cut3_0_7_8s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_0_z_up r 3 8)
    (cut10_7_z_up r 3 0)
    (cut8_3_10_up r 7 h17)
    (cut8_10_z_up r 10 3 h20)
    (cut8_0_10_up r 8 h16)
    (cut8_7_10_up r 0 h18)
    (cut0_3_8_7s r h7)
    (cut0_10_8_us r 3 h9)
    (cut0_8_z_10s r 8 h10)
    (cut0_7_8_us r 0 h12)
    (cut7_3_z_us r 0 7 h15)
    (cut7_10_z_us r 0 3 h13)
    (cut7_8_z_10p r 0 h19)
    (cut7_0_z_8s r 0 h11)

theorem seed28112 (r : Model) : Yes (asgn r) (seeds 28112) :=
  moveClause r 28112 (sparseMask 0xc901a701f102c004af04d60745078e09c709d00a2b0b1531a731ab31c33223324f340d3611361336cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 3 10 8 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h9)
    (cut3_8_6_10s r h5)
    (cut3_1_6_8s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut10_1_z_up r 3 8)
    (cut10_6_z_up r 3 1)
    (cut8_3_10_up r 6 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut8_1_10_up r 8 h17)
    (cut8_6_10_up r 1 h19)
    (cut1_3_8_6s r h7)
    (cut1_10_8_us r 3 h11)
    (cut1_8_z_10s r 8 h10)
    (cut1_6_8_us r 1 h13)
    (cut6_3_z_us r 1 6 h16)
    (cut6_10_z_us r 1 3 h14)
    (cut6_8_z_10s r 1 h8)
    (cut6_1_z_8s r 1 h12)

theorem seed28113 (r : Model) : Yes (asgn r) (seeds 28113) :=
  moveClause r 28113 (sparseMask 0xcd01a701f102c004c504d60807084808ec09cd09d00a370b1531af31b331c3322332653713371537bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 8 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h8)
    (cut3_8_7_10s r h5)
    (cut3_1_7_8s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_1_z_up r 3 8)
    (cut10_7_z_up r 3 1)
    (cut8_3_10_up r 7 h17)
    (cut8_10_z_up r 10 3 h20)
    (cut8_1_10_up r 8 h16)
    (cut8_7_10_up r 1 h18)
    (cut1_3_8_7s r h7)
    (cut1_10_8_us r 3 h10)
    (cut1_8_z_10s r 8 h9)
    (cut1_7_8_us r 1 h12)
    (cut7_3_z_us r 1 7 h15)
    (cut7_10_z_us r 1 3 h13)
    (cut7_8_z_10p r 1 h19)
    (cut7_1_z_8s r 1 h11)

theorem seed28114 (r : Model) : Yes (asgn r) (seeds 28114) :=
  moveClause r 28114 (sparseMask 0xc501a7030503ce049704d6066d06be09bf09d00a8b0b1531a131a531c53225323b33973563356535cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq7134 r) rfl
  let h7 := neg h (eq7133 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 8 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h9)
    (cut3_8_5_10s r h5)
    (cut3_2_5_8s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut10_2_z_up r 3 8)
    (cut10_5_z_up r 3 2)
    (cut8_3_10_up r 5 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut8_2_10_up r 8 h17)
    (cut8_5_10_up r 2 h19)
    (cut2_3_8_5s r h7)
    (cut2_10_8_us r 3 h11)
    (cut2_8_z_10s r 8 h10)
    (cut2_5_8_us r 2 h13)
    (cut5_3_z_us r 2 5 h16)
    (cut5_10_z_us r 2 3 h14)
    (cut5_8_z_10s r 2 h8)
    (cut5_2_z_8s r 2 h12)

theorem seed28115 (r : Model) : Yes (asgn r) (seeds 28115) :=
  moveClause r 28115 (sparseMask 0x40d04c504d6051b05d808070848087908ec09cd09d00b150b63326532db32dd32e132ff3793379537bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_8_7_10s r h5)
    (cut3_4_7_8s r h7)
    (cut3_7_z_us r 7 4 h14)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_4_z_up r 3 8)
    (cut10_7_z_up r 3 4)
    (cut8_3_10_up r 7 h16)
    (cut8_10_z_up r 10 3 h20)
    (cut8_4_10_up r 8 h17)
    (cut8_7_10_up r 4 h18)
    (cut4_3_8_7s r h6)
    (cut4_10_8_us r 3 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_3_z_us r 4 7 h15)
    (cut7_10_z_us r 4 3 h13)
    (cut7_8_z_10p r 4 h19)
    (cut7_4_z_8s r 4 h10)

theorem seed28116 (r : Model) : Yes (asgn r) (seeds 28116) :=
  moveClause r 28116 (sparseMask 0x41904ea051b05d805ec0879093d09d00b150b71329532df32e132ff3857385938d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7512 r) rfl
  let h7 := neg h (eq7511 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h11)
    (cut3_8_9_10s r h5)
    (cut3_4_9_8s r h7)
    (cut3_9_z_us r 9 4 h12)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut10_4_z_up r 3 8)
    (cut10_9_z_up r 3 4)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_3_8_9s r h6)
    (cut4_10_8_us r 3 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_3_z_up r 4 9 h13)
    (cut9_10_z_up r 4 3)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed28117 (r : Model) : Yes (asgn r) (seeds 28117) :=
  moveClause r 28117 (sparseMask 0x40d04c504d6061506be07b10848087908ec09cd09d00b15323532653369336b337333973797379937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_8_7_10s r h5)
    (cut3_5_7_8s r h7)
    (cut3_7_z_5s r 7 h13)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut10_7_z_up r 3 5)
    (cut8_3_10_up r 7 h16)
    (cut8_10_z_up r 10 3 h20)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut5_3_8_7s r h6)
    (cut5_10_8_us r 3 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_7_8_us r 5 h11)
    (cut7_3_z_us r 5 7 h15)
    (cut7_10_z_us r 5 3 h14)
    (cut7_8_z_10p r 5 h19)
    (cut7_5_z_8s r 5 h10)

theorem seed28118 (r : Model) : Yes (asgn r) (seeds 28118) :=
  moveClause r 28118 (sparseMask 0x41904ea061506be06d0087908fd09d00b1532393295336f33733397385b385d38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7514 r) rfl
  let h7 := neg h (eq7513 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h11)
    (cut3_8_9_10s r h5)
    (cut3_5_9_8s r h7)
    (cut3_9_z_5s r 9 h12)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut10_9_z_up r 3 5)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)
    (cut8_5_10_up r 8 h14)
    (cut8_9_10_up r 5)
    (cut5_3_8_9s r h6)
    (cut5_10_8_us r 3 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_9_8_us r 5 h10)
    (cut9_3_z_up r 5 9 h13)
    (cut9_10_z_up r 5 3)
    (cut9_8_z_10p r 5)
    (cut9_5_z_up r 5 8 h15)

theorem seed28119 (r : Model) : Yes (asgn r) (seeds 28119) :=
  moveClause r 28119 (sparseMask 0x41904ea06f3078e079e0879090109d00b15324d329533f133f5340d385f386138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7516 r) rfl
  let h7 := neg h (eq7515 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h11)
    (cut3_8_9_10s r h5)
    (cut3_6_9_8s r h7)
    (cut3_9_z_6s r 9 h12)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut10_6_z_up r 3 8)
    (cut10_9_z_up r 3 6)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)
    (cut8_6_10_up r 8 h14)
    (cut8_9_10_up r 6)
    (cut6_3_8_9s r h6)
    (cut6_10_8_us r 3 h9)
    (cut6_8_z_10s r 8 h8)
    (cut6_9_8_us r 6 h10)
    (cut9_3_z_up r 6 9 h13)
    (cut9_10_z_up r 6 3)
    (cut9_8_z_10p r 6)
    (cut9_6_z_up r 6 8 h15)

theorem seed28120 (r : Model) : Yes (asgn r) (seeds 28120) :=
  moveClause r 28120 (sparseMask 0x40104d6060f06be07bb0848087908ec09cc09d00b15323b3259325b3279335f3369336b35b135cb37fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7172 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h14)
    (cut3_8_5_10s r h6)
    (cut3_7_5_8s r h7)
    (cut3_5_z_7s r 5 h13)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut10_7_z_up r 3 8)
    (cut10_5_z_up r 3 7)
    (cut8_3_10_up r 5 h15)
    (cut8_10_z_up r 10 3 h20)
    (cut8_7_10_up r 8 h17)
    (cut8_5_10_up r 7 h16)
    (cut7_3_8_us r 5 h11)
    (cut7_10_8_up r 3 h19)
    (cut7_8_z_10p r 8 h18)
    (cut7_5_8_us r 7 h8)
    (cut5_3_7_us r 5 h12)
    (cut5_10_7_us r 3 h10)
    (cut5_8_7_10s r h5)
    (cut5_7_z_8s r 7 h9)

theorem seed28121 (r : Model) : Yes (asgn r) (seeds 28121) :=
  moveClause r 28121 (sparseMask 0x41904c404ea07bb08480856087908ec0905096809cc09d00b1532633295386338d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7517 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := pos h (eq611 r) rfl
  let h10 := pos h (eq630 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_9_us r 3 h7)
    (cut3_8_9_10s r h5)
    (cut3_7_9_8s r h6)
    (cut3_9_z_7s r 9 h8)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut10_7_z_up r 3 8)
    (cut10_9_z_up r 3 7)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_3_8_9p r h9)
    (cut7_10_8_up r 3 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_3_z_up r 7 9 h10)
    (cut9_10_z_up r 7 3)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed28122 (r : Model) : Yes (asgn r) (seeds 28122) :=
  moveClause r 28122 (sparseMask 0x40104d604ea061b06d00879090909d00b15323b32873289336f338735b335cb38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_8_5_10s r h6)
    (cut3_9_5_8s r h7)
    (cut3_5_z_9s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut10_5_z_up r 3 9)
    (cut8_3_10_up r 5 h13)
    (cut8_10_z_up r 10 3 h16)
    (cut8_9_10_up r 8)
    (cut8_5_10_9p r )
    (cut9_3_z_up r 8 5 h14)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)
    (cut9_5_z_up r 8 9 h15)
    (cut5_3_9_us r 5 h10)
    (cut5_10_9_us r 3 h8)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h9)

theorem seed28123 (r : Model) : Yes (asgn r) (seeds 28123) :=
  moveClause r 28123 (sparseMask 0x40d04d604ea07c1085608790909096809ca09d00b153265328f3291379f37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h9)
    (cut3_8_7_10s r h5)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h8)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut10_7_z_up r 3 9)
    (cut8_3_10_up r 7 h10)
    (cut8_10_z_up r 10 3 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_3_z_up r 8 7 h11)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_3_9_us r 7 h7)
    (cut7_10_9_up r 3 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed28124 (r : Model) : Yes (asgn r) (seeds 28124) :=
  moveClause r 28124 (sparseMask 0xcd01a704d604ea07c108560909096809ca09d00b153265328f3291379f37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 8 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h9)
    (cut3_8_7_10s r h5)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h8)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut10_7_z_up r 3 9)
    (cut8_3_10_up r 7 h10)
    (cut8_10_z_up r 10 3 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_3_z_up r 8 7 h11)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_3_9_us r 7 h7)
    (cut7_10_9_up r 3 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed28125 (r : Model) : Yes (asgn r) (seeds 28125) :=
  moveClause r 28125 (sparseMask 0x5b00cd01bd04c50807096609cd0b150c0b317b318331f331f532653423342537c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 3 10 9 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h8)
    (cut3_9_7_10s r h5)
    (cut3_0_7_9s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_7_z_up r 3 0)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut0_3_9_7s r h7)
    (cut0_10_9_us r 3 h9)
    (cut0_9_z_10s r 9 h10)
    (cut0_7_9_us r 0 h12)
    (cut7_3_z_us r 0 7 h15)
    (cut7_10_z_us r 0 3 h13)
    (cut7_9_z_10p r 0 h16)
    (cut7_0_z_9s r 0 h11)

theorem seed28126 (r : Model) : Yes (asgn r) (seeds 28126) :=
  moveClause r 28126 (sparseMask 0x5b00d101aa01bd04d908b309d00b150c4d31b731f331f5327d346334653875) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7006 r) rfl
  let h7 := neg h (eq7005 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 9 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut3_0_8_9s r h6)
    (cut3_8_z_us r 8 0 h12)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_0_z_up r 3 9)
    (cut10_8_z_up r 3 0)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut0_3_9_8s r h7)
    (cut0_10_9_us r 3 h9)
    (cut0_9_z_10s r 9 h10)
    (cut0_8_9_us r 0 h11)
    (cut8_3_z_us r 0 8 h13)
    (cut8_10_z_up r 0 3 h15)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h14)

theorem seed28127 (r : Model) : Yes (asgn r) (seeds 28127) :=
  moveClause r 28127 (sparseMask 0xc501bd01f70497066d09bf0a1d0b1531d731db31f73227323b339b351f352135cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1296 r) rfl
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
  fiveTestAlt r.q 3 10 9 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h9)
    (cut3_9_5_10s r h5)
    (cut3_1_5_9s r h6)
    (cut3_5_z_us r 5 1 h15)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_5_z_up r 3 1)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut1_3_9_5s r h7)
    (cut1_10_9_us r 3 h11)
    (cut1_9_z_10s r 9 h10)
    (cut1_5_9_us r 1 h13)
    (cut5_3_z_us r 1 5 h16)
    (cut5_10_z_us r 1 3 h14)
    (cut5_9_z_10s r 1 h8)
    (cut5_1_z_9s r 1 h12)

theorem seed28128 (r : Model) : Yes (asgn r) (seeds 28128) :=
  moveClause r 28128 (sparseMask 0xc901bd01f704af074509c70a2b0b1531df31e331f73227324f34113627362936cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 3 10 9 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h9)
    (cut3_9_6_10s r h5)
    (cut3_1_6_9s r h6)
    (cut3_6_z_us r 6 1 h15)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_6_z_up r 3 1)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut1_3_9_6s r h7)
    (cut1_10_9_us r 3 h11)
    (cut1_9_z_10s r 9 h10)
    (cut1_6_9_us r 1 h13)
    (cut6_3_z_us r 1 6 h16)
    (cut6_10_z_us r 1 3 h14)
    (cut6_9_z_10s r 1 h8)
    (cut6_1_z_9s r 1 h12)

theorem seed28129 (r : Model) : Yes (asgn r) (seeds 28129) :=
  moveClause r 28129 (sparseMask 0xcd01bd01f704c50807096609cd0a370b1531e731eb31f732273265372b372d37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 3 10 9 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h8)
    (cut3_9_7_10s r h5)
    (cut3_1_7_9s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_7_z_up r 3 1)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut1_3_9_7s r h7)
    (cut1_10_9_us r 3 h10)
    (cut1_9_z_10s r 9 h9)
    (cut1_7_9_us r 1 h12)
    (cut7_3_z_us r 1 7 h15)
    (cut7_10_z_us r 1 3 h13)
    (cut7_9_z_10p r 1 h16)
    (cut7_1_z_9s r 1 h11)

theorem seed28130 (r : Model) : Yes (asgn r) (seeds 28130) :=
  moveClause r 28130 (sparseMask 0xd101bd01f702c204d908b309d00a410b1531ef31f73227327d380338053875) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 10 9 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut3_1_8_9s r h6)
    (cut3_8_z_us r 8 1 h12)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_1_z_up r 3 9)
    (cut10_8_z_up r 3 1)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut1_3_9_8s r h7)
    (cut1_10_9_us r 3 h10)
    (cut1_9_z_10s r 9 h9)
    (cut1_8_9_us r 1 h11)
    (cut8_3_z_us r 1 8 h13)
    (cut8_10_z_up r 1 3 h15)
    (cut8_9_z_10p r 1)
    (cut8_1_z_9p r 1 h14)

theorem seed28131 (r : Model) : Yes (asgn r) (seeds 28131) :=
  moveClause r 28131 (sparseMask 0xc901bd030b04af074509c70a970b1531e131e531f93229324f34113673367536cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7270 r) rfl
  let h7 := neg h (eq7269 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTestAlt r.q 3 10 9 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h9)
    (cut3_9_6_10s r h5)
    (cut3_2_6_9s r h6)
    (cut3_6_z_us r 6 2 h15)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_2_z_up r 3 9)
    (cut10_6_z_up r 3 2)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut2_3_9_6s r h7)
    (cut2_10_9_us r 3 h11)
    (cut2_9_z_10s r 9 h10)
    (cut2_6_9_us r 2 h13)
    (cut6_3_z_us r 2 6 h16)
    (cut6_10_z_us r 2 3 h14)
    (cut6_9_z_10s r 2 h8)
    (cut6_2_z_9s r 2 h12)

theorem seed28132 (r : Model) : Yes (asgn r) (seeds 28132) :=
  moveClause r 28132 (sparseMask 0x40704af05210745090f09c70b150b59324f32e732e932f13301341136b336b536cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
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
  fiveTest r.q 3 10 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h13)
    (cut3_9_6_10s r h5)
    (cut3_4_6_9s r h7)
    (cut3_6_z_us r 6 4 h15)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_6_z_up r 3 4)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut4_3_9_6s r h6)
    (cut4_10_9_us r 3 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_6_9_us r 4 h12)
    (cut6_3_z_us r 4 6 h16)
    (cut6_10_z_us r 4 3 h14)
    (cut6_9_z_10s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed28133 (r : Model) : Yes (asgn r) (seeds 28133) :=
  moveClause r 28133 (sparseMask 0xc901bd04af0521074509c70b150b59324f32e732e932f13301341136b336b536cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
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
  fiveTestAlt r.q 3 10 9 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_6_us r 3 h13)
    (cut3_9_6_10s r h5)
    (cut3_4_6_9s r h7)
    (cut3_6_z_us r 6 4 h15)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_6_z_up r 3 4)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut4_3_9_6s r h6)
    (cut4_10_9_us r 3 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_6_9_us r 4 h12)
    (cut6_3_z_us r 4 6 h16)
    (cut6_10_z_us r 4 3 h14)
    (cut6_9_z_10s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed28134 (r : Model) : Yes (asgn r) (seeds 28134) :=
  moveClause r 28134 (sparseMask 0x40d04c505210807090f096609cd0b150b63326532eb32ed32f1330137a337a537c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_9_7_10s r h5)
    (cut3_4_7_9s r h7)
    (cut3_7_z_us r 7 4 h14)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_7_z_up r 3 4)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_3_9_7s r h6)
    (cut4_10_9_us r 3 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_3_z_us r 4 7 h15)
    (cut7_10_z_us r 4 3 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed28135 (r : Model) : Yes (asgn r) (seeds 28135) :=
  moveClause r 28135 (sparseMask 0xcd01bd04c505210807096609cd0b150b63326532eb32ed32f1330137a337a537c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 3 10 9 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_9_7_10s r h5)
    (cut3_4_7_9s r h7)
    (cut3_7_z_us r 7 4 h14)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_7_z_up r 3 4)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_3_9_7s r h6)
    (cut4_10_9_us r 3 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_3_z_us r 4 7 h15)
    (cut7_10_z_us r 4 3 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed28136 (r : Model) : Yes (asgn r) (seeds 28136) :=
  moveClause r 28136 (sparseMask 0x41304d9052105da08b3090f09d00b150b6b327d32ef32f13301385738593875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7512 r) rfl
  let h7 := neg h (eq7511 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_9_8_10s r h5)
    (cut3_4_8_9s r h7)
    (cut3_8_z_us r 8 4 h12)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut10_8_z_up r 3 4)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut4_3_9_8s r h6)
    (cut4_10_9_us r 3 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_8_9_us r 4 h10)
    (cut8_3_z_us r 4 8 h13)
    (cut8_10_z_up r 4 3 h15)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h14)

theorem seed28137 (r : Model) : Yes (asgn r) (seeds 28137) :=
  moveClause r 28137 (sparseMask 0x40d04c5061b07b1090f096609cd0b1532353265337d337f3387339b37a737a937c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 3 10 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_7_us r 3 h12)
    (cut3_9_7_10s r h5)
    (cut3_5_7_9s r h7)
    (cut3_7_z_5s r 7 h13)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut10_7_z_up r 3 5)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut5_3_9_7s r h6)
    (cut5_10_9_us r 3 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_7_9_us r 5 h11)
    (cut7_3_z_us r 5 7 h15)
    (cut7_10_z_us r 5 3 h14)
    (cut7_9_z_10p r 5 h16)
    (cut7_5_z_9s r 5 h10)

theorem seed28138 (r : Model) : Yes (asgn r) (seeds 28138) :=
  moveClause r 28138 (sparseMask 0x41304d9061b06c00865090f09d00b153237327d33833387339b385b385d3875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7514 r) rfl
  let h7 := neg h (eq7513 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_9_8_10s r h5)
    (cut3_5_8_9s r h7)
    (cut3_8_z_5s r 8 h12)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut10_8_z_up r 3 5)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut5_3_9_8s r h6)
    (cut5_10_9_us r 3 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_8_9_us r 5 h10)
    (cut8_3_z_us r 5 8 h13)
    (cut8_10_z_up r 5 3 h15)
    (cut8_9_z_10p r 5)
    (cut8_5_z_9p r 5 h14)

theorem seed28139 (r : Model) : Yes (asgn r) (seeds 28139) :=
  moveClause r 28139 (sparseMask 0x401060906f9090f0b15323b32453247328d334d337733793403341135bb35cd370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq7177 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq6729 r) rfl
  fiveTest r.q 3 10 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h16)
    (cut3_9_5_10s r h6)
    (cut3_6_5_9s r h7)
    (cut3_5_z_6s r 5 h15)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut10_5_z_up r 3 6)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut6_3_9_us r 5 h13)
    (cut6_10_9_us r 3 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut5_3_6_us r 5 h14)
    (cut5_10_6_us r 3 h12)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)

theorem seed28140 (r : Model) : Yes (asgn r) (seeds 28140) :=
  moveClause r 28140 (sparseMask 0x41304d906f907900869090f09d00b15324b327d33ff34033411385f38613875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7516 r) rfl
  let h7 := neg h (eq7515 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h11)
    (cut3_9_8_10s r h5)
    (cut3_6_8_9s r h7)
    (cut3_8_z_6s r 8 h12)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut10_8_z_up r 3 6)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_3_9_8s r h6)
    (cut6_10_9_us r 3 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut8_3_z_us r 6 8 h13)
    (cut8_10_z_up r 6 3 h15)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)

theorem seed28141 (r : Model) : Yes (asgn r) (seeds 28141) :=
  moveClause r 28141 (sparseMask 0x51507c1090f096609a909ca0b150b4132553257328f329132ad32d132eb32ed37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 3 10 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_z_us r 4 3 h14)
    (cut3_9_z_10s r 4 h9)
    (cut3_7_z_9s r 4 h11)
    (cut3_4_z_7s r 4 h13)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_4_z_up r 3 7)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)
    (cut9_7_10_up r 9)
    (cut9_4_10_up r 7)
    (cut7_3_9_us r 4 h10)
    (cut7_10_9_up r 3 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_4_9_us r 7 h6)
    (cut4_3_7_us r 4 h12)
    (cut4_10_7_us r 3 h8)
    (cut4_9_7_10s r h5)
    (cut4_7_z_9s r 7 h7)

theorem seed28142 (r : Model) : Yes (asgn r) (seeds 28142) :=
  moveClause r 28142 (sparseMask 0x401060f07c1090f096609ca0b15323b3259325b3291335f337d337f35bd35cd37fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq7178 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 3 10 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h14)
    (cut3_9_5_10s r h6)
    (cut3_7_5_9s r h7)
    (cut3_5_z_7s r 5 h13)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_5_z_up r 3 7)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_7_10_up r 9)
    (cut9_5_10_up r 7)
    (cut7_3_9_us r 5 h11)
    (cut7_10_9_up r 3 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_5_9_us r 7 h8)
    (cut5_3_7_us r 5 h12)
    (cut5_10_7_us r 3 h10)
    (cut5_9_7_10s r h5)
    (cut5_7_z_9s r 7 h9)

theorem seed28143 (r : Model) : Yes (asgn r) (seeds 28143) :=
  moveClause r 28143 (sparseMask 0x41304c404d907c1084a086d08ee090f096609ca09d00b153261327d38633875) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7517 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq622 r) rfl
  let h10 := pos h (eq611 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 10 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_8_us r 3 h7)
    (cut3_9_8_10s r h5)
    (cut3_7_8_9s r h6)
    (cut3_8_z_7s r 8 h8)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut10_8_z_up r 3 7)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut7_3_9_8p r h10)
    (cut7_10_9_up r 3 h14)
    (cut7_9_z_10p r 9 h13)
    (cut7_8_9_up r 7 h12)
    (cut8_3_z_us r 7 8 h9)
    (cut8_10_z_up r 7 3 h15)
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h11)

theorem seed28144 (r : Model) : Yes (asgn r) (seeds 28144) :=
  moveClause r 28144 (sparseMask 0x40104d8061506c00873090f0b15323b326f32713373338335bf35cd389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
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
  fiveTest r.q 3 10 9 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_9_5_10s r h6)
    (cut3_8_5_9s r h7)
    (cut3_5_z_8s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_5_z_up r 3 8)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut8_3_9_up r 5 h13)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h14)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h9)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)

theorem seed28145 (r : Model) : Yes (asgn r) (seeds 28145) :=
  moveClause r 28145 (sparseMask 0xc501bd04d8061506c008730b15323b326f32713373338335bf35cd389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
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
  fiveTestAlt r.q 3 10 9 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_5_us r 3 h12)
    (cut3_9_5_10s r h6)
    (cut3_8_5_9s r h7)
    (cut3_5_z_8s r 5 h11)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_5_z_up r 3 8)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut8_3_9_up r 5 h13)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h14)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h9)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)

theorem seed28146 (r : Model) : Yes (asgn r) (seeds 28146) :=
  moveClause r 28146 (sparseMask 0xcd01bd04d807bb084a087308ee09cc0b1532653277327937af37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 3 10 9 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_10_7_us r 3 h9)
    (cut3_9_7_10s r h5)
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h8)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut10_7_z_up r 3 8)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut8_3_9_up r 7 h10)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h11)
    (cut7_3_8_us r 7 h7)
    (cut7_10_8_up r 3 h13)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h12)

theorem seed28147 (r : Model) : Yes (asgn r) (seeds 28147) :=
  moveClause r 28147 (sparseMask 0x8b01030145016d038f03a705b106250655069b0703075b076f09d10b4d0bc73071307730bb30bd30e532b932bb35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 5 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_6_us r 4 h8)
    (cut4_2_6_5s r h5)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h15)
    (cut5_4_z_6s r 4 h7)
    (cut5_2_z_us r 4 5 h22)
    (cut5_0_z_us r 4 2 h24)
    (cut5_6_z_us r 4 0 h14)
    (cut2_4_5_6s r h6)
    (cut2_5_z_us r 5 4 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_6_5_us r 0 h9)
    (cut0_4_z_6s r 2 h11)
    (cut0_5_z_us r 2 4 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_6_z_us r 2 0 h16)
    (cut6_4_z_us r 0 6 h20)
    (cut6_5_z_us r 0 4 h17)
    (cut6_2_z_us r 0 5 h21)
    (cut6_0_z_us r 0 2 h23)

theorem seed28148 (r : Model) : Yes (asgn r) (seeds 28148) :=
  moveClause r 28148 (sparseMask 0x8b01070145018f038f03bd05c70625065506af07cb081b082d09d10b4d0c0b3071307730bf30c130ef32c532c735573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 5 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_7_us r 4 h8)
    (cut4_2_7_5s r h5)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut5_4_z_7s r 4 h7)
    (cut5_2_z_us r 4 5 h22)
    (cut5_0_z_us r 4 2 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut2_4_5_7s r h6)
    (cut2_5_z_us r 5 4 h18)
    (cut2_0_5_us r 2 h12)
    (cut2_7_5_us r 0 h9)
    (cut0_4_z_7s r 2 h11)
    (cut0_5_z_us r 2 4 h19)
    (cut0_2_z_5s r 2 h13)
    (cut0_7_z_us r 2 0 h16)
    (cut7_4_z_us r 0 7 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut7_2_z_us r 0 5 h21)
    (cut7_0_z_us r 0 2 h23)

theorem seed28149 (r : Model) : Yes (asgn r) (seeds 28149) :=
  moveClause r 28149 (sparseMask 0x8b010f028102d4038f03e205ec063d065506d00921094b09570a490a5f0b4d310331cf31d3322b322d32e332e535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6814 r) rfl
  let h8 := neg h (eq6813 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 5 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_9_us r 4 h8)
    (cut4_2_9_5s r h5)
    (cut4_1_9_us r 2 h11)
    (cut4_9_z_us r 9 1 h15)
    (cut5_4_z_9s r 4 h7)
    (cut5_2_z_us r 4 5 h19)
    (cut5_1_z_us r 4 2 h20)
    (cut5_9_z_us r 4 1 h14)
    (cut2_4_5_9s r h6)
    (cut2_5_z_us r 5 4 h17)
    (cut2_1_5_us r 2 h9)
    (cut2_9_5_us r 1 h13)
    (cut1_4_z_9s r 2 h12)
    (cut1_5_z_us r 2 4 h18)
    (cut1_2_z_5s r 2 h10)
    (cut1_9_z_us r 2 1 h16)
    (cut9_4_z_up r 1 9 h23)
    (cut9_5_z_up r 1 4 h24)
    (cut9_2_z_up r 1 5 h22)
    (cut9_1_z_up r 1 2 h21)

theorem seed28150 (r : Model) : Yes (asgn r) (seeds 28150) :=
  moveClause r 28150 (sparseMask 0x8b01130281038f063d0655099109b509bf0a4d0a5f0b4d310d32033207322b322d32f332f535873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6822 r) rfl
  let h8 := neg h (eq6821 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 5 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_10_us r 4 h8)
    (cut4_2_10_5s r h5)
    (cut4_1_10_us r 2 h11)
    (cut4_10_z_us r 10 1 h15)
    (cut5_4_z_10s r 4 h7)
    (cut5_2_z_us r 4 5 h19)
    (cut5_1_z_us r 4 2 h20)
    (cut5_10_z_us r 4 1 h14)
    (cut2_4_5_10s r h6)
    (cut2_5_z_us r 5 4 h17)
    (cut2_1_5_us r 2 h9)
    (cut2_10_5_us r 1 h13)
    (cut1_4_z_10s r 2 h12)
    (cut1_5_z_us r 2 4 h18)
    (cut1_2_z_5s r 2 h10)
    (cut1_10_z_us r 2 1 h16)
    (cut10_4_z_up r 1 10)
    (cut10_5_z_up r 1 4)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)

theorem seed28151 (r : Model) : Yes (asgn r) (seeds 28151) :=
  moveClause r 28151 (sparseMask 0x8b0107038f03d105db065506c107bb084b08d508ef0aa90b4d30f931b532c532c732cd32db32dd3369336b35573559356d) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7138 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6799 r) rfl
  let h14 := neg h (eq6798 r) rfl
  let h15 := neg h (eq6662 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAlt r.q 4 5 2 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_5_7_us r 4 h14)
    (cut4_2_7_5s r h6)
    (cut4_8_7_us r 2 h12)
    (cut4_7_z_8s r 7 h11)
    (cut5_4_z_7s r 4 h13)
    (cut5_2_z_us r 4 5 h24)
    (cut5_8_z_us r 4 2 h18)
    (cut5_7_z_8s r 4 h9)
    (cut2_4_5_7s r h7)
    (cut2_5_z_us r 5 4 h21)
    (cut2_8_5_us r 2 h16)
    (cut2_7_5_8s r h5)
    (cut8_4_z_us r 2 7 h22)
    (cut8_5_z_us r 2 4 h20)
    (cut8_2_z_us r 2 5 h23)
    (cut8_7_z_us r 2 8 h19)
    (cut7_4_8_us r 7 h10)
    (cut7_5_8_us r 4 h8)
    (cut7_2_8_us r 5 h15)
    (cut7_8_z_us r 8 2 h17)

theorem seed28152 (r : Model) : Yes (asgn r) (seeds 28152) :=
  moveClause r 28152 (sparseMask 0x8b0113038f03d105d8065506c108d5097d09d00aa90b4d30f932e132f332f532ff3373357135873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 5 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_10_us r 4 h11)
    (cut4_2_10_5s r h5)
    (cut4_8_10_us r 2 h9)
    (cut4_10_z_8s r 10 h12)
    (cut5_4_z_10s r 4 h10)
    (cut5_2_z_us r 4 5 h18)
    (cut5_8_z_us r 4 2 h14)
    (cut5_10_z_8s r 4 h8)
    (cut2_4_5_10s r h6)
    (cut2_5_z_us r 5 4 h16)
    (cut2_8_5_us r 2 h13)
    (cut2_10_5_8s r h7)
    (cut8_4_z_10p r 2 h19)
    (cut8_5_z_us r 2 4 h15)
    (cut8_2_z_us r 2 5 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut10_4_z_up r 8 10)
    (cut10_5_z_up r 8 4)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)

theorem seed28153 (r : Model) : Yes (asgn r) (seeds 28153) :=
  moveClause r 28153 (sparseMask 0xc501070145018f049704c505c70625066d06af07cb081b082d09e90b4d0c0b3073307930bf30c1323532c532c7359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 4 5 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_7_us r 4 h8)
    (cut4_3_7_5s r h5)
    (cut4_0_7_us r 3 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut5_4_z_7s r 4 h7)
    (cut5_3_z_us r 4 5 h22)
    (cut5_0_z_us r 4 3 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut3_4_5_7s r h6)
    (cut3_5_z_us r 5 4 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_7_5_us r 0 h9)
    (cut0_4_z_7s r 3 h11)
    (cut0_5_z_us r 3 4 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_4_z_us r 0 7 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut7_3_z_us r 0 5 h21)
    (cut7_0_z_us r 0 3 h23)

theorem seed28154 (r : Model) : Yes (asgn r) (seeds 28154) :=
  moveClause r 28154 (sparseMask 0xc5010f014501c0049704ea05ec0625066d06d00913094b095709e90b4d0c8d3073307930c730c9323932e332e535b735b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7176 r) rfl
  let h6 := neg h (eq7175 r) rfl
  let h7 := neg h (eq6814 r) rfl
  let h8 := neg h (eq6813 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 5 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_9_us r 4 h8)
    (cut4_3_9_5s r h5)
    (cut4_0_9_us r 3 h10)
    (cut4_9_z_us r 9 0 h15)
    (cut5_4_z_9s r 4 h7)
    (cut5_3_z_us r 4 5 h19)
    (cut5_0_z_us r 4 3 h20)
    (cut5_9_z_us r 4 0 h14)
    (cut3_4_5_9s r h6)
    (cut3_5_z_us r 5 4 h17)
    (cut3_0_5_us r 3 h12)
    (cut3_9_5_us r 0 h9)
    (cut0_4_z_9s r 3 h11)
    (cut0_5_z_us r 3 4 h18)
    (cut0_3_z_5s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_4_z_up r 0 9 h23)
    (cut9_5_z_up r 0 4 h24)
    (cut9_3_z_up r 0 5 h22)
    (cut9_0_z_up r 0 3 h21)

theorem seed28155 (r : Model) : Yes (asgn r) (seeds 28155) :=
  moveClause r 28155 (sparseMask 0x52105ec06af06d006ed0781079e07b1082d083d0856090109690b4d32c132e332e532ed33493351335333e335e937d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7200 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6814 r) rfl
  let h14 := neg h (eq6813 r) rfl
  let h15 := neg h (eq6796 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 4 5 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_9_us r 4 h14)
    (cut4_7_9_5s r h7)
    (cut4_6_9_7s r h6)
    (cut4_9_z_6s r 9 h15)
    (cut5_4_z_9s r 4 h13)
    (cut5_7_z_us r 4 5 h18)
    (cut5_6_z_7s r 4 h10)
    (cut5_9_z_6s r 4 h11)
    (cut7_4_z_9s r 5 h12)
    (cut7_5_z_us r 5 4 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut6_4_7_9s r h5)
    (cut6_5_7_us r 4 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut6_9_7_us r 6 h8)
    (cut9_4_z_up r 6 9 h21)
    (cut9_5_z_up r 6 4 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut9_6_z_up r 6 7 h23)

theorem seed28156 (r : Model) : Yes (asgn r) (seeds 28156) :=
  moveClause r 28156 (sparseMask 0x51505c705db06af06c106f3079107b5084b086508d508e308ef0b4d32bd32c532c733413363336533eb33ed35d937c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6799 r) rfl
  let h14 := neg h (eq6798 r) rfl
  let h15 := neg h (eq6794 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq741 r) rfl
  fiveTest r.q 4 5 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_7_us r 4 h14)
    (cut4_8_7_5s r h7)
    (cut4_6_7_8s r h6)
    (cut4_7_z_6s r 7 h15)
    (cut5_4_z_7s r 4 h13)
    (cut5_8_z_us r 4 5 h18)
    (cut5_6_z_8s r 4 h11)
    (cut5_7_z_6s r 4 h12)
    (cut8_4_z_us r 5 7 h23)
    (cut8_5_z_us r 5 4 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut8_7_z_us r 5 6 h19)
    (cut6_4_8_7s r h5)
    (cut6_5_8_us r 4 h10)
    (cut6_8_z_us r 8 5 h17)
    (cut6_7_8_us r 6 h9)
    (cut7_4_z_us r 6 7 h24)
    (cut7_5_z_us r 6 4 h22)
    (cut7_8_z_us r 6 5 h16)
    (cut7_6_z_8s r 6 h8)

theorem seed28157 (r : Model) : Yes (asgn r) (seeds 28157) :=
  moveClause r 28157 (sparseMask 0x51b05db05ec06c106d006f90790079e086908f608fd09570961096e0b4d32bf32d332d533453377337933ff35e3387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7197 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6806 r) rfl
  let h13 := neg h (eq6805 r) rfl
  let h14 := neg h (eq6795 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 5 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_8_us r 4 h13)
    (cut4_9_8_5s r h7)
    (cut4_6_8_9s r h6)
    (cut4_8_z_6s r 8 h14)
    (cut5_4_z_8s r 4 h12)
    (cut5_9_z_us r 4 5 h16)
    (cut5_6_z_9s r 4 h10)
    (cut5_8_z_6s r 4 h11)
    (cut9_4_z_up r 5 8 h19)
    (cut9_5_z_up r 5 4 h20)
    (cut9_6_z_up r 5 9 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut6_4_9_8s r h5)
    (cut6_5_9_us r 4 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_8_9_us r 6 h8)
    (cut8_4_z_us r 6 8 h18)
    (cut8_5_z_us r 6 4 h17)
    (cut8_9_z_up r 6 5 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed28158 (r : Model) : Yes (asgn r) (seeds 28158) :=
  moveClause r 28158 (sparseMask 0x52105ec06d006ff0901097109bf09c70b4d32c132e332e53349338b338d341135ed38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6796 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 4 5 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_5_9_us r 4 h13)
    (cut4_10_9_5s r h7)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h14)
    (cut5_4_z_9s r 4 h12)
    (cut5_10_z_us r 4 5 h16)
    (cut5_6_z_10s r 4 h10)
    (cut5_9_z_6s r 4 h11)
    (cut10_4_z_up r 5 9)
    (cut10_5_z_up r 5 4)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut6_4_10_9s r h5)
    (cut6_5_10_us r 4 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_9_10_us r 6 h8)
    (cut9_4_z_up r 6 9 h17)
    (cut9_5_z_up r 6 4 h18)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)

theorem seed28159 (r : Model) : Yes (asgn r) (seeds 28159) :=
  moveClause r 28159 (sparseMask 0x50f06ed07c7097109bf09cd0b4d32b932bb32c932cb32fd335133533391339333e73407340935d536f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7190 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6826 r) rfl
  let h15 := neg h (eq6801 r) rfl
  let h16 := neg h (eq6800 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1249 r) rfl
  fiveTest r.q 4 5 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_5_6_us r 4 h18)
    (cut4_10_6_5s r h6)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h16)
    (cut5_4_z_6s r 4 h17)
    (cut5_10_z_us r 4 5 h20)
    (cut5_7_z_10s r 4 h11)
    (cut5_6_z_7s r 4 h13)
    (cut10_4_z_up r 5 6)
    (cut10_5_z_up r 5 4)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut7_4_10_us r 6 h14)
    (cut7_5_10_us r 4 h10)
    (cut7_10_z_us r 10 5 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_4_7_us r 6 h15)
    (cut6_5_7_us r 4 h12)
    (cut6_10_7_us r 5 h9)
    (cut6_7_z_10s r 7 h8)

end ElevenFiveSAT
