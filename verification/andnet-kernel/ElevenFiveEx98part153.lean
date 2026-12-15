import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24487 (r : Model) : Yes (asgn r) (seeds 24487) :=
  moveClause r 24487 (sparseMask 0x1f009301aa01c003bd03d103e207f3084b085608ef08f609090968096e0aa90c0b3177317b318331b731b9341734193767) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6968 r) rfl
  let h7 := neg h (eq6967 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 7 2 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_2_9_7s r h7)
    (cut0_8_9_us r 2 h9)
    (cut0_9_z_8s r 9 h8)
    (cut7_0_z_9s r 0 h10)
    (cut7_2_z_us r 0 7 h17)
    (cut7_8_z_us r 0 2 h13)
    (cut7_9_z_8p r 0 h23)
    (cut2_0_7_9s r h6)
    (cut2_7_z_us r 7 0 h15)
    (cut2_8_7_us r 2 h12)
    (cut2_9_7_8s r h5)
    (cut8_0_z_9p r 2 h18)
    (cut8_7_z_us r 2 0 h14)
    (cut8_2_z_us r 2 7 h16)
    (cut8_9_z_up r 2 8 h24)
    (cut9_0_z_up r 8 9 h19)
    (cut9_7_z_up r 8 0 h21)
    (cut9_2_z_up r 8 7 h20)
    (cut9_8_z_up r 8 2 h22)

theorem seed24489 (r : Model) : Yes (asgn r) (seeds 24489) :=
  moveClause r 24489 (sparseMask 0x25009301a603bd03d107f3084b08ef097d09cc09d00aa90c0b31773185318d31bf31c1341b341d3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 7 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_2_10_7s r h7)
    (cut0_8_10_us r 2 h9)
    (cut0_10_z_8s r 10 h8)
    (cut7_0_z_10s r 0 h10)
    (cut7_2_z_us r 0 7 h17)
    (cut7_8_z_us r 0 2 h13)
    (cut7_10_z_8p r 0 h19)
    (cut2_0_7_10s r h6)
    (cut2_7_z_us r 7 0 h15)
    (cut2_8_7_us r 2 h12)
    (cut2_10_7_8s r h5)
    (cut8_0_z_10p r 2 h18)
    (cut8_7_z_us r 2 0 h14)
    (cut8_2_z_us r 2 7 h16)
    (cut8_10_z_up r 2 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_2_z_up r 8 7)
    (cut10_8_z_up r 8 2)

theorem seed24500 (r : Model) : Yes (asgn r) (seeds 24500) :=
  moveClause r 24500 (sparseMask 0x25009303bd03e207f308560969098109ca0aaf0c0b31813185318d31f331f5341b341d377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 7 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_2_10_7s r h7)
    (cut0_9_10_us r 2 h9)
    (cut0_10_z_9s r 10 h8)
    (cut7_0_z_10s r 0 h10)
    (cut7_2_z_us r 0 7 h15)
    (cut7_9_z_us r 0 2 h13)
    (cut7_10_z_9p r 0 h18)
    (cut2_0_7_10s r h6)
    (cut2_7_z_us r 7 0 h14)
    (cut2_9_7_us r 2 h12)
    (cut2_10_7_9s r h5)
    (cut9_0_z_10p r 2)
    (cut9_7_z_up r 2 0 h17)
    (cut9_2_z_up r 2 7 h16)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_7_z_up r 9 0)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)

theorem seed24505 (r : Model) : Yes (asgn r) (seeds 24505) :=
  moveClause r 24505 (sparseMask 0x18f02ff03bd052707cb07f3098509b509cd09fd0ab30c0b3089308f30cb30cd318b32fb32fd37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 2 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_2_z_7s r 4 h13)
    (cut0_10_z_us r 4 2 h16)
    (cut0_4_z_10s r 4 h11)
    (cut7_0_z_us r 0 4 h20)
    (cut7_2_z_us r 0 7 h19)
    (cut7_10_z_us r 0 2 h14)
    (cut7_4_z_10s r 0 h7)
    (cut2_0_7_us r 4 h12)
    (cut2_7_z_us r 7 0 h17)
    (cut2_10_7_us r 2 h9)
    (cut2_4_7_10s r h6)
    (cut10_0_z_up r 2 4)
    (cut10_7_z_up r 2 0)
    (cut10_2_z_up r 2 7)
    (cut10_4_z_up r 2 10)
    (cut4_0_10_us r 4 h10)
    (cut4_7_10_us r 0 h8)
    (cut4_2_10_7s r h5)
    (cut4_10_z_us r 10 2 h15)

theorem seed24510 (r : Model) : Yes (asgn r) (seeds 24510) :=
  moveClause r 24510 (sparseMask 0x3d018f02ff03bd06ff07f309c709cd0ab30c0b312b31473149314f318b339d339f34073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6907 r) rfl
  let h10 := neg h (eq6906 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 2 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_2_6_7s r h10)
    (cut0_10_6_us r 2 h13)
    (cut0_6_z_10s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_2_z_us r 0 7 h19)
    (cut7_10_z_us r 0 2 h16)
    (cut7_6_z_10s r 0 h7)
    (cut2_0_7_6s r h9)
    (cut2_7_z_us r 7 0 h18)
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut10_0_z_up r 2 6)
    (cut10_7_z_up r 2 0)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut6_0_10_us r 6 h12)
    (cut6_7_10_us r 0 h8)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h17)

theorem seed24513 (r : Model) : Yes (asgn r) (seeds 24513) :=
  moveClause r 24513 (sparseMask 0x5b02ff03bd07f3090f096609cd0ab30c0b317b3183318b31f331f5341734193791) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6968 r) rfl
  let h7 := neg h (eq6967 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 2 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_2_9_7s r h7)
    (cut0_10_9_us r 2 h8)
    (cut0_9_z_10s r 9 h9)
    (cut7_0_z_9s r 0 h11)
    (cut7_2_z_us r 0 7 h15)
    (cut7_10_z_us r 0 2 h13)
    (cut7_9_z_10p r 0 h16)
    (cut2_0_7_9s r h6)
    (cut2_7_z_us r 7 0 h14)
    (cut2_10_7_us r 2 h10)
    (cut2_9_7_10s r h5)
    (cut10_0_z_up r 2 9)
    (cut10_7_z_up r 2 0)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)

theorem seed24514 (r : Model) : Yes (asgn r) (seeds 24514) :=
  moveClause r 24514 (sparseMask 0x2500cd02af04c507df08070985099109cd0a4d0ac30c0b30ab30b1315131553185318d326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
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
  fiveTestAlt r.q 0 7 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_3_10_7s r h6)
    (cut0_1_10_us r 3 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut7_0_z_10s r 0 h8)
    (cut7_3_z_us r 0 7 h19)
    (cut7_1_z_us r 0 3 h20)
    (cut7_10_z_us r 0 1 h14)
    (cut3_0_7_10s r h5)
    (cut3_7_z_us r 7 0 h17)
    (cut3_1_7_us r 3 h10)
    (cut3_10_7_us r 1 h7)
    (cut1_0_z_10s r 3 h12)
    (cut1_7_z_us r 3 0 h18)
    (cut1_3_z_7s r 3 h11)
    (cut1_10_z_us r 3 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)

theorem seed24515 (r : Model) : Yes (asgn r) (seeds 24515) :=
  moveClause r 24515 (sparseMask 0x1f00cd01c003bd03e204c504ea07f3080708560913092f09690aaf0ad10c0b30a130a731533157317b3183326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_3_9_7s r h6)
    (cut0_2_9_us r 3 h13)
    (cut0_9_z_us r 9 2 h16)
    (cut7_0_z_9s r 0 h8)
    (cut7_3_z_us r 0 7 h19)
    (cut7_2_z_us r 0 3 h20)
    (cut7_9_z_us r 0 2 h14)
    (cut3_0_7_9s r h5)
    (cut3_7_z_us r 7 0 h17)
    (cut3_2_7_us r 3 h10)
    (cut3_9_7_us r 2 h7)
    (cut2_0_z_9s r 3 h12)
    (cut2_7_z_us r 3 0 h18)
    (cut2_3_z_7s r 3 h11)
    (cut2_9_z_us r 3 2 h15)
    (cut9_0_z_up r 2 9 h21)
    (cut9_7_z_up r 2 0 h24)
    (cut9_3_z_up r 2 7 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed24516 (r : Model) : Yes (asgn r) (seeds 24516) :=
  moveClause r 24516 (sparseMask 0x2500cd03bd04c507f308070985099d09cd0ab30ad10c0b30ad30b3315331573185318d326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 0 7 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_3_10_7s r h6)
    (cut0_2_10_us r 3 h13)
    (cut0_10_z_us r 10 2 h16)
    (cut7_0_z_10s r 0 h8)
    (cut7_3_z_us r 0 7 h19)
    (cut7_2_z_us r 0 3 h20)
    (cut7_10_z_us r 0 2 h14)
    (cut3_0_7_10s r h5)
    (cut3_7_z_us r 7 0 h17)
    (cut3_2_7_us r 3 h10)
    (cut3_10_7_us r 2 h7)
    (cut2_0_z_10s r 3 h12)
    (cut2_7_z_us r 3 0 h18)
    (cut2_3_z_7s r 3 h11)
    (cut2_10_z_us r 3 2 h15)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)

theorem seed24517 (r : Model) : Yes (asgn r) (seeds 24517) :=
  moveClause r 24517 (sparseMask 0x690117018f0201026702af040d04c5052b054705c707cb07df0807081b0a4f0adf0b250c0b308b30913151315532553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6614 r) rfl
  let h8 := neg h (eq6612 r) rfl
  let h9 := neg h (eq6516 r) rfl
  let h10 := neg h (eq6513 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 3 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h14)
    (cut0_3_z_7s r 1 h10)
    (cut0_4_z_us r 1 3 h17)
    (cut0_1_z_us r 1 4 h21)
    (cut7_0_z_us r 0 1 h22)
    (cut7_3_z_us r 0 7 h18)
    (cut7_4_z_us r 0 3 h15)
    (cut7_1_z_us r 0 4 h19)
    (cut3_0_7_us r 1 h9)
    (cut3_7_z_us r 7 0 h12)
    (cut3_4_7_us r 3 h6)
    (cut3_1_7_us r 4 h7)
    (cut4_0_z_us r 3 1 h23)
    (cut4_7_z_us r 3 0 h11)
    (cut4_3_z_7s r 3 h5)
    (cut4_1_z_us r 3 4 h20)
    (cut1_0_z_us r 4 1 h24)
    (cut1_7_z_us r 4 0 h13)
    (cut1_3_z_7s r 4 h8)
    (cut1_4_z_us r 4 3 h16)

theorem seed24518 (r : Model) : Yes (asgn r) (seeds 24518) :=
  moveClause r 24518 (sparseMask 0xa30117018f0315037503bd040d04c5052b056305c707cb07f30807081b09d10adf0b330c0b308b30913153315732553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6615 r) rfl
  let h8 := neg h (eq6613 r) rfl
  let h9 := neg h (eq6516 r) rfl
  let h10 := neg h (eq6513 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h14)
    (cut0_3_z_7s r 2 h10)
    (cut0_4_z_us r 2 3 h17)
    (cut0_2_z_us r 2 4 h21)
    (cut7_0_z_us r 0 2 h22)
    (cut7_3_z_us r 0 7 h18)
    (cut7_4_z_us r 0 3 h15)
    (cut7_2_z_us r 0 4 h19)
    (cut3_0_7_us r 2 h9)
    (cut3_7_z_us r 7 0 h12)
    (cut3_4_7_us r 3 h6)
    (cut3_2_7_us r 4 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_7_z_us r 3 0 h11)
    (cut4_3_z_7s r 3 h5)
    (cut4_2_z_us r 3 4 h20)
    (cut2_0_z_us r 4 2 h24)
    (cut2_7_z_us r 4 0 h13)
    (cut2_3_z_7s r 4 h8)
    (cut2_4_z_us r 4 3 h16)

theorem seed24519 (r : Model) : Yes (asgn r) (seeds 24519) :=
  moveClause r 24519 (sparseMask 0x330145018f040d04c5059905c70625068506af0807081b082d0adf0b4d0c0b30b730b930eb325532573259325b331b331d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6842 r) rfl
  let h6 := neg h (eq6841 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 3 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h11)
    (cut0_3_5_7s r h6)
    (cut0_4_5_us r 3 h13)
    (cut0_5_z_us r 5 4 h19)
    (cut7_0_z_us r 0 5 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_4_z_us r 0 3 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut3_0_7_5s r h5)
    (cut3_7_z_us r 7 0 h16)
    (cut3_4_7_us r 3 h10)
    (cut3_5_7_us r 4 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_7_z_us r 3 0 h15)
    (cut4_3_z_7s r 3 h9)
    (cut4_5_z_us r 3 4 h18)
    (cut5_0_z_us r 4 5 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut5_3_z_7s r 4 h7)
    (cut5_4_z_us r 4 3 h21)

theorem seed24520 (r : Model) : Yes (asgn r) (seeds 24520) :=
  moveClause r 24520 (sparseMask 0x3d016d018f040d04c505b105c70703075b07810807081b083d0adf0b590c0b30bb30bd312b32553257325d325f33ad33af) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6915 r) rfl
  let h6 := neg h (eq6914 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 3 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h11)
    (cut0_3_6_7s r h6)
    (cut0_4_6_us r 3 h13)
    (cut0_6_z_us r 6 4 h19)
    (cut7_0_z_us r 0 6 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_4_z_us r 0 3 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut3_0_7_6s r h5)
    (cut3_7_z_us r 7 0 h16)
    (cut3_4_7_us r 3 h10)
    (cut3_6_7_us r 4 h8)
    (cut4_0_z_6s r 3 h12)
    (cut4_7_z_us r 3 0 h15)
    (cut4_3_z_7s r 3 h9)
    (cut4_6_z_us r 3 4 h18)
    (cut6_0_z_us r 4 6 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut6_3_z_7s r 4 h7)
    (cut6_4_z_us r 4 3 h21)

theorem seed24521 (r : Model) : Yes (asgn r) (seeds 24521) :=
  moveClause r 24521 (sparseMask 0x5101ab040d04c504d905c705db0807081b084b087d08c508ef0adf0b6b0c0b30c330c531713179325532573261341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_3_8_7s r h6)
    (cut0_4_8_us r 3 h13)
    (cut0_8_z_us r 8 4 h16)
    (cut7_0_z_8s r 0 h10)
    (cut7_3_z_us r 0 7 h23)
    (cut7_4_z_us r 0 3 h21)
    (cut7_8_z_us r 0 4 h14)
    (cut3_0_7_8s r h5)
    (cut3_7_z_us r 7 0 h19)
    (cut3_4_7_us r 3 h9)
    (cut3_8_7_us r 4 h7)
    (cut4_0_z_8s r 3 h12)
    (cut4_7_z_us r 3 0 h18)
    (cut4_3_z_7s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_0_z_us r 4 8 h24)
    (cut8_7_z_us r 4 0 h17)
    (cut8_3_z_us r 4 7 h22)
    (cut8_4_z_us r 4 3 h20)

theorem seed24522 (r : Model) : Yes (asgn r) (seeds 24522) :=
  moveClause r 24522 (sparseMask 0x5b01c0040d04c504ea05c705ec0807081b08560913094b09690adf0b710c0b30c730c9317b318332553257326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_3_9_7s r h6)
    (cut0_4_9_us r 3 h13)
    (cut0_9_z_us r 9 4 h16)
    (cut7_0_z_9s r 0 h10)
    (cut7_3_z_us r 0 7 h20)
    (cut7_4_z_us r 0 3 h19)
    (cut7_9_z_us r 0 4 h14)
    (cut3_0_7_9s r h5)
    (cut3_7_z_us r 7 0 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_9_7_us r 4 h7)
    (cut4_0_z_9s r 3 h12)
    (cut4_7_z_us r 3 0 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_0_z_up r 4 9 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed24523 (r : Model) : Yes (asgn r) (seeds 24523) :=
  moveClause r 24523 (sparseMask 0x2500cd04c505c70807081b098509b509cd0adf0b750c0b30cb30cd3185318d32553257326534273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 0 7 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_3_10_7s r h6)
    (cut0_4_10_us r 3 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut7_0_z_10s r 0 h10)
    (cut7_3_z_us r 0 7 h20)
    (cut7_4_z_us r 0 3 h19)
    (cut7_10_z_us r 0 4 h14)
    (cut3_0_7_10s r h5)
    (cut3_7_z_us r 7 0 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_10_7_us r 4 h7)
    (cut4_0_z_10s r 3 h12)
    (cut4_7_z_us r 3 0 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_7_z_up r 4 0)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)

theorem seed24524 (r : Model) : Yes (asgn r) (seeds 24524) :=
  moveClause r 24524 (sparseMask 0x145018f02f3038f03bd040d04c50625065506af07cb0807082d09d10aed0c0b30713077308b309130ef3259325b35533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6745 r) rfl
  let h8 := neg h (eq6744 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6513 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h16)
    (cut0_3_z_7s r 2 h11)
    (cut0_5_z_us r 2 3 h19)
    (cut0_2_z_5s r 2 h13)
    (cut7_0_z_us r 0 2 h23)
    (cut7_3_z_us r 0 7 h20)
    (cut7_5_z_us r 0 3 h17)
    (cut7_2_z_us r 0 5 h21)
    (cut3_0_7_us r 2 h10)
    (cut3_7_z_us r 7 0 h15)
    (cut3_5_7_us r 3 h8)
    (cut3_2_7_5s r h5)
    (cut5_0_z_us r 3 2 h24)
    (cut5_7_z_us r 3 0 h14)
    (cut5_3_z_7s r 3 h7)
    (cut5_2_z_us r 3 5 h22)
    (cut2_0_5_us r 2 h12)
    (cut2_7_5_us r 0 h9)
    (cut2_3_5_7s r h6)
    (cut2_5_z_us r 5 3 h18)

theorem seed24525 (r : Model) : Yes (asgn r) (seeds 24525) :=
  moveClause r 24525 (sparseMask 0x145018f040d04c50509059905c70625068506af07cb0807082d09fd0aed0c0b308b309130b730b93259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq646 r) rfl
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
  fiveTest r.q 0 7 3 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_3_z_7s r 4 h13)
    (cut0_5_z_us r 4 3 h19)
    (cut0_4_z_5s r 4 h11)
    (cut7_0_z_us r 0 4 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_5_z_us r 0 3 h17)
    (cut7_4_z_us r 0 5 h20)
    (cut3_0_7_us r 4 h12)
    (cut3_7_z_us r 7 0 h15)
    (cut3_5_7_us r 3 h9)
    (cut3_4_7_5s r h6)
    (cut5_0_z_us r 3 4 h24)
    (cut5_7_z_us r 3 0 h14)
    (cut5_3_z_7s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut4_0_5_us r 4 h10)
    (cut4_7_5_us r 0 h7)
    (cut4_3_5_7s r h5)
    (cut4_5_z_us r 5 3 h18)

theorem seed24526 (r : Model) : Yes (asgn r) (seeds 24526) :=
  moveClause r 24526 (sparseMask 0x3d016d018f040d04c5069b06af06e7076f07810807082d083d0aed0c0b30df30e130e7312b3259325b325f33ad33af35a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6915 r) rfl
  let h7 := neg h (eq6914 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h11)
    (cut0_3_6_7s r h7)
    (cut0_5_6_us r 3 h14)
    (cut0_6_z_5s r 6 h13)
    (cut7_0_z_us r 0 6 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_5_z_us r 0 3 h20)
    (cut7_6_z_us r 0 5 h18)
    (cut3_0_7_6s r h6)
    (cut3_7_z_us r 7 0 h17)
    (cut3_5_7_us r 3 h10)
    (cut3_6_7_5s r h5)
    (cut5_0_z_6s r 3 h12)
    (cut5_7_z_us r 3 0 h16)
    (cut5_3_z_7s r 3 h9)
    (cut5_6_z_us r 3 5 h19)
    (cut6_0_z_us r 5 6 h24)
    (cut6_7_z_us r 5 0 h15)
    (cut6_3_z_7s r 5 h8)
    (cut6_5_z_us r 5 3 h21)

theorem seed24527 (r : Model) : Yes (asgn r) (seeds 24527) :=
  moveClause r 24527 (sparseMask 0x2500cd04c506af0807082d097109bf09cd0aed0c0b31073109310f3185318d3259325b3427342935a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 0 7 3 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_3_10_7s r h7)
    (cut0_5_10_us r 3 h14)
    (cut0_10_z_5s r 10 h13)
    (cut7_0_z_10s r 0 h10)
    (cut7_3_z_us r 0 7 h20)
    (cut7_5_z_us r 0 3 h19)
    (cut7_10_z_us r 0 5 h15)
    (cut3_0_7_10s r h6)
    (cut3_7_z_us r 7 0 h18)
    (cut3_5_7_us r 3 h9)
    (cut3_10_7_5s r h5)
    (cut5_0_z_10s r 3 h12)
    (cut5_7_z_us r 3 0 h17)
    (cut5_3_z_7s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed24528 (r : Model) : Yes (asgn r) (seeds 24528) :=
  moveClause r 24528 (sparseMask 0x16d018f01e5029902af040d04c507030719078107cb0807083d0a4f0af90c0b307b3081308b3091312d325d325f35fb35fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7210 r) rfl
  let h6 := neg h (eq7209 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6594 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6513 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 3 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h16)
    (cut0_3_z_7s r 1 h11)
    (cut0_6_z_us r 1 3 h19)
    (cut0_1_z_6s r 1 h13)
    (cut7_0_z_us r 0 1 h23)
    (cut7_3_z_us r 0 7 h20)
    (cut7_6_z_us r 0 3 h17)
    (cut7_1_z_us r 0 6 h21)
    (cut3_0_7_us r 1 h10)
    (cut3_7_z_us r 7 0 h15)
    (cut3_6_7_us r 3 h8)
    (cut3_1_7_6s r h5)
    (cut6_0_z_us r 3 1 h24)
    (cut6_7_z_us r 3 0 h14)
    (cut6_3_z_7s r 3 h7)
    (cut6_1_z_us r 3 6 h22)
    (cut1_0_6_us r 1 h12)
    (cut1_7_6_us r 0 h9)
    (cut1_3_6_7s r h6)
    (cut1_6_z_us r 6 3 h18)

theorem seed24529 (r : Model) : Yes (asgn r) (seeds 24529) :=
  moveClause r 24529 (sparseMask 0x16d018f040d04c5050f05b105c70703075b078107cb0807083d09fd0af90c0b308b309130bb30bd325d325f32bd36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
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
  fiveTest r.q 0 7 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_3_z_7s r 4 h13)
    (cut0_6_z_us r 4 3 h19)
    (cut0_4_z_6s r 4 h11)
    (cut7_0_z_us r 0 4 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_6_z_us r 0 3 h17)
    (cut7_4_z_us r 0 6 h20)
    (cut3_0_7_us r 4 h12)
    (cut3_7_z_us r 7 0 h15)
    (cut3_6_7_us r 3 h9)
    (cut3_4_7_6s r h6)
    (cut6_0_z_us r 3 4 h24)
    (cut6_7_z_us r 3 0 h14)
    (cut6_3_z_7s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut4_0_6_us r 4 h10)
    (cut4_7_6_us r 0 h7)
    (cut4_3_6_7s r h5)
    (cut4_6_z_us r 6 3 h18)

theorem seed24530 (r : Model) : Yes (asgn r) (seeds 24530) :=
  moveClause r 24530 (sparseMask 0x33016d018f040d04c50609069b06af076f07810807083d0af90c0b30df30e130e730eb325d325f331b331d3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6842 r) rfl
  let h9 := neg h (eq6841 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 3 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h12)
    (cut0_3_5_7s r h9)
    (cut0_6_5_us r 3 h14)
    (cut0_5_z_6s r 5 h15)
    (cut7_0_z_us r 0 5 h23)
    (cut7_3_z_us r 0 7 h22)
    (cut7_6_z_us r 0 3 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut3_0_7_5s r h8)
    (cut3_7_z_us r 7 0 h17)
    (cut3_6_7_us r 3 h11)
    (cut3_5_7_6s r h6)
    (cut6_0_z_us r 3 5 h24)
    (cut6_7_z_us r 3 0 h16)
    (cut6_3_z_7s r 3 h10)
    (cut6_5_z_us r 3 6 h21)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h7)
    (cut5_3_6_7s r h5)
    (cut5_6_z_us r 6 3 h19)

theorem seed24531 (r : Model) : Yes (asgn r) (seeds 24531) :=
  moveClause r 24531 (sparseMask 0x2500cd04c507810807083d097509c709cd0af90c0b31473149314f3185318d325d325f3427342936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 0 7 3 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_3_10_7s r h7)
    (cut0_6_10_us r 3 h14)
    (cut0_10_z_6s r 10 h13)
    (cut7_0_z_10s r 0 h10)
    (cut7_3_z_us r 0 7 h20)
    (cut7_6_z_us r 0 3 h19)
    (cut7_10_z_us r 0 6 h15)
    (cut3_0_7_10s r h6)
    (cut3_7_z_us r 7 0 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_10_7_6s r h5)
    (cut6_0_z_10s r 3 h12)
    (cut6_7_z_us r 3 0 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_10_z_us r 3 6 h16)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed24539 (r : Model) : Yes (asgn r) (seeds 24539) :=
  moveClause r 24539 (sparseMask 0x1f00cd01aa01c004c504d904ea0807084b085608ef08f609090968096e0b0b0c0b317b318331b731b9326134233425379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6974 r) rfl
  let h7 := neg h (eq6973 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 7 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_3_9_7s r h7)
    (cut0_8_9_us r 3 h10)
    (cut0_9_z_8s r 9 h9)
    (cut7_0_z_9s r 0 h11)
    (cut7_3_z_us r 0 7 h17)
    (cut7_8_z_us r 0 3 h13)
    (cut7_9_z_8p r 0 h23)
    (cut3_0_7_9s r h6)
    (cut3_7_z_us r 7 0 h15)
    (cut3_8_7_us r 3 h8)
    (cut3_9_7_8s r h5)
    (cut8_0_z_9p r 3 h18)
    (cut8_7_z_us r 3 0 h14)
    (cut8_3_z_us r 3 7 h16)
    (cut8_9_z_up r 3 8 h24)
    (cut9_0_z_up r 8 9 h19)
    (cut9_7_z_up r 8 0 h21)
    (cut9_3_z_up r 8 7 h20)
    (cut9_8_z_up r 8 3 h22)

theorem seed24541 (r : Model) : Yes (asgn r) (seeds 24541) :=
  moveClause r 24541 (sparseMask 0x2500cd01a604c504d90807084b08ef097d09cc09d00b0b0c0b3185318d31bf31c132613427342937a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 7 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_3_10_7s r h7)
    (cut0_8_10_us r 3 h10)
    (cut0_10_z_8s r 10 h9)
    (cut7_0_z_10s r 0 h11)
    (cut7_3_z_us r 0 7 h17)
    (cut7_8_z_us r 0 3 h13)
    (cut7_10_z_8p r 0 h19)
    (cut3_0_7_10s r h6)
    (cut3_7_z_us r 7 0 h15)
    (cut3_8_7_us r 3 h8)
    (cut3_10_7_8s r h5)
    (cut8_0_z_10p r 3 h18)
    (cut8_7_z_us r 3 0 h14)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed24544 (r : Model) : Yes (asgn r) (seeds 24544) :=
  moveClause r 24544 (sparseMask 0x18f01c0040d04c504ea052105ec07cb080708560913094b096909fd0b110c0b308b309130c730c9326332eb32ed37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_3_z_7s r 4 h13)
    (cut0_9_z_us r 4 3 h16)
    (cut0_4_z_9s r 4 h11)
    (cut7_0_z_us r 0 4 h20)
    (cut7_3_z_us r 0 7 h19)
    (cut7_9_z_us r 0 3 h14)
    (cut7_4_z_9s r 0 h7)
    (cut3_0_7_us r 4 h12)
    (cut3_7_z_us r 7 0 h17)
    (cut3_9_7_us r 3 h9)
    (cut3_4_7_9s r h6)
    (cut9_0_z_up r 3 4 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut9_3_z_up r 3 7 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut4_0_9_us r 4 h10)
    (cut4_7_9_us r 0 h8)
    (cut4_3_9_7s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed24552 (r : Model) : Yes (asgn r) (seeds 24552) :=
  moveClause r 24552 (sparseMask 0x2500cd04c504ea080708560969098109ca0b110c0b3185318d31f331f532633427342937b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 7 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_3_10_7s r h7)
    (cut0_9_10_us r 3 h10)
    (cut0_10_z_9s r 10 h9)
    (cut7_0_z_10s r 0 h11)
    (cut7_3_z_us r 0 7 h15)
    (cut7_9_z_us r 0 3 h13)
    (cut7_10_z_9p r 0 h18)
    (cut3_0_7_10s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_10_7_9s r h5)
    (cut9_0_z_10p r 3)
    (cut9_7_z_up r 3 0 h17)
    (cut9_3_z_up r 3 7 h16)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_7_z_up r 9 0)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed24557 (r : Model) : Yes (asgn r) (seeds 24557) :=
  moveClause r 24557 (sparseMask 0x33018f040d04c50621080709bf09cd0b150c0b30eb31073109310f3265331b331d3391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6842 r) rfl
  let h10 := neg h (eq6841 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h15)
    (cut0_3_5_7s r h10)
    (cut0_10_5_us r 3 h13)
    (cut0_5_z_10s r 5 h14)
    (cut7_0_z_us r 0 5 h20)
    (cut7_3_z_us r 0 7 h19)
    (cut7_10_z_us r 0 3 h16)
    (cut7_5_z_10s r 0 h7)
    (cut3_0_7_5s r h9)
    (cut3_7_z_us r 7 0 h18)
    (cut3_10_7_us r 3 h11)
    (cut3_5_7_10s r h6)
    (cut10_0_z_up r 3 5)
    (cut10_7_z_up r 3 0)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut5_0_10_us r 5 h12)
    (cut5_7_10_us r 0 h8)
    (cut5_3_10_7s r h5)
    (cut5_10_z_us r 10 3 h17)

theorem seed24560 (r : Model) : Yes (asgn r) (seeds 24560) :=
  moveClause r 24560 (sparseMask 0x3d018f040d04c506ff080709c709cd0b150c0b312b31473149314f326533ad33af3407340937bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6915 r) rfl
  let h10 := neg h (eq6914 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 3 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_3_6_7s r h10)
    (cut0_10_6_us r 3 h13)
    (cut0_6_z_10s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_3_z_us r 0 7 h19)
    (cut7_10_z_us r 0 3 h16)
    (cut7_6_z_10s r 0 h7)
    (cut3_0_7_6s r h9)
    (cut3_7_z_us r 7 0 h18)
    (cut3_10_7_us r 3 h11)
    (cut3_6_7_10s r h6)
    (cut10_0_z_up r 3 6)
    (cut10_7_z_up r 3 0)
    (cut10_3_z_up r 3 7)
    (cut10_6_z_up r 3 10)
    (cut6_0_10_us r 6 h12)
    (cut6_7_10_us r 0 h8)
    (cut6_3_10_7s r h5)
    (cut6_10_z_us r 10 3 h17)

theorem seed24563 (r : Model) : Yes (asgn r) (seeds 24563) :=
  moveClause r 24563 (sparseMask 0x5b040d04c50807090f096609cd0b150c0b317b318331f331f532653423342537c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 7 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_3_9_7s r h7)
    (cut0_10_9_us r 3 h9)
    (cut0_9_z_10s r 9 h10)
    (cut7_0_z_9s r 0 h11)
    (cut7_3_z_us r 0 7 h15)
    (cut7_10_z_us r 0 3 h13)
    (cut7_9_z_10p r 0 h16)
    (cut3_0_7_9s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut3_10_7_us r 3 h8)
    (cut3_9_7_10s r h5)
    (cut10_0_z_up r 3 9)
    (cut10_7_z_up r 3 0)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)

theorem seed24564 (r : Model) : Yes (asgn r) (seeds 24564) :=
  moveClause r 24564 (sparseMask 0x19010701ab03bd03d105c705db07f3081b084b087d08a108ef0aa90b330c0b3095309b315b315f3171317932cd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 7 4 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h9)
    (cut0_4_8_7s r h6)
    (cut0_2_8_us r 4 h13)
    (cut0_8_z_us r 8 2 h16)
    (cut7_0_z_8s r 0 h8)
    (cut7_4_z_us r 0 7 h21)
    (cut7_2_z_us r 0 4 h23)
    (cut7_8_z_us r 0 2 h14)
    (cut4_0_7_8s r h5)
    (cut4_7_z_us r 7 0 h18)
    (cut4_2_7_us r 4 h10)
    (cut4_8_7_us r 2 h7)
    (cut2_0_z_8s r 4 h12)
    (cut2_7_z_us r 4 0 h19)
    (cut2_4_z_7s r 4 h11)
    (cut2_8_z_us r 4 2 h15)
    (cut8_0_z_us r 2 8 h24)
    (cut8_7_z_us r 2 0 h17)
    (cut8_4_z_us r 2 7 h20)
    (cut8_2_z_us r 2 4 h22)

theorem seed24565 (r : Model) : Yes (asgn r) (seeds 24565) :=
  moveClause r 24565 (sparseMask 0x6900dd018f0201024502af0423043f04c5051505c707cb07df0807081b0a4f0ac30b410c0b30bf30c13159315d32553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6618 r) rfl
  let h8 := neg h (eq6616 r) rfl
  let h9 := neg h (eq6540 r) rfl
  let h10 := neg h (eq6539 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h14)
    (cut0_4_z_7s r 1 h10)
    (cut0_3_z_us r 1 4 h18)
    (cut0_1_z_us r 1 3 h21)
    (cut7_0_z_us r 0 1 h22)
    (cut7_4_z_us r 0 7 h15)
    (cut7_3_z_us r 0 4 h16)
    (cut7_1_z_us r 0 3 h19)
    (cut4_0_7_us r 1 h9)
    (cut4_7_z_us r 7 0 h11)
    (cut4_3_7_us r 4 h5)
    (cut4_1_7_us r 3 h7)
    (cut3_0_z_us r 4 1 h23)
    (cut3_7_z_us r 4 0 h12)
    (cut3_4_z_7s r 4 h6)
    (cut3_1_z_us r 4 3 h20)
    (cut1_0_z_us r 3 1 h24)
    (cut1_7_z_us r 3 0 h13)
    (cut1_4_z_7s r 3 h8)
    (cut1_3_z_us r 3 4 h17)

theorem seed24566 (r : Model) : Yes (asgn r) (seeds 24566) :=
  moveClause r 24566 (sparseMask 0xa300dd018f0315035303bd0423045b04c5051505c707cb07f30807081b09d10ad10b410c0b30bf30c1315b315f32553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6619 r) rfl
  let h8 := neg h (eq6617 r) rfl
  let h9 := neg h (eq6540 r) rfl
  let h10 := neg h (eq6539 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 4 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h14)
    (cut0_4_z_7s r 2 h10)
    (cut0_3_z_us r 2 4 h18)
    (cut0_2_z_us r 2 3 h21)
    (cut7_0_z_us r 0 2 h22)
    (cut7_4_z_us r 0 7 h15)
    (cut7_3_z_us r 0 4 h16)
    (cut7_2_z_us r 0 3 h19)
    (cut4_0_7_us r 2 h9)
    (cut4_7_z_us r 7 0 h11)
    (cut4_3_7_us r 4 h5)
    (cut4_2_7_us r 3 h7)
    (cut3_0_z_us r 4 2 h23)
    (cut3_7_z_us r 4 0 h12)
    (cut3_4_z_7s r 4 h6)
    (cut3_2_z_us r 4 3 h20)
    (cut2_0_z_us r 3 2 h24)
    (cut2_7_z_us r 3 0 h13)
    (cut2_4_z_7s r 3 h8)
    (cut2_3_z_us r 3 4 h17)

theorem seed24567 (r : Model) : Yes (asgn r) (seeds 24567) :=
  moveClause r 24567 (sparseMask 0x330145018f049704c5051505c70625066d06af0807081b082d0aed0b410c0b3073307930eb3255325732c532c7332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 4 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h11)
    (cut0_4_5_7s r h6)
    (cut0_3_5_us r 4 h13)
    (cut0_5_z_us r 5 3 h19)
    (cut7_0_z_us r 0 5 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_3_z_us r 0 4 h21)
    (cut7_5_z_us r 0 3 h17)
    (cut4_0_7_5s r h5)
    (cut4_7_z_us r 7 0 h15)
    (cut4_3_7_us r 4 h9)
    (cut4_5_7_us r 3 h8)
    (cut3_0_z_5s r 4 h12)
    (cut3_7_z_us r 4 0 h16)
    (cut3_4_z_7s r 4 h10)
    (cut3_5_z_us r 4 3 h18)
    (cut5_0_z_us r 3 5 h24)
    (cut5_7_z_us r 3 0 h14)
    (cut5_4_z_7s r 3 h7)
    (cut5_3_z_us r 3 4 h22)

theorem seed24568 (r : Model) : Yes (asgn r) (seeds 24568) :=
  moveClause r 24568 (sparseMask 0x3d016d018f04af04c5051505c70703074507810807081b083d0af90b410c0b307f3085312b3255325732c932cb33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 4 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h11)
    (cut0_4_6_7s r h6)
    (cut0_3_6_us r 4 h13)
    (cut0_6_z_us r 6 3 h19)
    (cut7_0_z_us r 0 6 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_3_z_us r 0 4 h21)
    (cut7_6_z_us r 0 3 h17)
    (cut4_0_7_6s r h5)
    (cut4_7_z_us r 7 0 h15)
    (cut4_3_7_us r 4 h9)
    (cut4_6_7_us r 3 h8)
    (cut3_0_z_6s r 4 h12)
    (cut3_7_z_us r 4 0 h16)
    (cut3_4_z_7s r 4 h10)
    (cut3_6_z_us r 4 3 h18)
    (cut6_0_z_us r 3 6 h24)
    (cut6_7_z_us r 3 0 h14)
    (cut6_4_z_7s r 3 h7)
    (cut6_3_z_us r 3 4 h22)

theorem seed24569 (r : Model) : Yes (asgn r) (seeds 24569) :=
  moveClause r 24569 (sparseMask 0x5101ab04c504d9051505c705db0807081b084b087d08b308ef0b0b0b410c0b3097309d317131793255325732cd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 4 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_4_8_7s r h6)
    (cut0_3_8_us r 4 h13)
    (cut0_8_z_us r 8 3 h16)
    (cut7_0_z_8s r 0 h10)
    (cut7_4_z_us r 0 7 h21)
    (cut7_3_z_us r 0 4 h23)
    (cut7_8_z_us r 0 3 h14)
    (cut4_0_7_8s r h5)
    (cut4_7_z_us r 7 0 h18)
    (cut4_3_7_us r 4 h8)
    (cut4_8_7_us r 3 h7)
    (cut3_0_z_8s r 4 h12)
    (cut3_7_z_us r 4 0 h19)
    (cut3_4_z_7s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_0_z_us r 3 8 h24)
    (cut8_7_z_us r 3 0 h17)
    (cut8_4_z_us r 3 7 h20)
    (cut8_3_z_us r 3 4 h22)

theorem seed24570 (r : Model) : Yes (asgn r) (seeds 24570) :=
  moveClause r 24570 (sparseMask 0x5b01c004c504ea051505c705ec0807081b08560913093d09690b110b410c0b30a330a9317b31833255325732cf342f3431) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6980 r) rfl
  let h6 := neg h (eq6979 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_4_9_7s r h6)
    (cut0_3_9_us r 4 h13)
    (cut0_9_z_us r 9 3 h16)
    (cut7_0_z_9s r 0 h10)
    (cut7_4_z_us r 0 7 h19)
    (cut7_3_z_us r 0 4 h20)
    (cut7_9_z_us r 0 3 h14)
    (cut4_0_7_9s r h5)
    (cut4_7_z_us r 7 0 h17)
    (cut4_3_7_us r 4 h8)
    (cut4_9_7_us r 3 h7)
    (cut3_0_z_9s r 4 h12)
    (cut3_7_z_us r 4 0 h18)
    (cut3_4_z_7s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_0_z_up r 3 9 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut9_4_z_up r 3 7 h23)
    (cut9_3_z_up r 3 4 h22)

theorem seed24571 (r : Model) : Yes (asgn r) (seeds 24571) :=
  moveClause r 24571 (sparseMask 0x6504c5051505c70807081b098509a909cd0b150b410c0b30af30b53185318d3255325732d134333435) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6982 r) rfl
  let h6 := neg h (eq6981 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 0 7 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_4_10_7s r h6)
    (cut0_3_10_us r 4 h13)
    (cut0_10_z_us r 10 3 h16)
    (cut7_0_z_10s r 0 h10)
    (cut7_4_z_us r 0 7 h19)
    (cut7_3_z_us r 0 4 h20)
    (cut7_10_z_us r 0 3 h14)
    (cut4_0_7_10s r h5)
    (cut4_7_z_us r 7 0 h17)
    (cut4_3_7_us r 4 h8)
    (cut4_10_7_us r 3 h7)
    (cut3_0_z_10s r 4 h12)
    (cut3_7_z_us r 4 0 h18)
    (cut3_4_z_7s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_4_z_up r 3 7)
    (cut10_3_z_up r 3 4)

theorem seed24572 (r : Model) : Yes (asgn r) (seeds 24572) :=
  moveClause r 24572 (sparseMask 0x145018f01df028102af051505c70625063d06af07cb081b082d0a4f0b4d0c0b306f307530bf30c130ed32c532c734fb34fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7082 r) rfl
  let h6 := neg h (eq7081 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6562 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 4 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h16)
    (cut0_4_z_7s r 1 h11)
    (cut0_5_z_us r 1 4 h19)
    (cut0_1_z_5s r 1 h13)
    (cut7_0_z_us r 0 1 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut7_1_z_us r 0 5 h21)
    (cut4_0_7_us r 1 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut4_5_7_us r 4 h8)
    (cut4_1_7_5s r h5)
    (cut5_0_z_us r 4 1 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut5_4_z_7s r 4 h7)
    (cut5_1_z_us r 4 5 h22)
    (cut1_0_5_us r 1 h12)
    (cut1_7_5_us r 0 h9)
    (cut1_4_5_7s r h6)
    (cut1_5_z_us r 5 4 h18)

theorem seed24573 (r : Model) : Yes (asgn r) (seeds 24573) :=
  moveClause r 24573 (sparseMask 0x145018f02f3038f03bd051505c70625065506af07cb081b082d09d10b4d0c0b3071307730bf30c130ef32c532c735573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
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
  fiveTest r.q 0 7 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h16)
    (cut0_4_z_7s r 2 h11)
    (cut0_5_z_us r 2 4 h19)
    (cut0_2_z_5s r 2 h13)
    (cut7_0_z_us r 0 2 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut7_2_z_us r 0 5 h21)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut4_5_7_us r 4 h8)
    (cut4_2_7_5s r h5)
    (cut5_0_z_us r 4 2 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut5_4_z_7s r 4 h7)
    (cut5_2_z_us r 4 5 h22)
    (cut2_0_5_us r 2 h12)
    (cut2_7_5_us r 0 h9)
    (cut2_4_5_7s r h6)
    (cut2_5_z_us r 5 4 h18)

theorem seed24574 (r : Model) : Yes (asgn r) (seeds 24574) :=
  moveClause r 24574 (sparseMask 0x3d016d018f051505c7069b06af06e7076f0781081b082d083d0b4d0c0b30df30e130e7312b32c532c732cb33bd33bf35d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6923 r) rfl
  let h7 := neg h (eq6922 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 4 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h11)
    (cut0_4_6_7s r h7)
    (cut0_5_6_us r 4 h14)
    (cut0_6_z_5s r 6 h13)
    (cut7_0_z_us r 0 6 h23)
    (cut7_4_z_us r 0 7 h22)
    (cut7_5_z_us r 0 4 h20)
    (cut7_6_z_us r 0 5 h18)
    (cut4_0_7_6s r h6)
    (cut4_7_z_us r 7 0 h17)
    (cut4_5_7_us r 4 h10)
    (cut4_6_7_5s r h5)
    (cut5_0_z_6s r 4 h12)
    (cut5_7_z_us r 4 0 h16)
    (cut5_4_z_7s r 4 h9)
    (cut5_6_z_us r 4 5 h19)
    (cut6_0_z_us r 5 6 h24)
    (cut6_7_z_us r 5 0 h15)
    (cut6_4_z_7s r 5 h8)
    (cut6_5_z_us r 5 4 h21)

theorem seed24575 (r : Model) : Yes (asgn r) (seeds 24575) :=
  moveClause r 24575 (sparseMask 0x5101ab051505c705db06af06c1081b082d084b086508d508ef0b4d0c0b30f330f530fb3171317932c532c7342b342d35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 4 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_4_8_7s r h7)
    (cut0_5_8_us r 4 h14)
    (cut0_8_z_5s r 8 h13)
    (cut7_0_z_8s r 0 h10)
    (cut7_4_z_us r 0 7 h23)
    (cut7_5_z_us r 0 4 h21)
    (cut7_8_z_us r 0 5 h15)
    (cut4_0_7_8s r h6)
    (cut4_7_z_us r 7 0 h19)
    (cut4_5_7_us r 4 h9)
    (cut4_8_7_5s r h5)
    (cut5_0_z_8s r 4 h12)
    (cut5_7_z_us r 4 0 h18)
    (cut5_4_z_7s r 4 h8)
    (cut5_8_z_us r 4 5 h16)
    (cut8_0_z_us r 5 8 h24)
    (cut8_7_z_us r 5 0 h17)
    (cut8_4_z_us r 5 7 h22)
    (cut8_5_z_us r 5 4 h20)

theorem seed24576 (r : Model) : Yes (asgn r) (seeds 24576) :=
  moveClause r 24576 (sparseMask 0x16d018f01e5029902af051505c707030719078107cb081b083d0a4f0b590c0b307b308130bf30c1312d32c932cb35ff3601) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7212 r) rfl
  let h6 := neg h (eq7211 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6594 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 4 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h16)
    (cut0_4_z_7s r 1 h11)
    (cut0_6_z_us r 1 4 h19)
    (cut0_1_z_6s r 1 h13)
    (cut7_0_z_us r 0 1 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut7_1_z_us r 0 6 h21)
    (cut4_0_7_us r 1 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut4_6_7_us r 4 h8)
    (cut4_1_7_6s r h5)
    (cut6_0_z_us r 4 1 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut6_4_z_7s r 4 h7)
    (cut6_1_z_us r 4 6 h22)
    (cut1_0_6_us r 1 h12)
    (cut1_7_6_us r 0 h9)
    (cut1_4_6_7s r h6)
    (cut1_6_z_us r 6 4 h18)

theorem seed24577 (r : Model) : Yes (asgn r) (seeds 24577) :=
  moveClause r 24577 (sparseMask 0x16d018f02f903a703bd051505c70703072f078107cb081b083d09d10b590c0b307d308330bf30c1312f32c932cb36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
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
  fiveTest r.q 0 7 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h16)
    (cut0_4_z_7s r 2 h11)
    (cut0_6_z_us r 2 4 h19)
    (cut0_2_z_6s r 2 h13)
    (cut7_0_z_us r 0 2 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut7_2_z_us r 0 6 h21)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut4_6_7_us r 4 h8)
    (cut4_2_7_6s r h5)
    (cut6_0_z_us r 4 2 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut6_4_z_7s r 4 h7)
    (cut6_2_z_us r 4 6 h22)
    (cut2_0_6_us r 2 h12)
    (cut2_7_6_us r 0 h9)
    (cut2_4_6_7s r h6)
    (cut2_6_z_us r 6 4 h18)

theorem seed24578 (r : Model) : Yes (asgn r) (seeds 24578) :=
  moveClause r 24578 (sparseMask 0x16d018f040704af04c5051505c707030745078107cb081b083d09e90b590c0b307f308530bf30c1324932c932cb36973699) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq517 r) rfl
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
  fiveTest r.q 0 7 4 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h16)
    (cut0_4_z_7s r 3 h11)
    (cut0_6_z_us r 3 4 h19)
    (cut0_3_z_6s r 3 h13)
    (cut7_0_z_us r 0 3 h23)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h17)
    (cut7_3_z_us r 0 6 h21)
    (cut4_0_7_us r 3 h10)
    (cut4_7_z_us r 7 0 h15)
    (cut4_6_7_us r 4 h8)
    (cut4_3_7_6s r h5)
    (cut6_0_z_us r 4 3 h24)
    (cut6_7_z_us r 4 0 h14)
    (cut6_4_z_7s r 4 h7)
    (cut6_3_z_us r 4 6 h22)
    (cut3_0_6_us r 3 h12)
    (cut3_7_6_us r 0 h9)
    (cut3_4_6_7s r h6)
    (cut3_6_z_us r 6 4 h18)

theorem seed24579 (r : Model) : Yes (asgn r) (seeds 24579) :=
  moveClause r 24579 (sparseMask 0x5101ab051505c705db07810791081b083d084b086908e308ef0b590c0b31333135313b3171317932c932cb342b342d36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_4_8_7s r h7)
    (cut0_6_8_us r 4 h14)
    (cut0_8_z_6s r 8 h13)
    (cut7_0_z_8s r 0 h10)
    (cut7_4_z_us r 0 7 h23)
    (cut7_6_z_us r 0 4 h21)
    (cut7_8_z_us r 0 6 h15)
    (cut4_0_7_8s r h6)
    (cut4_7_z_us r 7 0 h19)
    (cut4_6_7_us r 4 h9)
    (cut4_8_7_6s r h5)
    (cut6_0_z_8s r 4 h12)
    (cut6_7_z_us r 4 0 h18)
    (cut6_4_z_7s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_0_z_us r 6 8 h24)
    (cut8_7_z_us r 6 0 h17)
    (cut8_4_z_us r 6 7 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed24580 (r : Model) : Yes (asgn r) (seeds 24580) :=
  moveClause r 24580 (sparseMask 0x5b01c0051505c705ec0781079e081b083d08560901096109690b590c0b313d313f3145317b318332c932cb342f343136d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_4_9_7s r h7)
    (cut0_6_9_us r 4 h14)
    (cut0_9_z_6s r 9 h13)
    (cut7_0_z_9s r 0 h10)
    (cut7_4_z_us r 0 7 h20)
    (cut7_6_z_us r 0 4 h19)
    (cut7_9_z_us r 0 6 h15)
    (cut4_0_7_9s r h6)
    (cut4_7_z_us r 7 0 h18)
    (cut4_6_7_us r 4 h9)
    (cut4_9_7_6s r h5)
    (cut6_0_z_9s r 4 h12)
    (cut6_7_z_us r 4 0 h17)
    (cut6_4_z_7s r 4 h8)
    (cut6_9_z_us r 4 6 h16)
    (cut9_0_z_up r 6 9 h21)
    (cut9_7_z_up r 6 0 h24)
    (cut9_4_z_up r 6 7 h22)
    (cut9_6_z_up r 6 4 h23)

theorem seed24581 (r : Model) : Yes (asgn r) (seeds 24581) :=
  moveClause r 24581 (sparseMask 0x18f01ab01f102c3051505c705db07cb081b084b087d088f08ef0a4f0b6b0c0b3093309930bf30c131af31b332cd37173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq250 r) rfl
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
  fiveTest r.q 0 7 4 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h19)
    (cut0_4_z_7s r 1 h11)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h13)
    (cut7_0_z_us r 0 1 h24)
    (cut7_4_z_us r 0 7 h21)
    (cut7_8_z_us r 0 4 h14)
    (cut7_1_z_8s r 0 h8)
    (cut4_0_7_us r 1 h10)
    (cut4_7_z_us r 7 0 h18)
    (cut4_8_7_us r 4 h7)
    (cut4_1_7_8s r h5)
    (cut8_0_z_us r 4 1 h23)
    (cut8_7_z_us r 4 0 h17)
    (cut8_4_z_us r 4 7 h20)
    (cut8_1_z_us r 4 8 h22)
    (cut1_0_8_us r 1 h12)
    (cut1_7_8_us r 0 h9)
    (cut1_4_8_7s r h6)
    (cut1_8_z_us r 8 4 h15)

theorem seed24582 (r : Model) : Yes (asgn r) (seeds 24582) :=
  moveClause r 24582 (sparseMask 0x18f01ab030503d1051505c705db07cb081b084b087d08a108ef09d10b6b0c0b3095309b30bf30c131b131b532cd375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h19)
    (cut0_4_z_7s r 2 h11)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h13)
    (cut7_0_z_us r 0 2 h24)
    (cut7_4_z_us r 0 7 h21)
    (cut7_8_z_us r 0 4 h14)
    (cut7_2_z_8s r 0 h8)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h18)
    (cut4_8_7_us r 4 h7)
    (cut4_2_7_8s r h5)
    (cut8_0_z_us r 4 2 h23)
    (cut8_7_z_us r 4 0 h17)
    (cut8_4_z_us r 4 7 h20)
    (cut8_2_z_us r 4 8 h22)
    (cut2_0_8_us r 2 h12)
    (cut2_7_8_us r 0 h9)
    (cut2_4_8_7s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed24583 (r : Model) : Yes (asgn r) (seeds 24583) :=
  moveClause r 24583 (sparseMask 0x18f01ab041304d9051505c705db07cb081b084b087d08b308ef09e90b6b0c0b3097309d30bf30c13277327932cd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_4_z_7s r 3 h11)
    (cut0_8_z_us r 3 4 h16)
    (cut0_3_z_8s r 3 h13)
    (cut7_0_z_us r 0 3 h24)
    (cut7_4_z_us r 0 7 h21)
    (cut7_8_z_us r 0 4 h14)
    (cut7_3_z_8s r 0 h8)
    (cut4_0_7_us r 3 h10)
    (cut4_7_z_us r 7 0 h18)
    (cut4_8_7_us r 4 h7)
    (cut4_3_7_8s r h5)
    (cut8_0_z_us r 4 3 h23)
    (cut8_7_z_us r 4 0 h17)
    (cut8_4_z_us r 4 7 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut3_0_8_us r 3 h12)
    (cut3_7_8_us r 0 h9)
    (cut3_4_8_7s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed24586 (r : Model) : Yes (asgn r) (seeds 24586) :=
  moveClause r 24586 (sparseMask 0x33018f01ab051505c705db061506c1081b084b08d508ef0b6b0c0b30eb30f330f530fb32cd332f33313369336b37c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6852 r) rfl
  let h10 := neg h (eq6851 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h15)
    (cut0_4_5_7s r h10)
    (cut0_8_5_us r 4 h13)
    (cut0_5_z_8s r 5 h14)
    (cut7_0_z_us r 0 5 h24)
    (cut7_4_z_us r 0 7 h22)
    (cut7_8_z_us r 0 4 h16)
    (cut7_5_z_8s r 0 h7)
    (cut4_0_7_5s r h9)
    (cut4_7_z_us r 7 0 h19)
    (cut4_8_7_us r 4 h11)
    (cut4_5_7_8s r h6)
    (cut8_0_z_us r 4 5 h23)
    (cut8_7_z_us r 4 0 h18)
    (cut8_4_z_us r 4 7 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_7_8_us r 0 h8)
    (cut5_4_8_7s r h5)
    (cut5_8_z_us r 8 4 h17)

theorem seed24589 (r : Model) : Yes (asgn r) (seeds 24589) :=
  moveClause r 24589 (sparseMask 0x3d018f01ab051505c705db06f30791081b084b08e308ef0b6b0c0b312b31333135313b32cd33bd33bf33eb33ed37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6923 r) rfl
  let h10 := neg h (eq6922 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_4_6_7s r h10)
    (cut0_8_6_us r 4 h13)
    (cut0_6_z_8s r 6 h14)
    (cut7_0_z_us r 0 6 h24)
    (cut7_4_z_us r 0 7 h22)
    (cut7_8_z_us r 0 4 h16)
    (cut7_6_z_8s r 0 h7)
    (cut4_0_7_6s r h9)
    (cut4_7_z_us r 7 0 h19)
    (cut4_8_7_us r 4 h11)
    (cut4_6_7_8s r h6)
    (cut8_0_z_us r 4 6 h23)
    (cut8_7_z_us r 4 0 h18)
    (cut8_4_z_us r 4 7 h21)
    (cut8_6_z_us r 4 8 h20)
    (cut6_0_8_us r 6 h12)
    (cut6_7_8_us r 0 h8)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h17)

theorem seed24591 (r : Model) : Yes (asgn r) (seeds 24591) :=
  moveClause r 24591 (sparseMask 0x5b01aa01c0051505c705db05ec081b084b085608ef08f609090968096e0b6b0c0b317b318331b731b932cd342f343137cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_4_9_7s r h7)
    (cut0_8_9_us r 4 h10)
    (cut0_9_z_8s r 9 h9)
    (cut7_0_z_9s r 0 h11)
    (cut7_4_z_us r 0 7 h17)
    (cut7_8_z_us r 0 4 h13)
    (cut7_9_z_8p r 0 h23)
    (cut4_0_7_9s r h6)
    (cut4_7_z_us r 7 0 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_9_7_8s r h5)
    (cut8_0_z_9p r 4 h18)
    (cut8_7_z_us r 4 0 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_9_z_up r 4 8 h24)
    (cut9_0_z_up r 8 9 h19)
    (cut9_7_z_up r 8 0 h21)
    (cut9_4_z_up r 8 7 h20)
    (cut9_8_z_up r 8 4 h22)

theorem seed24593 (r : Model) : Yes (asgn r) (seeds 24593) :=
  moveClause r 24593 (sparseMask 0x6501a6051505c705db081b084b08ef097d09cc09d00b6b0c0b3185318d31bf31c132cd3433343537cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_4_10_7s r h7)
    (cut0_8_10_us r 4 h10)
    (cut0_10_z_8s r 10 h9)
    (cut7_0_z_10s r 0 h11)
    (cut7_4_z_us r 0 7 h17)
    (cut7_8_z_us r 0 4 h13)
    (cut7_10_z_8p r 0 h19)
    (cut4_0_7_10s r h6)
    (cut4_7_z_us r 7 0 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_10_7_8s r h5)
    (cut8_0_z_10p r 4 h18)
    (cut8_7_z_us r 4 0 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed24594 (r : Model) : Yes (asgn r) (seeds 24594) :=
  moveClause r 24594 (sparseMask 0x25010701a605c705db081b084b08ef097d09cc09d00b6b0c0b3185318d31bf31c132cd3433343537cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 7 4 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_4_10_7s r h7)
    (cut0_8_10_us r 4 h10)
    (cut0_10_z_8s r 10 h9)
    (cut7_0_z_10s r 0 h11)
    (cut7_4_z_us r 0 7 h17)
    (cut7_8_z_us r 0 4 h13)
    (cut7_10_z_8p r 0 h19)
    (cut4_0_7_10s r h6)
    (cut4_7_z_us r 7 0 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_10_7_8s r h5)
    (cut8_0_z_10p r 4 h18)
    (cut8_7_z_us r 4 0 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed24595 (r : Model) : Yes (asgn r) (seeds 24595) :=
  moveClause r 24595 (sparseMask 0x18f01c0030b03e2051505c705ec07cb081b08560913092f096909d10b710c0b30a130a730bf30c131e931ed32cf376f3771) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7396 r) rfl
  let h6 := neg h (eq7395 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_4_z_7s r 2 h11)
    (cut0_9_z_us r 2 4 h16)
    (cut0_2_z_9s r 2 h13)
    (cut7_0_z_us r 0 2 h20)
    (cut7_4_z_us r 0 7 h19)
    (cut7_9_z_us r 0 4 h14)
    (cut7_2_z_9s r 0 h8)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h17)
    (cut4_9_7_us r 4 h7)
    (cut4_2_7_9s r h5)
    (cut9_0_z_up r 4 2 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_4_z_up r 4 7 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut2_0_9_us r 2 h12)
    (cut2_7_9_us r 0 h9)
    (cut2_4_9_7s r h6)
    (cut2_9_z_us r 9 4 h15)

theorem seed24600 (r : Model) : Yes (asgn r) (seeds 24600) :=
  moveClause r 24600 (sparseMask 0x3d018f01c0051505c705ec06f9079e081b0856096109690b710c0b312b313d313f314532cf33bd33bf33f933fb37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6923 r) rfl
  let h10 := neg h (eq6922 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_4_6_7s r h10)
    (cut0_9_6_us r 4 h13)
    (cut0_6_z_9s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_4_z_us r 0 7 h19)
    (cut7_9_z_us r 0 4 h16)
    (cut7_6_z_9s r 0 h7)
    (cut4_0_7_6s r h9)
    (cut4_7_z_us r 7 0 h18)
    (cut4_9_7_us r 4 h11)
    (cut4_6_7_9s r h6)
    (cut9_0_z_up r 4 6 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_4_z_up r 4 7 h22)
    (cut9_6_z_up r 4 9 h23)
    (cut6_0_9_us r 6 h12)
    (cut6_7_9_us r 0 h8)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h17)

theorem seed24602 (r : Model) : Yes (asgn r) (seeds 24602) :=
  moveClause r 24602 (sparseMask 0x5101aa01c0051505c705da05ec081b084a0856087308ee08f60969096e0b710c0b3171317931b731b932cf342b342d37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_4_8_7s r h7)
    (cut0_9_8_us r 4 h9)
    (cut0_8_z_9s r 8 h10)
    (cut7_0_z_8s r 0 h11)
    (cut7_4_z_us r 0 7 h15)
    (cut7_9_z_us r 0 4 h13)
    (cut7_8_z_9p r 0 h22)
    (cut4_0_7_8s r h6)
    (cut4_7_z_us r 7 0 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_8_7_9s r h5)
    (cut9_0_z_up r 4 8 h17)
    (cut9_7_z_up r 4 0 h21)
    (cut9_4_z_up r 4 7 h19)
    (cut9_8_z_up r 4 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_4_9_up r 7 h18)
    (cut8_9_z_up r 9 4 h24)

theorem seed24604 (r : Model) : Yes (asgn r) (seeds 24604) :=
  moveClause r 24604 (sparseMask 0x18f0311051505c707cb081b0985099d09cd09d10b750c0b30ad30b330bf30c1321d322132d137833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_4_z_7s r 2 h11)
    (cut0_10_z_us r 2 4 h16)
    (cut0_2_z_10s r 2 h13)
    (cut7_0_z_us r 0 2 h20)
    (cut7_4_z_us r 0 7 h19)
    (cut7_10_z_us r 0 4 h14)
    (cut7_2_z_10s r 0 h8)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h17)
    (cut4_10_7_us r 4 h7)
    (cut4_2_7_10s r h5)
    (cut10_0_z_up r 4 2)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h12)
    (cut2_7_10_us r 0 h9)
    (cut2_4_10_7s r h6)
    (cut2_10_z_us r 10 4 h15)

theorem seed24605 (r : Model) : Yes (asgn r) (seeds 24605) :=
  moveClause r 24605 (sparseMask 0x18f041f051505c707cb081b098509a909cd09e90b750c0b30af30b530bf30c132a732a932d137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_4_z_7s r 3 h11)
    (cut0_10_z_us r 3 4 h16)
    (cut0_3_z_10s r 3 h13)
    (cut7_0_z_us r 0 3 h20)
    (cut7_4_z_us r 0 7 h19)
    (cut7_10_z_us r 0 4 h14)
    (cut7_3_z_10s r 0 h8)
    (cut4_0_7_us r 3 h10)
    (cut4_7_z_us r 7 0 h17)
    (cut4_10_7_us r 4 h7)
    (cut4_3_7_10s r h5)
    (cut10_0_z_up r 4 3)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)
    (cut10_3_z_up r 4 10)
    (cut3_0_10_us r 3 h12)
    (cut3_7_10_us r 0 h9)
    (cut3_4_10_7s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed24610 (r : Model) : Yes (asgn r) (seeds 24610) :=
  moveClause r 24610 (sparseMask 0x3d018f051505c706ff081b09c709cd0b750c0b312b31473149314f32d133bd33bf3407340937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6923 r) rfl
  let h10 := neg h (eq6922 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_4_6_7s r h10)
    (cut0_10_6_us r 4 h13)
    (cut0_6_z_10s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_4_z_us r 0 7 h19)
    (cut7_10_z_us r 0 4 h16)
    (cut7_6_z_10s r 0 h7)
    (cut4_0_7_6s r h9)
    (cut4_7_z_us r 7 0 h18)
    (cut4_10_7_us r 4 h11)
    (cut4_6_7_10s r h6)
    (cut10_0_z_up r 4 6)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut6_0_10_us r 6 h12)
    (cut6_7_10_us r 0 h8)
    (cut6_4_10_7s r h5)
    (cut6_10_z_us r 10 4 h17)

theorem seed24612 (r : Model) : Yes (asgn r) (seeds 24612) :=
  moveClause r 24612 (sparseMask 0x5101a6051505c705d8081b0848087908ec09cd09d00b750c0b3171317931bf31c132d1342b342d37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_4_8_7s r h7)
    (cut0_10_8_us r 4 h9)
    (cut0_8_z_10s r 8 h10)
    (cut7_0_z_8s r 0 h11)
    (cut7_4_z_us r 0 7 h15)
    (cut7_10_z_us r 0 4 h13)
    (cut7_8_z_10p r 0 h19)
    (cut4_0_7_8s r h6)
    (cut4_7_z_us r 7 0 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_8_7_10s r h5)
    (cut10_0_z_up r 4 8)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_0_10_up r 8 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_4_10_up r 7 h17)
    (cut8_10_z_up r 10 4 h20)

theorem seed24614 (r : Model) : Yes (asgn r) (seeds 24614) :=
  moveClause r 24614 (sparseMask 0x5b051505c7081b090f096609cd0b750c0b317b318331f331f532d1342f343137e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 7 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_4_9_7s r h7)
    (cut0_10_9_us r 4 h9)
    (cut0_9_z_10s r 9 h10)
    (cut7_0_z_9s r 0 h11)
    (cut7_4_z_us r 0 7 h15)
    (cut7_10_z_us r 0 4 h13)
    (cut7_9_z_10p r 0 h16)
    (cut4_0_7_9s r h6)
    (cut4_7_z_us r 7 0 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_9_7_10s r h5)
    (cut10_0_z_up r 4 9)
    (cut10_7_z_up r 4 0)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)

theorem seed24615 (r : Model) : Yes (asgn r) (seeds 24615) :=
  moveClause r 24615 (sparseMask 0x3d016d018f01df029902af060f06af07030781082d083d0a2b0c0b30e330ed312b316131653351335333cd33cf34a334a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7038 r) rfl
  let h6 := neg h (eq7037 r) rfl
  let h7 := neg h (eq6931 r) rfl
  let h8 := neg h (eq6930 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h13)
    (cut0_5_6_7s r h8)
    (cut0_1_6_5s r h6)
    (cut0_6_z_us r 6 1 h19)
    (cut7_0_z_us r 0 6 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_1_z_us r 0 5 h21)
    (cut7_6_z_us r 0 1 h18)
    (cut5_0_7_6s r h7)
    (cut5_7_z_us r 7 0 h17)
    (cut5_1_7_us r 5 h11)
    (cut5_6_7_us r 1 h10)
    (cut1_0_5_6s r h5)
    (cut1_7_5_us r 0 h14)
    (cut1_5_z_7s r 5 h12)
    (cut1_6_5_us r 1 h15)
    (cut6_0_z_us r 1 6 h24)
    (cut6_7_z_us r 1 0 h16)
    (cut6_5_z_7s r 1 h9)
    (cut6_1_z_us r 1 5 h22)

theorem seed24616 (r : Model) : Yes (asgn r) (seeds 24616) :=
  moveClause r 24616 (sparseMask 0x25013501df02af06af082d098509cd0a4d0c0b30ed310b316131653185318d335f343f344134b334b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7046 r) rfl
  let h6 := neg h (eq7045 r) rfl
  let h7 := neg h (eq6988 r) rfl
  let h8 := neg h (eq6987 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 0 7 5 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_5_10_7s r h8)
    (cut0_1_10_5s r h6)
    (cut0_10_z_us r 10 1 h17)
    (cut7_0_z_10s r 0 h10)
    (cut7_5_z_us r 0 7 h19)
    (cut7_1_z_us r 0 5 h20)
    (cut7_10_z_us r 0 1 h16)
    (cut5_0_7_10s r h7)
    (cut5_7_z_us r 7 0 h18)
    (cut5_1_7_us r 5 h12)
    (cut5_10_7_us r 1 h9)
    (cut1_0_5_10s r h5)
    (cut1_7_5_us r 0 h15)
    (cut1_5_z_7s r 5 h13)
    (cut1_10_5_us r 1 h14)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_5_z_up r 1 7)
    (cut10_1_z_up r 1 5)

theorem seed24617 (r : Model) : Yes (asgn r) (seeds 24617) :=
  moveClause r 24617 (sparseMask 0x69018f020102af040104c5060f06af07cb07df082d0a4f0ac30c0b3073307930cf30d330e930f13161316532353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 5 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_5_z_7s r 1 h11)
    (cut0_3_z_5s r 1 h15)
    (cut0_1_z_us r 1 3 h22)
    (cut7_0_z_us r 0 1 h23)
    (cut7_5_z_us r 0 7 h19)
    (cut7_3_z_us r 0 5 h20)
    (cut7_1_z_us r 0 3 h21)
    (cut5_0_7_us r 1 h10)
    (cut5_7_z_us r 7 0 h16)
    (cut5_3_7_us r 5 h5)
    (cut5_1_7_us r 3 h8)
    (cut3_0_5_us r 1 h14)
    (cut3_7_5_us r 0 h7)
    (cut3_5_z_7s r 5 h6)
    (cut3_1_5_us r 3 h12)
    (cut1_0_z_us r 3 1 h24)
    (cut1_7_z_us r 3 0 h17)
    (cut1_5_z_7s r 3 h9)
    (cut1_3_z_5s r 3 h13)

theorem seed24618 (r : Model) : Yes (asgn r) (seeds 24618) :=
  moveClause r 24618 (sparseMask 0xa3018f031503bd040104c5060f06af07cb07f3082d09d10ad10c0b3073307930d130d530e930f13163316732353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 5 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_5_z_7s r 2 h11)
    (cut0_3_z_5s r 2 h15)
    (cut0_2_z_us r 2 3 h22)
    (cut7_0_z_us r 0 2 h23)
    (cut7_5_z_us r 0 7 h19)
    (cut7_3_z_us r 0 5 h20)
    (cut7_2_z_us r 0 3 h21)
    (cut5_0_7_us r 2 h10)
    (cut5_7_z_us r 7 0 h16)
    (cut5_3_7_us r 5 h5)
    (cut5_2_7_us r 3 h8)
    (cut3_0_5_us r 2 h14)
    (cut3_7_5_us r 0 h7)
    (cut3_5_z_7s r 5 h6)
    (cut3_2_5_us r 3 h12)
    (cut2_0_z_us r 3 2 h24)
    (cut2_7_z_us r 3 0 h17)
    (cut2_5_z_7s r 3 h9)
    (cut2_3_z_5s r 3 h13)

theorem seed24619 (r : Model) : Yes (asgn r) (seeds 24619) :=
  moveClause r 24619 (sparseMask 0x3d016d018f040104af04c5060f06af07030781082d083d0af90c0b312b323332353259325b331733193351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6840 r) rfl
  let h10 := neg h (eq6839 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_5_6_7s r h6)
    (cut0_3_6_5s r h10)
    (cut0_6_z_us r 6 3 h19)
    (cut7_0_z_us r 0 6 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_3_z_us r 0 5 h21)
    (cut7_6_z_us r 0 3 h18)
    (cut5_0_7_6s r h5)
    (cut5_7_z_us r 7 0 h17)
    (cut5_3_7_us r 5 h11)
    (cut5_6_7_us r 3 h8)
    (cut3_0_5_6s r h9)
    (cut3_7_5_us r 0 h13)
    (cut3_5_z_7s r 5 h12)
    (cut3_6_5_us r 3 h14)
    (cut6_0_z_us r 3 6 h24)
    (cut6_7_z_us r 3 0 h16)
    (cut6_5_z_7s r 3 h7)
    (cut6_3_z_us r 3 5 h22)

theorem seed24620 (r : Model) : Yes (asgn r) (seeds 24620) :=
  moveClause r 24620 (sparseMask 0x5101ab040104c504d9060f06af06c1082d084b087d08ef0b0b0c0b31713179323532373259325b331f3321335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6844 r) rfl
  let h9 := neg h (eq6843 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6628 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 5 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h15)
    (cut0_5_8_7s r h6)
    (cut0_3_8_5s r h9)
    (cut0_8_z_us r 8 3 h17)
    (cut7_0_z_8s r 0 h14)
    (cut7_5_z_us r 0 7 h21)
    (cut7_3_z_us r 0 5 h23)
    (cut7_8_z_us r 0 3 h16)
    (cut5_0_7_8s r h5)
    (cut5_7_z_us r 7 0 h19)
    (cut5_3_7_us r 5 h10)
    (cut5_8_7_us r 3 h7)
    (cut3_0_5_8s r h8)
    (cut3_7_5_us r 0 h13)
    (cut3_5_z_7s r 5 h11)
    (cut3_8_5_us r 3 h12)
    (cut8_0_z_us r 3 8 h24)
    (cut8_7_z_us r 3 0 h18)
    (cut8_5_z_us r 3 7 h20)
    (cut8_3_z_us r 3 5 h22)

theorem seed24621 (r : Model) : Yes (asgn r) (seeds 24621) :=
  moveClause r 24621 (sparseMask 0x250135040104c506af082d098509cd0b150c0b3185318d3235323b3259325b33273329335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTestAlt r.q 0 7 5 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h15)
    (cut0_5_10_7s r h6)
    (cut0_3_10_5s r h9)
    (cut0_10_z_us r 10 3 h17)
    (cut7_0_z_10s r 0 h14)
    (cut7_5_z_us r 0 7 h19)
    (cut7_3_z_us r 0 5 h20)
    (cut7_10_z_us r 0 3 h16)
    (cut5_0_7_10s r h5)
    (cut5_7_z_us r 7 0 h18)
    (cut5_3_7_us r 5 h10)
    (cut5_10_7_us r 3 h7)
    (cut3_0_5_10s r h8)
    (cut3_7_5_us r 0 h13)
    (cut3_5_z_7s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_5_z_up r 3 7)
    (cut10_3_z_up r 3 5)

theorem seed24622 (r : Model) : Yes (asgn r) (seeds 24622) :=
  moveClause r 24622 (sparseMask 0xdd018f042304c5050905c7060f06af07cb0807082d09e90b410c0b30b730b930e930f1322f32313259325b32b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 5 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_5_z_7s r 3 h13)
    (cut0_4_z_5s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut7_0_z_us r 0 3 h23)
    (cut7_5_z_us r 0 7 h19)
    (cut7_4_z_us r 0 5 h20)
    (cut7_3_z_us r 0 4 h21)
    (cut5_0_7_us r 3 h12)
    (cut5_7_z_us r 7 0 h16)
    (cut5_4_7_us r 5 h5)
    (cut5_3_7_us r 4 h8)
    (cut4_0_5_us r 3 h14)
    (cut4_7_5_us r 0 h7)
    (cut4_5_z_7s r 5 h6)
    (cut4_3_5_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_7_z_us r 4 0 h17)
    (cut3_5_z_7s r 4 h9)
    (cut3_4_z_5s r 4 h11)

theorem seed24623 (r : Model) : Yes (asgn r) (seeds 24623) :=
  moveClause r 24623 (sparseMask 0x3d016d018f050905b105c7060f06af07030781082d083d0b590c0b312b32af32b132c532c7332b332d3351335333cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6850 r) rfl
  let h10 := neg h (eq6849 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_5_6_7s r h6)
    (cut0_4_6_5s r h10)
    (cut0_6_z_us r 6 4 h19)
    (cut7_0_z_us r 0 6 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_4_z_us r 0 5 h21)
    (cut7_6_z_us r 0 4 h18)
    (cut5_0_7_6s r h5)
    (cut5_7_z_us r 7 0 h17)
    (cut5_4_7_us r 5 h11)
    (cut5_6_7_us r 4 h8)
    (cut4_0_5_6s r h9)
    (cut4_7_5_us r 0 h13)
    (cut4_5_z_7s r 5 h12)
    (cut4_6_5_us r 4 h14)
    (cut6_0_z_us r 4 6 h24)
    (cut6_7_z_us r 4 0 h16)
    (cut6_5_z_7s r 4 h7)
    (cut6_4_z_us r 4 5 h22)

theorem seed24624 (r : Model) : Yes (asgn r) (seeds 24624) :=
  moveClause r 24624 (sparseMask 0x16d018f01e5029902af060f06af06e7078107cb082d083d0a4f0c0b307b308130e130e330e930f1312d3351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6594 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_5_z_7s r 1 h11)
    (cut0_6_z_5s r 1 h13)
    (cut0_1_z_6s r 1 h15)
    (cut7_0_z_us r 0 1 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_1_z_us r 0 6 h21)
    (cut5_0_7_us r 1 h10)
    (cut5_7_z_us r 7 0 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_1_7_6s r h5)
    (cut6_0_z_us r 5 1 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_1_z_us r 5 6 h22)
    (cut1_0_6_us r 1 h14)
    (cut1_7_6_us r 0 h9)
    (cut1_5_6_7s r h6)
    (cut1_6_z_5s r 6 h12)

theorem seed24625 (r : Model) : Yes (asgn r) (seeds 24625) :=
  moveClause r 24625 (sparseMask 0x16d018f02f903a703bd060f06af06e7078107cb082d083d09d10c0b307d308330e130e530e930f1312f3351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_5_z_7s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut7_0_z_us r 0 2 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_2_z_us r 0 6 h21)
    (cut5_0_7_us r 2 h10)
    (cut5_7_z_us r 7 0 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_2_7_6s r h5)
    (cut6_0_z_us r 5 2 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_2_z_us r 5 6 h22)
    (cut2_0_6_us r 2 h14)
    (cut2_7_6_us r 0 h9)
    (cut2_5_6_7s r h6)
    (cut2_6_z_5s r 6 h12)

theorem seed24626 (r : Model) : Yes (asgn r) (seeds 24626) :=
  moveClause r 24626 (sparseMask 0x16d018f040704af04c5060f06af06e7078107cb082d083d09e90c0b307f308530e130e930f13233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6560 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_5_z_7s r 3 h12)
    (cut0_6_z_5s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut7_0_z_us r 0 3 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_3_z_us r 0 6 h21)
    (cut5_0_7_us r 3 h11)
    (cut5_7_z_us r 7 0 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_3_7_6s r h5)
    (cut6_0_z_us r 5 3 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_3_z_us r 5 6 h22)
    (cut3_0_6_us r 3 h14)
    (cut3_7_6_us r 0 h9)
    (cut3_5_6_7s r h6)
    (cut3_6_z_5s r 6 h10)

theorem seed24627 (r : Model) : Yes (asgn r) (seeds 24627) :=
  moveClause r 24627 (sparseMask 0x16d018f050f05b105c7060f06af06e7078107cb082d083d09fd0c0b30bb30bd30e130e930f132af32bd3351335336cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6787 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6560 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 5 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_5_z_7s r 4 h12)
    (cut0_6_z_5s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut7_0_z_us r 0 4 h23)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_4_z_us r 0 6 h21)
    (cut5_0_7_us r 4 h11)
    (cut5_7_z_us r 7 0 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_4_7_6s r h5)
    (cut6_0_z_us r 5 4 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_4_z_us r 5 6 h22)
    (cut4_0_6_us r 4 h14)
    (cut4_7_6_us r 0 h9)
    (cut4_5_6_7s r h6)
    (cut4_6_z_5s r 6 h10)

theorem seed24628 (r : Model) : Yes (asgn r) (seeds 24628) :=
  moveClause r 24628 (sparseMask 0x5101ab060f06af06c106e707810791082d083d084b086908e308ef0c0b3135313b317131793343335133533437343936f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6861 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_5_8_7s r h7)
    (cut0_6_8_5s r h10)
    (cut0_8_z_6s r 8 h14)
    (cut7_0_z_8s r 0 h11)
    (cut7_5_z_us r 0 7 h23)
    (cut7_6_z_us r 0 5 h21)
    (cut7_8_z_us r 0 6 h15)
    (cut5_0_7_8s r h6)
    (cut5_7_z_us r 7 0 h19)
    (cut5_6_7_us r 5 h9)
    (cut5_8_7_6s r h5)
    (cut6_0_z_8s r 5 h13)
    (cut6_7_z_us r 5 0 h18)
    (cut6_5_z_7s r 5 h8)
    (cut6_8_z_us r 5 6 h16)
    (cut8_0_z_us r 6 8 h24)
    (cut8_7_z_us r 6 0 h17)
    (cut8_5_z_us r 6 7 h22)
    (cut8_6_z_us r 6 5 h20)

theorem seed24629 (r : Model) : Yes (asgn r) (seeds 24629) :=
  moveClause r 24629 (sparseMask 0x25013506af06e70781082d083d097509c709cd0c0b3149314f3185318d334b33513353343f344136fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6865 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 0 7 5 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_5_10_7s r h7)
    (cut0_6_10_5s r h10)
    (cut0_10_z_6s r 10 h14)
    (cut7_0_z_10s r 0 h11)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_10_z_us r 0 6 h15)
    (cut5_0_7_10s r h6)
    (cut5_7_z_us r 7 0 h18)
    (cut5_6_7_us r 5 h9)
    (cut5_10_7_6s r h5)
    (cut6_0_z_10s r 5 h13)
    (cut6_7_z_us r 5 0 h17)
    (cut6_5_z_7s r 5 h8)
    (cut6_10_z_us r 5 6 h16)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed24630 (r : Model) : Yes (asgn r) (seeds 24630) :=
  moveClause r 24630 (sparseMask 0x18f01ab01f102c3060f06af06c107cb082d084b086508ef0a4f0c0b3093309930e930f130f530f731af31b33357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h19)
    (cut0_5_z_7s r 1 h13)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut7_0_z_us r 0 1 h24)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_1_z_8s r 0 h8)
    (cut5_0_7_us r 1 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_1_7_8s r h5)
    (cut8_0_z_us r 5 1 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_1_z_us r 5 8 h22)
    (cut1_0_8_us r 1 h14)
    (cut1_7_8_us r 0 h9)
    (cut1_5_8_7s r h6)
    (cut1_8_z_5s r 8 h10)

theorem seed24631 (r : Model) : Yes (asgn r) (seeds 24631) :=
  moveClause r 24631 (sparseMask 0x18f01ab030503d1060f06af06c107cb082d084b086508ef09d10c0b3095309b30e930f130f530f931b131b53357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h19)
    (cut0_5_z_7s r 2 h13)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut7_0_z_us r 0 2 h24)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_2_z_8s r 0 h8)
    (cut5_0_7_us r 2 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_2_7_8s r h5)
    (cut8_0_z_us r 5 2 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut2_0_8_us r 2 h14)
    (cut2_7_8_us r 0 h9)
    (cut2_5_8_7s r h6)
    (cut2_8_z_5s r 8 h10)

theorem seed24632 (r : Model) : Yes (asgn r) (seeds 24632) :=
  moveClause r 24632 (sparseMask 0x18f01ab041304d9060f06af06c107cb082d084b086508ef09e90c0b3097309d30e930f130f5323732773279335737973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_5_z_7s r 3 h13)
    (cut0_8_z_5s r 3 h11)
    (cut0_3_z_8s r 3 h15)
    (cut7_0_z_us r 0 3 h24)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_3_z_8s r 0 h8)
    (cut5_0_7_us r 3 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_3_7_8s r h5)
    (cut8_0_z_us r 5 3 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut3_0_8_us r 3 h14)
    (cut3_7_8_us r 0 h9)
    (cut3_5_8_7s r h6)
    (cut3_8_z_5s r 8 h10)

theorem seed24633 (r : Model) : Yes (asgn r) (seeds 24633) :=
  moveClause r 24633 (sparseMask 0x18f01ab051b05db060f06af06c107cb082d084b086508ef09fd0c0b30c330c530e930f130f532b332db32dd335737c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h19)
    (cut0_5_z_7s r 4 h13)
    (cut0_8_z_5s r 4 h11)
    (cut0_4_z_8s r 4 h15)
    (cut7_0_z_us r 0 4 h24)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_4_z_8s r 0 h8)
    (cut5_0_7_us r 4 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_4_7_8s r h5)
    (cut8_0_z_us r 5 4 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut4_0_8_us r 4 h14)
    (cut4_7_8_us r 0 h9)
    (cut4_5_8_7s r h6)
    (cut4_8_z_5s r 8 h10)

theorem seed24636 (r : Model) : Yes (asgn r) (seeds 24636) :=
  moveClause r 24636 (sparseMask 0x3d018f01ab060f06af06c106f30791082d084b086508e308ef0c0b312b3133313b3357336133cd33cf33eb33ed37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6931 r) rfl
  let h10 := neg h (eq6930 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_5_6_7s r h10)
    (cut0_8_6_5s r h11)
    (cut0_6_z_8s r 6 h14)
    (cut7_0_z_us r 0 6 h24)
    (cut7_5_z_us r 0 7 h22)
    (cut7_8_z_us r 0 5 h16)
    (cut7_6_z_8s r 0 h7)
    (cut5_0_7_6s r h9)
    (cut5_7_z_us r 7 0 h19)
    (cut5_8_7_us r 5 h12)
    (cut5_6_7_8s r h6)
    (cut8_0_z_us r 5 6 h23)
    (cut8_7_z_us r 5 0 h18)
    (cut8_5_z_us r 5 7 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut6_0_8_us r 6 h13)
    (cut6_7_8_us r 0 h8)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed24638 (r : Model) : Yes (asgn r) (seeds 24638) :=
  moveClause r 24638 (sparseMask 0x5b01aa01c0060f06af06c106d0082d084b0856086508ef08f609090968096e0c0b317b318331b93357336d343b343d37eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_5_9_7s r h7)
    (cut0_8_9_5s r h8)
    (cut0_9_z_8s r 9 h10)
    (cut7_0_z_9s r 0 h11)
    (cut7_5_z_us r 0 7 h17)
    (cut7_8_z_us r 0 5 h13)
    (cut7_9_z_8p r 0 h23)
    (cut5_0_7_9s r h6)
    (cut5_7_z_us r 7 0 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_9_7_8s r h5)
    (cut8_0_z_9p r 5 h18)
    (cut8_7_z_us r 5 0 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_9_z_up r 5 8 h24)
    (cut9_0_z_up r 8 9 h19)
    (cut9_7_z_up r 8 0 h21)
    (cut9_5_z_up r 8 7 h20)
    (cut9_8_z_up r 8 5 h22)

end ElevenFiveSAT
