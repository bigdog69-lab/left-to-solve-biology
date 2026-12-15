import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24811 (r : Model) : Yes (asgn r) (seeds 24811) :=
  moveClause r 24811 (sparseMask 0x1f009701aa01c002c302d403d103e2088f08a108f609130921096e0a490a5f0c4d309f30a531b731bd32673269345b345d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7002 r) rfl
  let h6 := neg h (eq7001 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_2_9_8s r h6)
    (cut0_1_9_us r 2 h12)
    (cut0_9_z_us r 9 1 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_2_z_us r 0 8 h17)
    (cut8_1_z_us r 0 2 h18)
    (cut8_9_z_up r 0 1 h24)
    (cut2_0_8_9s r h5)
    (cut2_8_z_us r 8 0 h15)
    (cut2_1_8_us r 2 h7)
    (cut2_9_8_us r 1 h9)
    (cut1_0_z_9s r 2 h11)
    (cut1_8_z_us r 2 0 h16)
    (cut1_2_z_8s r 2 h8)
    (cut1_9_z_us r 2 1 h13)
    (cut9_0_z_up r 1 9 h20)
    (cut9_8_z_up r 1 0 h23)
    (cut9_2_z_up r 1 8 h22)
    (cut9_1_z_up r 1 2 h21)

theorem seed24812 (r : Model) : Yes (asgn r) (seeds 24812) :=
  moveClause r 24812 (sparseMask 0x25009701a602c303d1088f08a10985099109d00a4d0a5f0c4d30ab30b131bf31c532673269345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_2_10_8s r h6)
    (cut0_1_10_us r 2 h12)
    (cut0_10_z_us r 10 1 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h17)
    (cut8_1_z_us r 0 2 h18)
    (cut8_10_z_up r 0 1 h20)
    (cut2_0_8_10s r h5)
    (cut2_8_z_us r 8 0 h15)
    (cut2_1_8_us r 2 h7)
    (cut2_10_8_us r 1 h9)
    (cut1_0_z_10s r 2 h11)
    (cut1_8_z_us r 2 0 h16)
    (cut1_2_z_8s r 2 h8)
    (cut1_10_z_us r 2 1 h13)
    (cut10_0_z_up r 1 10)
    (cut10_8_z_up r 1 0)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)

theorem seed24813 (r : Model) : Yes (asgn r) (seeds 24813) :=
  moveClause r 24813 (sparseMask 0x25009701a603d104d908a108b3098509a909d00a6d0b150c4d30af30b53191319531bf31c5345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_2_10_8s r h6)
    (cut0_3_10_us r 2 h12)
    (cut0_10_z_us r 10 3 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_3_z_us r 0 2 h17)
    (cut8_10_z_up r 0 3 h20)
    (cut2_0_8_10s r h5)
    (cut2_8_z_us r 8 0 h16)
    (cut2_3_8_us r 2 h10)
    (cut2_10_8_us r 3 h7)
    (cut3_0_z_10s r 2 h11)
    (cut3_8_z_us r 2 0 h15)
    (cut3_2_z_8s r 2 h9)
    (cut3_10_z_us r 2 3 h13)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed24814 (r : Model) : Yes (asgn r) (seeds 24814) :=
  moveClause r 24814 (sparseMask 0x1f009701aa01c003d103e205db05ec08a108c508f60913094b096e0a7d0b710c4d30c730c93199319d31b731bd345b345d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7002 r) rfl
  let h6 := neg h (eq7001 r) rfl
  let h7 := neg h (eq6666 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_2_9_8s r h6)
    (cut0_4_9_us r 2 h12)
    (cut0_9_z_us r 9 4 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_4_z_us r 0 2 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut2_0_8_9s r h5)
    (cut2_8_z_us r 8 0 h16)
    (cut2_4_8_us r 2 h10)
    (cut2_9_8_us r 4 h7)
    (cut4_0_z_9s r 2 h11)
    (cut4_8_z_us r 2 0 h15)
    (cut4_2_z_8s r 2 h9)
    (cut4_9_z_us r 2 4 h13)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_2_z_up r 4 8 h21)
    (cut9_4_z_up r 4 2 h22)

theorem seed24815 (r : Model) : Yes (asgn r) (seeds 24815) :=
  moveClause r 24815 (sparseMask 0x25009701a603d105db08a108c5098509b509d00a7d0b750c4d30cb30cd3199319d31bf31c5345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_2_10_8s r h6)
    (cut0_4_10_us r 2 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_4_z_us r 0 2 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut2_0_8_10s r h5)
    (cut2_8_z_us r 8 0 h16)
    (cut2_4_8_us r 2 h10)
    (cut2_10_8_us r 4 h7)
    (cut4_0_z_10s r 2 h11)
    (cut4_8_z_us r 2 0 h15)
    (cut4_2_z_8s r 2 h9)
    (cut4_10_z_us r 2 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

theorem seed24816 (r : Model) : Yes (asgn r) (seeds 24816) :=
  moveClause r 24816 (sparseMask 0x5b01aa01c0030503d103e206c106d008a108d508f608fd0957096e0a8b0c4d30fd30ff310531a131a531b7345b345d356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq7002 r) rfl
  let h7 := neg h (eq7001 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 2 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_2_9_8s r h7)
    (cut0_5_9_us r 2 h13)
    (cut0_9_z_5s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_5_z_us r 0 2 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut2_0_8_9s r h6)
    (cut2_8_z_us r 8 0 h16)
    (cut2_5_8_us r 2 h10)
    (cut2_9_8_5s r h5)
    (cut5_0_z_9s r 2 h11)
    (cut5_8_z_us r 2 0 h15)
    (cut5_2_z_8s r 2 h9)
    (cut5_9_z_us r 2 5 h14)
    (cut9_0_z_up r 5 9 h20)
    (cut9_8_z_up r 5 0 h23)
    (cut9_2_z_up r 5 8 h21)
    (cut9_5_z_up r 5 2 h22)

theorem seed24817 (r : Model) : Yes (asgn r) (seeds 24817) :=
  moveClause r 24817 (sparseMask 0x1f009701aa01c003d103e206c106d008a108d508f608fd0957096e0a8b0c4d30fd30ff310531a131a531b7345b345d356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq7002 r) rfl
  let h7 := neg h (eq7001 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_2_9_8s r h7)
    (cut0_5_9_us r 2 h13)
    (cut0_9_z_5s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_5_z_us r 0 2 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut2_0_8_9s r h6)
    (cut2_8_z_us r 8 0 h16)
    (cut2_5_8_us r 2 h10)
    (cut2_9_8_5s r h5)
    (cut5_0_z_9s r 2 h11)
    (cut5_8_z_us r 2 0 h15)
    (cut5_2_z_8s r 2 h9)
    (cut5_9_z_us r 2 5 h14)
    (cut9_0_z_up r 5 9 h20)
    (cut9_8_z_up r 5 0 h23)
    (cut9_2_z_up r 5 8 h21)
    (cut9_5_z_up r 5 2 h22)

theorem seed24818 (r : Model) : Yes (asgn r) (seeds 24818) :=
  moveClause r 24818 (sparseMask 0x25009701a603d106c108a108d5097109bf09d00a8b0c4d31073109310f31a131a531bf345f34613571) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7140 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_2_10_8s r h7)
    (cut0_5_10_us r 2 h13)
    (cut0_10_z_5s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_5_z_us r 0 2 h17)
    (cut8_10_z_up r 0 5 h20)
    (cut2_0_8_10s r h6)
    (cut2_8_z_us r 8 0 h16)
    (cut2_5_8_us r 2 h10)
    (cut2_10_8_5s r h5)
    (cut5_0_z_10s r 2 h11)
    (cut5_8_z_us r 2 0 h15)
    (cut5_2_z_8s r 2 h9)
    (cut5_10_z_us r 2 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed24819 (r : Model) : Yes (asgn r) (seeds 24819) :=
  moveClause r 24819 (sparseMask 0x25009701a603d1079108a108e3097509c709d00a970c4d31473149314f31a931ad31bf345f34613671) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_2_10_8s r h7)
    (cut0_6_10_us r 2 h13)
    (cut0_10_z_6s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_6_z_us r 0 2 h17)
    (cut8_10_z_up r 0 6 h20)
    (cut2_0_8_10s r h6)
    (cut2_8_z_us r 8 0 h16)
    (cut2_6_8_us r 2 h10)
    (cut2_10_8_6s r h5)
    (cut6_0_z_10s r 2 h11)
    (cut6_8_z_us r 2 0 h15)
    (cut6_2_z_8s r 2 h9)
    (cut6_10_z_us r 2 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed24820 (r : Model) : Yes (asgn r) (seeds 24820) :=
  moveClause r 24820 (sparseMask 0x3d018f01ab030503d106ed07810791083d084b08a108ef0aa10c4d3129312b3131313531b131b533a133a333df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6909 r) rfl
  let h9 := neg h (eq6908 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 2 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h12)
    (cut0_2_6_8s r h9)
    (cut0_7_6_us r 2 h14)
    (cut0_6_z_7s r 6 h15)
    (cut8_0_z_us r 0 6 h23)
    (cut8_2_z_us r 0 8 h22)
    (cut8_7_z_us r 0 2 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut2_0_8_6s r h8)
    (cut2_8_z_us r 8 0 h17)
    (cut2_7_8_us r 2 h11)
    (cut2_6_8_7s r h6)
    (cut7_0_z_us r 2 6 h24)
    (cut7_8_z_us r 2 0 h16)
    (cut7_2_z_8s r 2 h10)
    (cut7_6_z_us r 2 7 h21)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h19)

theorem seed24821 (r : Model) : Yes (asgn r) (seeds 24821) :=
  moveClause r 24821 (sparseMask 0x25009701a603d1084b08a108ef097909cd09d00aa10c4d31853187318d31b131b531bf345f34613769) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_2_10_8s r h7)
    (cut0_7_10_us r 2 h13)
    (cut0_10_z_7s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_2_z_us r 0 8 h18)
    (cut8_7_z_us r 0 2 h17)
    (cut8_10_z_up r 0 7 h20)
    (cut2_0_8_10s r h6)
    (cut2_8_z_us r 8 0 h16)
    (cut2_7_8_us r 2 h10)
    (cut2_10_8_7s r h5)
    (cut7_0_z_10s r 2 h11)
    (cut7_8_z_us r 2 0 h15)
    (cut7_2_z_8s r 2 h9)
    (cut7_10_z_us r 2 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)

theorem seed24824 (r : Model) : Yes (asgn r) (seeds 24824) :=
  moveClause r 24824 (sparseMask 0x1ab01c0030503d103e2041904d804ea087d08a108f60913093d096e09e90aaf0c4d3095309b30a330a931bd3293382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 2 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_2_z_8s r 3 h12)
    (cut0_9_z_us r 3 2 h14)
    (cut0_3_z_9s r 3 h10)
    (cut8_0_z_us r 0 3 h18)
    (cut8_2_z_us r 0 8 h17)
    (cut8_9_z_up r 0 2 h24)
    (cut8_3_z_9p r 0 h21)
    (cut2_0_8_us r 3 h11)
    (cut2_8_z_us r 8 0 h15)
    (cut2_9_8_us r 2 h8)
    (cut2_3_8_9s r h6)
    (cut9_0_z_up r 2 3 h19)
    (cut9_8_z_up r 2 0 h23)
    (cut9_2_z_up r 2 8 h20)
    (cut9_3_z_up r 2 9 h22)
    (cut3_0_9_us r 3 h9)
    (cut3_8_9_us r 0 h7)
    (cut3_2_9_8s r h5)
    (cut3_9_z_us r 9 2 h13)

theorem seed24827 (r : Model) : Yes (asgn r) (seeds 24827) :=
  moveClause r 24827 (sparseMask 0x1ab01c0030503d103e2052105da05ec087d08a108f60913094b096e09fd0aaf0c4d3095309b30c730c931bd32ef38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 2 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_2_z_8s r 4 h12)
    (cut0_9_z_us r 4 2 h14)
    (cut0_4_z_9s r 4 h10)
    (cut8_0_z_us r 0 4 h18)
    (cut8_2_z_us r 0 8 h17)
    (cut8_9_z_up r 0 2 h24)
    (cut8_4_z_9p r 0 h21)
    (cut2_0_8_us r 4 h11)
    (cut2_8_z_us r 8 0 h15)
    (cut2_9_8_us r 2 h8)
    (cut2_4_8_9s r h6)
    (cut9_0_z_up r 2 4 h19)
    (cut9_8_z_up r 2 0 h23)
    (cut9_2_z_up r 2 8 h20)
    (cut9_4_z_up r 2 9 h22)
    (cut4_0_9_us r 4 h9)
    (cut4_8_9_us r 0 h7)
    (cut4_2_9_8s r h5)
    (cut4_9_z_us r 9 2 h13)

theorem seed24834 (r : Model) : Yes (asgn r) (seeds 24834) :=
  moveClause r 24834 (sparseMask 0x25009701a603d103e208a108f6096e09810aaf0c4d31bd31bf31f331f5345f34613841) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq212 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_2_10_8s r h7)
    (cut0_9_10_us r 2 h9)
    (cut0_10_z_9s r 10 h8)
    (cut8_0_z_10p r 0 h14)
    (cut8_2_z_us r 0 8 h13)
    (cut8_9_z_up r 0 2 h17)
    (cut8_10_z_9p r 0)
    (cut2_0_8_10s r h6)
    (cut2_8_z_us r 8 0 h12)
    (cut2_9_8_us r 2 h11)
    (cut2_10_8_9s r h5)
    (cut9_0_z_10p r 2)
    (cut9_8_z_up r 2 0 h16)
    (cut9_2_z_up r 2 8 h15)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)

theorem seed24845 (r : Model) : Yes (asgn r) (seeds 24845) :=
  moveClause r 24845 (sparseMask 0x1f00d101aa01c003d103e204d904ea08a108b308f60913092f096e0aaf0ad10c4d30a130a73191319531b7327b34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_3_9_8s r h6)
    (cut0_2_9_us r 3 h12)
    (cut0_9_z_us r 9 2 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_3_z_us r 0 8 h17)
    (cut8_2_z_us r 0 3 h18)
    (cut8_9_z_up r 0 2 h24)
    (cut3_0_8_9s r h5)
    (cut3_8_z_us r 8 0 h15)
    (cut3_2_8_us r 3 h9)
    (cut3_9_8_us r 2 h7)
    (cut2_0_z_9s r 3 h11)
    (cut2_8_z_us r 3 0 h16)
    (cut2_3_z_8s r 3 h10)
    (cut2_9_z_us r 3 2 h13)
    (cut9_0_z_up r 2 9 h20)
    (cut9_8_z_up r 2 0 h23)
    (cut9_3_z_up r 2 8 h22)
    (cut9_2_z_up r 2 3 h21)

theorem seed24846 (r : Model) : Yes (asgn r) (seeds 24846) :=
  moveClause r 24846 (sparseMask 0x69011701ab0201026702c3041304d9052b054705db087d088f08b308c50a4f0adf0b250c4d3097309d318f3193326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6645 r) rfl
  let h8 := neg h (eq6643 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6519 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 3 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h14)
    (cut0_3_z_8s r 1 h10)
    (cut0_4_z_us r 1 3 h17)
    (cut0_1_z_us r 1 4 h21)
    (cut8_0_z_us r 0 1 h22)
    (cut8_3_z_us r 0 8 h18)
    (cut8_4_z_us r 0 3 h15)
    (cut8_1_z_us r 0 4 h19)
    (cut3_0_8_us r 1 h9)
    (cut3_8_z_us r 8 0 h12)
    (cut3_4_8_us r 3 h6)
    (cut3_1_8_us r 4 h7)
    (cut4_0_z_us r 3 1 h23)
    (cut4_8_z_us r 3 0 h11)
    (cut4_3_z_8s r 3 h5)
    (cut4_1_z_us r 3 4 h20)
    (cut1_0_z_us r 4 1 h24)
    (cut1_8_z_us r 4 0 h13)
    (cut1_3_z_8s r 4 h8)
    (cut1_4_z_us r 4 3 h16)

theorem seed24847 (r : Model) : Yes (asgn r) (seeds 24847) :=
  moveClause r 24847 (sparseMask 0xa3011701ab0315037503d1041304d9052b056305db087d08a108b308c509d10adf0b330c4d3097309d31913195326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6646 r) rfl
  let h8 := neg h (eq6644 r) rfl
  let h9 := neg h (eq6522 r) rfl
  let h10 := neg h (eq6519 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 8 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_3_z_8s r 2 h10)
    (cut0_4_z_us r 2 3 h17)
    (cut0_2_z_us r 2 4 h21)
    (cut8_0_z_us r 0 2 h22)
    (cut8_3_z_us r 0 8 h18)
    (cut8_4_z_us r 0 3 h15)
    (cut8_2_z_us r 0 4 h19)
    (cut3_0_8_us r 2 h9)
    (cut3_8_z_us r 8 0 h12)
    (cut3_4_8_us r 3 h6)
    (cut3_2_8_us r 4 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_8_z_us r 3 0 h11)
    (cut4_3_z_8s r 3 h5)
    (cut4_2_z_us r 3 4 h20)
    (cut2_0_z_us r 4 2 h24)
    (cut2_8_z_us r 4 0 h13)
    (cut2_3_z_8s r 4 h8)
    (cut2_4_z_us r 4 3 h16)

theorem seed24848 (r : Model) : Yes (asgn r) (seeds 24848) :=
  moveClause r 24848 (sparseMask 0x47018f01ab041304d905c705db07cb081b084b08b308c508ef0adf0b630c4d30bf30c13173326b326d32773279341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_3_7_8s r h6)
    (cut0_4_7_us r 3 h13)
    (cut0_7_z_us r 7 4 h19)
    (cut8_0_z_us r 0 7 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_4_z_us r 0 3 h20)
    (cut8_7_z_us r 0 4 h17)
    (cut3_0_8_7s r h5)
    (cut3_8_z_us r 8 0 h16)
    (cut3_4_8_us r 3 h10)
    (cut3_7_8_us r 4 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_8_z_us r 3 0 h15)
    (cut4_3_z_8s r 3 h9)
    (cut4_7_z_us r 3 4 h18)
    (cut7_0_z_us r 4 7 h24)
    (cut7_8_z_us r 4 0 h14)
    (cut7_3_z_8s r 4 h7)
    (cut7_4_z_us r 4 3 h21)

theorem seed24849 (r : Model) : Yes (asgn r) (seeds 24849) :=
  moveClause r 24849 (sparseMask 0x5b01aa01c0041304d904ea05db05ec08b308c508f60913094b096e0adf0b710c4d30c730c931b7326b326d327b34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_3_9_8s r h6)
    (cut0_4_9_us r 3 h12)
    (cut0_9_z_us r 9 4 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_4_z_us r 0 3 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut3_0_8_9s r h5)
    (cut3_8_z_us r 8 0 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_9_8_us r 4 h7)
    (cut4_0_z_9s r 3 h11)
    (cut4_8_z_us r 3 0 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_9_z_us r 3 4 h13)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_3_z_up r 4 8 h21)
    (cut9_4_z_up r 4 3 h22)

theorem seed24850 (r : Model) : Yes (asgn r) (seeds 24850) :=
  moveClause r 24850 (sparseMask 0x1f00d101aa01c004d904ea05db05ec08b308c508f60913094b096e0adf0b710c4d30c730c931b7326b326d327b34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_3_9_8s r h6)
    (cut0_4_9_us r 3 h12)
    (cut0_9_z_us r 9 4 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_4_z_us r 0 3 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut3_0_8_9s r h5)
    (cut3_8_z_us r 8 0 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_9_8_us r 4 h7)
    (cut4_0_z_9s r 3 h11)
    (cut4_8_z_us r 3 0 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_9_z_us r 3 4 h13)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_3_z_up r 4 8 h21)
    (cut9_4_z_up r 4 3 h22)

theorem seed24851 (r : Model) : Yes (asgn r) (seeds 24851) :=
  moveClause r 24851 (sparseMask 0x2500d101a604d905db08b308c5098509b509d00adf0b750c4d30cb30cd31bf326b326d327d34673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 0 8 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_3_10_8s r h6)
    (cut0_4_10_us r 3 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_4_z_us r 0 3 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut3_0_8_10s r h5)
    (cut3_8_z_us r 8 0 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_10_8_us r 4 h7)
    (cut4_0_z_10s r 3 h11)
    (cut4_8_z_us r 3 0 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)

theorem seed24852 (r : Model) : Yes (asgn r) (seeds 24852) :=
  moveClause r 24852 (sparseMask 0x47018f01ab041304d906af06c107b1082d084b08b308d508ef0aed0c4d30e930eb30f13173326f32713279341f342135b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_3_7_8s r h7)
    (cut0_5_7_us r 3 h14)
    (cut0_7_z_5s r 7 h13)
    (cut8_0_z_us r 0 7 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_5_z_us r 0 3 h20)
    (cut8_7_z_us r 0 5 h18)
    (cut3_0_8_7s r h6)
    (cut3_8_z_us r 8 0 h17)
    (cut3_5_8_us r 3 h10)
    (cut3_7_8_5s r h5)
    (cut5_0_z_7s r 3 h12)
    (cut5_8_z_us r 3 0 h16)
    (cut5_3_z_8s r 3 h9)
    (cut5_7_z_us r 3 5 h19)
    (cut7_0_z_us r 5 7 h24)
    (cut7_8_z_us r 5 0 h15)
    (cut7_3_z_8s r 5 h8)
    (cut7_5_z_us r 5 3 h21)

theorem seed24853 (r : Model) : Yes (asgn r) (seeds 24853) :=
  moveClause r 24853 (sparseMask 0x5b01aa01c0041304d904ea06c106d008b308d508f608fd0957096e0aed0c4d30fd30ff310531b7326f32713463346535b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq7006 r) rfl
  let h7 := neg h (eq7005 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_3_9_8s r h7)
    (cut0_5_9_us r 3 h13)
    (cut0_9_z_5s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_5_z_us r 0 3 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut3_0_8_9s r h6)
    (cut3_8_z_us r 8 0 h16)
    (cut3_5_8_us r 3 h9)
    (cut3_9_8_5s r h5)
    (cut5_0_z_9s r 3 h11)
    (cut5_8_z_us r 3 0 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_9_z_us r 3 5 h14)
    (cut9_0_z_up r 5 9 h20)
    (cut9_8_z_up r 5 0 h23)
    (cut9_3_z_up r 5 8 h21)
    (cut9_5_z_up r 5 3 h22)

theorem seed24854 (r : Model) : Yes (asgn r) (seeds 24854) :=
  moveClause r 24854 (sparseMask 0x16d01ab041304d9050f05b105db0703075b0791087d08b308e309fd0af90c4d3097309d30bb30bd3273327532bf36a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_3_z_8s r 4 h13)
    (cut0_6_z_us r 4 3 h19)
    (cut0_4_z_6s r 4 h11)
    (cut8_0_z_us r 0 4 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_6_z_us r 0 3 h17)
    (cut8_4_z_us r 0 6 h20)
    (cut3_0_8_us r 4 h12)
    (cut3_8_z_us r 8 0 h15)
    (cut3_6_8_us r 3 h9)
    (cut3_4_8_6s r h6)
    (cut6_0_z_us r 3 4 h24)
    (cut6_8_z_us r 3 0 h14)
    (cut6_3_z_8s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut4_0_6_us r 4 h10)
    (cut4_8_6_us r 0 h7)
    (cut4_3_6_8s r h5)
    (cut4_6_z_us r 6 3 h18)

theorem seed24855 (r : Model) : Yes (asgn r) (seeds 24855) :=
  moveClause r 24855 (sparseMask 0x47018f01ab041304d90781079107b5083d084b08b308e308ef0af90c4d3129312b31313173327332753279341f342136ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 3 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_3_7_8s r h7)
    (cut0_6_7_us r 3 h14)
    (cut0_7_z_6s r 7 h13)
    (cut8_0_z_us r 0 7 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_6_z_us r 0 3 h20)
    (cut8_7_z_us r 0 6 h18)
    (cut3_0_8_7s r h6)
    (cut3_8_z_us r 8 0 h17)
    (cut3_6_8_us r 3 h10)
    (cut3_7_8_6s r h5)
    (cut6_0_z_7s r 3 h12)
    (cut6_8_z_us r 3 0 h16)
    (cut6_3_z_8s r 3 h9)
    (cut6_7_z_us r 3 6 h19)
    (cut7_0_z_us r 6 7 h24)
    (cut7_8_z_us r 6 0 h15)
    (cut7_3_z_8s r 6 h8)
    (cut7_6_z_us r 6 3 h21)

theorem seed24856 (r : Model) : Yes (asgn r) (seeds 24856) :=
  moveClause r 24856 (sparseMask 0x2500d101a604d9079108b308e3097509c709d00af90c4d31473149314f31bf327332753467346936b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7008 r) rfl
  let h7 := neg h (eq7007 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 3 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_3_10_8s r h7)
    (cut0_6_10_us r 3 h13)
    (cut0_10_z_6s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_6_z_us r 0 3 h17)
    (cut8_10_z_up r 0 6 h20)
    (cut3_0_8_10s r h6)
    (cut3_8_z_us r 8 0 h16)
    (cut3_6_8_us r 3 h9)
    (cut3_10_8_6s r h5)
    (cut6_0_z_10s r 3 h11)
    (cut6_8_z_us r 3 0 h15)
    (cut6_3_z_8s r 3 h8)
    (cut6_10_z_us r 3 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)

theorem seed24857 (r : Model) : Yes (asgn r) (seeds 24857) :=
  moveClause r 24857 (sparseMask 0x18f01ab041304d9051505c705db07cb081b084b087d08b308ef09fd0b030c4d3097309d30bf30c13277327932cd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq652 r) rfl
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
  fiveTest r.q 0 8 3 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_3_z_8s r 4 h13)
    (cut0_7_z_us r 4 3 h19)
    (cut0_4_z_7s r 4 h11)
    (cut8_0_z_us r 0 4 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_7_z_us r 0 3 h17)
    (cut8_4_z_us r 0 7 h20)
    (cut3_0_8_us r 4 h12)
    (cut3_8_z_us r 8 0 h15)
    (cut3_7_8_us r 3 h9)
    (cut3_4_8_7s r h6)
    (cut7_0_z_us r 3 4 h24)
    (cut7_8_z_us r 3 0 h14)
    (cut7_3_z_8s r 3 h8)
    (cut7_4_z_us r 3 7 h21)
    (cut4_0_7_us r 4 h10)
    (cut4_8_7_us r 0 h7)
    (cut4_3_7_8s r h5)
    (cut4_7_z_us r 7 3 h18)

theorem seed24858 (r : Model) : Yes (asgn r) (seeds 24858) :=
  moveClause r 24858 (sparseMask 0x33018f01ab041304d9060f06af06c1082d084b08b308ef0b030c4d30e930eb30f130f532773279331f3321335737973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6844 r) rfl
  let h9 := neg h (eq6843 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 3 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_3_5_8s r h9)
    (cut0_7_5_us r 3 h14)
    (cut0_5_z_7s r 5 h15)
    (cut8_0_z_us r 0 5 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_7_z_us r 0 3 h18)
    (cut8_5_z_us r 0 7 h20)
    (cut3_0_8_5s r h8)
    (cut3_8_z_us r 8 0 h17)
    (cut3_7_8_us r 3 h11)
    (cut3_5_8_7s r h6)
    (cut7_0_z_us r 3 5 h24)
    (cut7_8_z_us r 3 0 h16)
    (cut7_3_z_8s r 3 h10)
    (cut7_5_z_us r 3 7 h21)
    (cut5_0_7_us r 5 h13)
    (cut5_8_7_us r 0 h7)
    (cut5_3_7_8s r h5)
    (cut5_7_z_us r 7 3 h19)

theorem seed24859 (r : Model) : Yes (asgn r) (seeds 24859) :=
  moveClause r 24859 (sparseMask 0x3d018f01ab041304d906ed07810791083d084b08b308ef0b030c4d3129312b313131353277327933b133b333df379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6917 r) rfl
  let h9 := neg h (eq6916 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h12)
    (cut0_3_6_8s r h9)
    (cut0_7_6_us r 3 h14)
    (cut0_6_z_7s r 6 h15)
    (cut8_0_z_us r 0 6 h23)
    (cut8_3_z_us r 0 8 h22)
    (cut8_7_z_us r 0 3 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut3_0_8_6s r h8)
    (cut3_8_z_us r 8 0 h17)
    (cut3_7_8_us r 3 h11)
    (cut3_6_8_7s r h6)
    (cut7_0_z_us r 3 6 h24)
    (cut7_8_z_us r 3 0 h16)
    (cut7_3_z_8s r 3 h10)
    (cut7_6_z_us r 3 7 h21)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut6_3_7_8s r h5)
    (cut6_7_z_us r 7 3 h19)

theorem seed24860 (r : Model) : Yes (asgn r) (seeds 24860) :=
  moveClause r 24860 (sparseMask 0x5b01aa01c0041304d904ea084b085608b308ef08f609050969096e0b030c4d317b317d318331b73277327934633465379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq7006 r) rfl
  let h7 := neg h (eq7005 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_3_9_8s r h7)
    (cut0_7_9_us r 3 h13)
    (cut0_9_z_7s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_3_z_us r 0 8 h18)
    (cut8_7_z_us r 0 3 h17)
    (cut8_9_z_up r 0 7 h24)
    (cut3_0_8_9s r h6)
    (cut3_8_z_us r 8 0 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_9_8_7s r h5)
    (cut7_0_z_9s r 3 h11)
    (cut7_8_z_us r 3 0 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_9_z_us r 3 7 h14)
    (cut9_0_z_up r 7 9 h20)
    (cut9_8_z_up r 7 0 h23)
    (cut9_3_z_up r 7 8 h21)
    (cut9_7_z_up r 7 3 h22)

theorem seed24863 (r : Model) : Yes (asgn r) (seeds 24863) :=
  moveClause r 24863 (sparseMask 0x1ab01c0041304d904ea052105da05ec087d08b308f60913094b096e09fd0b110c4d3097309d30c730c9327b32ef38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_3_z_8s r 4 h12)
    (cut0_9_z_us r 4 3 h14)
    (cut0_4_z_9s r 4 h10)
    (cut8_0_z_us r 0 4 h18)
    (cut8_3_z_us r 0 8 h17)
    (cut8_9_z_up r 0 3 h24)
    (cut8_4_z_9p r 0 h21)
    (cut3_0_8_us r 4 h11)
    (cut3_8_z_us r 8 0 h15)
    (cut3_9_8_us r 3 h8)
    (cut3_4_8_9s r h6)
    (cut9_0_z_up r 3 4 h19)
    (cut9_8_z_up r 3 0 h23)
    (cut9_3_z_up r 3 8 h20)
    (cut9_4_z_up r 3 9 h22)
    (cut4_0_9_us r 4 h9)
    (cut4_8_9_us r 0 h7)
    (cut4_3_9_8s r h5)
    (cut4_9_z_us r 9 3 h13)

theorem seed24870 (r : Model) : Yes (asgn r) (seeds 24870) :=
  moveClause r 24870 (sparseMask 0x2500d101a604d904ea08b308f6096e09810b110c4d31bf31f331f5327b346734693865) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7008 r) rfl
  let h7 := neg h (eq7007 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq212 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_3_10_8s r h7)
    (cut0_9_10_us r 3 h10)
    (cut0_10_z_9s r 10 h9)
    (cut8_0_z_10p r 0 h14)
    (cut8_3_z_us r 0 8 h13)
    (cut8_9_z_up r 0 3 h17)
    (cut8_10_z_9p r 0)
    (cut3_0_8_10s r h6)
    (cut3_8_z_us r 8 0 h12)
    (cut3_9_8_us r 3 h8)
    (cut3_10_8_9s r h5)
    (cut9_0_z_10p r 3)
    (cut9_8_z_up r 3 0 h16)
    (cut9_3_z_up r 3 8 h15)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)

theorem seed24873 (r : Model) : Yes (asgn r) (seeds 24873) :=
  moveClause r 24873 (sparseMask 0x1ab041304d9052705d8087d08b3098509b509d009fd0b150c4d3097309d30cb30cd327d32ff38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_3_z_8s r 4 h12)
    (cut0_10_z_us r 4 3 h14)
    (cut0_4_z_10s r 4 h10)
    (cut8_0_z_us r 0 4 h18)
    (cut8_3_z_us r 0 8 h17)
    (cut8_10_z_up r 0 3 h20)
    (cut8_4_z_10p r 0 h19)
    (cut3_0_8_us r 4 h11)
    (cut3_8_z_us r 8 0 h15)
    (cut3_10_8_us r 3 h8)
    (cut3_4_8_10s r h6)
    (cut10_0_z_up r 3 4)
    (cut10_8_z_up r 3 0)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut4_0_10_us r 4 h9)
    (cut4_8_10_us r 0 h7)
    (cut4_3_10_8s r h5)
    (cut4_10_z_us r 10 3 h13)

theorem seed24876 (r : Model) : Yes (asgn r) (seeds 24876) :=
  moveClause r 24876 (sparseMask 0x3301ab041304d9062106be08b309bf09d00b150c4d30f531073109310f327d331f33213397386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6844 r) rfl
  let h9 := neg h (eq6843 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h14)
    (cut0_3_5_8s r h9)
    (cut0_10_5_us r 3 h12)
    (cut0_5_z_10s r 5 h13)
    (cut8_0_z_us r 0 5 h18)
    (cut8_3_z_us r 0 8 h17)
    (cut8_10_z_up r 0 3 h20)
    (cut8_5_z_10p r 0 h19)
    (cut3_0_8_5s r h8)
    (cut3_8_z_us r 8 0 h16)
    (cut3_10_8_us r 3 h10)
    (cut3_5_8_10s r h6)
    (cut10_0_z_up r 3 5)
    (cut10_8_z_up r 3 0)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut5_0_10_us r 5 h11)
    (cut5_8_10_us r 0 h7)
    (cut5_3_10_8s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed24880 (r : Model) : Yes (asgn r) (seeds 24880) :=
  moveClause r 24880 (sparseMask 0x4701ab041304c204d907c7084808b308ec09cd09d00b150c4d317331853187318d327d341f34213873) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_3_7_8s r h7)
    (cut0_10_7_us r 3 h10)
    (cut0_7_z_10s r 7 h11)
    (cut8_0_z_us r 0 7 h16)
    (cut8_3_z_us r 0 8 h15)
    (cut8_10_z_up r 0 3 h20)
    (cut8_7_z_10p r 0 h18)
    (cut3_0_8_7s r h6)
    (cut3_8_z_us r 8 0 h14)
    (cut3_10_8_us r 3 h8)
    (cut3_7_8_10s r h5)
    (cut10_0_z_up r 3 7)
    (cut10_8_z_up r 3 0)
    (cut10_3_z_up r 3 8)
    (cut10_7_z_up r 3 10)
    (cut7_0_10_us r 7 h9)
    (cut7_8_10_up r 0 h19)
    (cut7_3_10_8p r h17)
    (cut7_10_z_us r 10 3 h13)

theorem seed24882 (r : Model) : Yes (asgn r) (seeds 24882) :=
  moveClause r 24882 (sparseMask 0x5b01aa041304d908b3090f09d00b150c4d31b731f331f5327d346334653875) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 8 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_3_9_8s r h7)
    (cut0_10_9_us r 3 h9)
    (cut0_9_z_10s r 9 h10)
    (cut8_0_z_9p r 0 h14)
    (cut8_3_z_us r 0 8 h13)
    (cut8_10_z_up r 0 3 h15)
    (cut8_9_z_10p r 0)
    (cut3_0_8_9s r h6)
    (cut3_8_z_us r 8 0 h12)
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut10_0_z_up r 3 9)
    (cut10_8_z_up r 3 0)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed24883 (r : Model) : Yes (asgn r) (seeds 24883) :=
  moveClause r 24883 (sparseMask 0x6900a301ab0201022302c30315033103d1051b05db087d088f08a108c50a4f0a5f0b330c4d30c330c531973199319b319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6650 r) rfl
  let h6 := neg h (eq6649 r) rfl
  let h7 := neg h (eq6648 r) rfl
  let h8 := neg h (eq6647 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 4 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h14)
    (cut0_4_z_8s r 1 h10)
    (cut0_2_z_us r 1 4 h18)
    (cut0_1_z_us r 1 2 h21)
    (cut8_0_z_us r 0 1 h22)
    (cut8_4_z_us r 0 8 h15)
    (cut8_2_z_us r 0 4 h16)
    (cut8_1_z_us r 0 2 h19)
    (cut4_0_8_us r 1 h9)
    (cut4_8_z_us r 8 0 h11)
    (cut4_2_8_us r 4 h5)
    (cut4_1_8_us r 2 h6)
    (cut2_0_z_us r 4 1 h23)
    (cut2_8_z_us r 4 0 h12)
    (cut2_4_z_8s r 4 h7)
    (cut2_1_z_us r 4 2 h20)
    (cut1_0_z_us r 2 1 h24)
    (cut1_8_z_us r 2 0 h13)
    (cut1_4_z_8s r 2 h8)
    (cut1_2_z_us r 2 4 h17)

theorem seed24884 (r : Model) : Yes (asgn r) (seeds 24884) :=
  moveClause r 24884 (sparseMask 0x25010b01a603d105db08a108c50985099d09d00ab30b330c4d30ad30b33199319d31bf32e1346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_4_10_8s r h6)
    (cut0_2_10_us r 4 h12)
    (cut0_10_z_us r 10 2 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_4_z_us r 0 8 h17)
    (cut8_2_z_us r 0 4 h18)
    (cut8_10_z_up r 0 2 h20)
    (cut4_0_8_10s r h5)
    (cut4_8_z_us r 8 0 h15)
    (cut4_2_8_us r 4 h9)
    (cut4_10_8_us r 2 h7)
    (cut2_0_z_10s r 4 h11)
    (cut2_8_z_us r 4 0 h16)
    (cut2_4_z_8s r 4 h10)
    (cut2_10_z_us r 4 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut10_4_z_up r 2 8)
    (cut10_2_z_up r 2 4)

theorem seed24885 (r : Model) : Yes (asgn r) (seeds 24885) :=
  moveClause r 24885 (sparseMask 0x6900dd01ab0201024502c30423043f04d9051b05db087d088f08b308c50a4f0ac30b410c4d30c330c53197319b326b326d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6754 r) rfl
  let h6 := neg h (eq6753 r) rfl
  let h7 := neg h (eq6649 r) rfl
  let h8 := neg h (eq6647 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h14)
    (cut0_4_z_8s r 1 h10)
    (cut0_3_z_us r 1 4 h18)
    (cut0_1_z_us r 1 3 h21)
    (cut8_0_z_us r 0 1 h22)
    (cut8_4_z_us r 0 8 h15)
    (cut8_3_z_us r 0 4 h16)
    (cut8_1_z_us r 0 3 h19)
    (cut4_0_8_us r 1 h9)
    (cut4_8_z_us r 8 0 h11)
    (cut4_3_8_us r 4 h5)
    (cut4_1_8_us r 3 h7)
    (cut3_0_z_us r 4 1 h23)
    (cut3_8_z_us r 4 0 h12)
    (cut3_4_z_8s r 4 h6)
    (cut3_1_z_us r 4 3 h20)
    (cut1_0_z_us r 3 1 h24)
    (cut1_8_z_us r 3 0 h13)
    (cut1_4_z_8s r 3 h8)
    (cut1_3_z_us r 3 4 h17)

theorem seed24886 (r : Model) : Yes (asgn r) (seeds 24886) :=
  moveClause r 24886 (sparseMask 0x3d016d01ab04af04d9051b05db07030745079108b308c508e30af90b410c4d307f30853135326b326d32d732d933c133c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6925 r) rfl
  let h6 := neg h (eq6924 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 4 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h11)
    (cut0_4_6_8s r h6)
    (cut0_3_6_us r 4 h13)
    (cut0_6_z_us r 6 3 h19)
    (cut8_0_z_us r 0 6 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_3_z_us r 0 4 h21)
    (cut8_6_z_us r 0 3 h17)
    (cut4_0_8_6s r h5)
    (cut4_8_z_us r 8 0 h15)
    (cut4_3_8_us r 4 h9)
    (cut4_6_8_us r 3 h8)
    (cut3_0_z_6s r 4 h12)
    (cut3_8_z_us r 4 0 h16)
    (cut3_4_z_8s r 4 h10)
    (cut3_6_z_us r 4 3 h18)
    (cut6_0_z_us r 3 6 h24)
    (cut6_8_z_us r 3 0 h14)
    (cut6_4_z_8s r 3 h7)
    (cut6_3_z_us r 3 4 h22)

theorem seed24887 (r : Model) : Yes (asgn r) (seeds 24887) :=
  moveClause r 24887 (sparseMask 0x47018f01ab04c504d9051b05db07cb0807084b08b308c508ef0b030b410c4d308b30913173326b326d32db32dd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_4_7_8s r h6)
    (cut0_3_7_us r 4 h13)
    (cut0_7_z_us r 7 3 h19)
    (cut8_0_z_us r 0 7 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_3_z_us r 0 4 h21)
    (cut8_7_z_us r 0 3 h17)
    (cut4_0_8_7s r h5)
    (cut4_8_z_us r 8 0 h15)
    (cut4_3_8_us r 4 h9)
    (cut4_7_8_us r 3 h8)
    (cut3_0_z_7s r 4 h12)
    (cut3_8_z_us r 4 0 h16)
    (cut3_4_z_8s r 4 h10)
    (cut3_7_z_us r 4 3 h18)
    (cut7_0_z_us r 3 7 h24)
    (cut7_8_z_us r 3 0 h14)
    (cut7_4_z_8s r 3 h7)
    (cut7_3_z_us r 3 4 h22)

theorem seed24888 (r : Model) : Yes (asgn r) (seeds 24888) :=
  moveClause r 24888 (sparseMask 0x5b01aa01c004d904ea051b05db05ec08b308c508f60913093d096e0b110b410c4d30a330a931b7326b326d32df346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_4_9_8s r h6)
    (cut0_3_9_us r 4 h12)
    (cut0_9_z_us r 9 3 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_4_z_us r 0 8 h17)
    (cut8_3_z_us r 0 4 h18)
    (cut8_9_z_up r 0 3 h24)
    (cut4_0_8_9s r h5)
    (cut4_8_z_us r 8 0 h15)
    (cut4_3_8_us r 4 h8)
    (cut4_9_8_us r 3 h7)
    (cut3_0_z_9s r 4 h11)
    (cut3_8_z_us r 4 0 h16)
    (cut3_4_z_8s r 4 h9)
    (cut3_9_z_us r 4 3 h13)
    (cut9_0_z_up r 3 9 h20)
    (cut9_8_z_up r 3 0 h23)
    (cut9_4_z_up r 3 8 h22)
    (cut9_3_z_up r 3 4 h21)

theorem seed24889 (r : Model) : Yes (asgn r) (seeds 24889) :=
  moveClause r 24889 (sparseMask 0x6501a604d9051b05db08b308c5098509a909d00b150b410c4d30af30b531bf326b326d32e1346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_4_10_8s r h6)
    (cut0_3_10_us r 4 h12)
    (cut0_10_z_us r 10 3 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_4_z_us r 0 8 h17)
    (cut8_3_z_us r 0 4 h18)
    (cut8_10_z_up r 0 3 h20)
    (cut4_0_8_10s r h5)
    (cut4_8_z_us r 8 0 h15)
    (cut4_3_8_us r 4 h8)
    (cut4_10_8_us r 3 h7)
    (cut3_0_z_10s r 4 h11)
    (cut3_8_z_us r 4 0 h16)
    (cut3_4_z_8s r 4 h9)
    (cut3_10_z_us r 4 3 h13)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_4_z_up r 3 8)
    (cut10_3_z_up r 3 4)

theorem seed24890 (r : Model) : Yes (asgn r) (seeds 24890) :=
  moveClause r 24890 (sparseMask 0x14501ab02f3038f03d1051b05db0625065506c1087d08c508d509d10b4d0c4d3071307730c330c530f932d332d535673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6806 r) rfl
  let h8 := neg h (eq6805 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 8 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_4_z_8s r 2 h11)
    (cut0_5_z_us r 2 4 h19)
    (cut0_2_z_5s r 2 h13)
    (cut8_0_z_us r 0 2 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_5_z_us r 0 4 h17)
    (cut8_2_z_us r 0 5 h21)
    (cut4_0_8_us r 2 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_5_8_us r 4 h8)
    (cut4_2_8_5s r h5)
    (cut5_0_z_us r 4 2 h24)
    (cut5_8_z_us r 4 0 h14)
    (cut5_4_z_8s r 4 h7)
    (cut5_2_z_us r 4 5 h22)
    (cut2_0_5_us r 2 h12)
    (cut2_8_5_us r 0 h9)
    (cut2_4_5_8s r h6)
    (cut2_5_z_us r 5 4 h18)

theorem seed24891 (r : Model) : Yes (asgn r) (seeds 24891) :=
  moveClause r 24891 (sparseMask 0x47018f01ab051b05db06af06c107b1082d084b08c508d508ef0b4d0c4d30e930eb30f1317332d332d532dd342b342d35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_4_7_8s r h7)
    (cut0_5_7_us r 4 h14)
    (cut0_7_z_5s r 7 h13)
    (cut8_0_z_us r 0 7 h23)
    (cut8_4_z_us r 0 8 h22)
    (cut8_5_z_us r 0 4 h20)
    (cut8_7_z_us r 0 5 h18)
    (cut4_0_8_7s r h6)
    (cut4_8_z_us r 8 0 h17)
    (cut4_5_8_us r 4 h10)
    (cut4_7_8_5s r h5)
    (cut5_0_z_7s r 4 h12)
    (cut5_8_z_us r 4 0 h16)
    (cut5_4_z_8s r 4 h9)
    (cut5_7_z_us r 4 5 h19)
    (cut7_0_z_us r 5 7 h24)
    (cut7_8_z_us r 5 0 h15)
    (cut7_4_z_8s r 5 h8)
    (cut7_5_z_us r 5 4 h21)

theorem seed24892 (r : Model) : Yes (asgn r) (seeds 24892) :=
  moveClause r 24892 (sparseMask 0x16d01ab01e5029902c3051b05db070307190791087d08c508e30a4f0b590c4d307b308130c330c5313732d732d936153617) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7223 r) rfl
  let h6 := neg h (eq7222 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6599 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 4 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h16)
    (cut0_4_z_8s r 1 h11)
    (cut0_6_z_us r 1 4 h19)
    (cut0_1_z_6s r 1 h13)
    (cut8_0_z_us r 0 1 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_6_z_us r 0 4 h17)
    (cut8_1_z_us r 0 6 h21)
    (cut4_0_8_us r 1 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_6_8_us r 4 h8)
    (cut4_1_8_6s r h5)
    (cut6_0_z_us r 4 1 h24)
    (cut6_8_z_us r 4 0 h14)
    (cut6_4_z_8s r 4 h7)
    (cut6_1_z_us r 4 6 h22)
    (cut1_0_6_us r 1 h12)
    (cut1_8_6_us r 0 h9)
    (cut1_4_6_8s r h6)
    (cut1_6_z_us r 6 4 h18)

theorem seed24893 (r : Model) : Yes (asgn r) (seeds 24893) :=
  moveClause r 24893 (sparseMask 0x16d01ab040704af04d9051b05db070307450791087d08c508e309e90b590c4d307f308530c330c5324b32d732d936a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 4 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_4_z_8s r 3 h11)
    (cut0_6_z_us r 3 4 h19)
    (cut0_3_z_6s r 3 h13)
    (cut8_0_z_us r 0 3 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_6_z_us r 0 4 h17)
    (cut8_3_z_us r 0 6 h21)
    (cut4_0_8_us r 3 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_6_8_us r 4 h8)
    (cut4_3_8_6s r h5)
    (cut6_0_z_us r 4 3 h24)
    (cut6_8_z_us r 4 0 h14)
    (cut6_4_z_8s r 4 h7)
    (cut6_3_z_us r 4 6 h22)
    (cut3_0_6_us r 3 h12)
    (cut3_8_6_us r 0 h9)
    (cut3_4_6_8s r h6)
    (cut3_6_z_us r 6 4 h18)

theorem seed24894 (r : Model) : Yes (asgn r) (seeds 24894) :=
  moveClause r 24894 (sparseMask 0x47018f01ab051b05db0781079107b5083d084b08c508e308ef0b590c4d3129312b3131317332d732d932dd342b342d36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_4_7_8s r h7)
    (cut0_6_7_us r 4 h14)
    (cut0_7_z_6s r 7 h13)
    (cut8_0_z_us r 0 7 h23)
    (cut8_4_z_us r 0 8 h22)
    (cut8_6_z_us r 0 4 h20)
    (cut8_7_z_us r 0 6 h18)
    (cut4_0_8_7s r h6)
    (cut4_8_z_us r 8 0 h17)
    (cut4_6_8_us r 4 h10)
    (cut4_7_8_6s r h5)
    (cut6_0_z_7s r 4 h12)
    (cut6_8_z_us r 4 0 h16)
    (cut6_4_z_8s r 4 h9)
    (cut6_7_z_us r 4 6 h19)
    (cut7_0_z_us r 6 7 h24)
    (cut7_8_z_us r 6 0 h15)
    (cut7_4_z_8s r 6 h8)
    (cut7_6_z_us r 6 4 h21)

theorem seed24895 (r : Model) : Yes (asgn r) (seeds 24895) :=
  moveClause r 24895 (sparseMask 0x18f01ab01eb02af02c3051b05db07cb07df084b087d08c508ef0a4f0b630c4d3087308d30c330c5317532db32dd37173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7352 r) rfl
  let h6 := neg h (eq7351 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h16)
    (cut0_4_z_8s r 1 h11)
    (cut0_7_z_us r 1 4 h19)
    (cut0_1_z_7s r 1 h13)
    (cut8_0_z_us r 0 1 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_7_z_us r 0 4 h17)
    (cut8_1_z_us r 0 7 h21)
    (cut4_0_8_us r 1 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_7_8_us r 4 h8)
    (cut4_1_8_7s r h5)
    (cut7_0_z_us r 4 1 h24)
    (cut7_8_z_us r 4 0 h14)
    (cut7_4_z_8s r 4 h7)
    (cut7_1_z_us r 4 7 h22)
    (cut1_0_7_us r 1 h12)
    (cut1_8_7_us r 0 h9)
    (cut1_4_7_8s r h6)
    (cut1_7_z_us r 7 4 h18)

theorem seed24896 (r : Model) : Yes (asgn r) (seeds 24896) :=
  moveClause r 24896 (sparseMask 0x18f01ab02ff03bd03d1051b05db07cb07f3084b087d08c508ef09d10b630c4d3089308f30c330c5317732db32dd375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_4_z_8s r 2 h11)
    (cut0_7_z_us r 2 4 h19)
    (cut0_2_z_7s r 2 h13)
    (cut8_0_z_us r 0 2 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_7_z_us r 0 4 h17)
    (cut8_2_z_us r 0 7 h21)
    (cut4_0_8_us r 2 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_7_8_us r 4 h8)
    (cut4_2_8_7s r h5)
    (cut7_0_z_us r 4 2 h24)
    (cut7_8_z_us r 4 0 h14)
    (cut7_4_z_8s r 4 h7)
    (cut7_2_z_us r 4 7 h22)
    (cut2_0_7_us r 2 h12)
    (cut2_8_7_us r 0 h9)
    (cut2_4_7_8s r h6)
    (cut2_7_z_us r 7 4 h18)

theorem seed24897 (r : Model) : Yes (asgn r) (seeds 24897) :=
  moveClause r 24897 (sparseMask 0x18f01ab040d04c504d9051b05db07cb0807084b087d08c508ef09e90b630c4d308b309130c330c5326132db32dd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_4_z_8s r 3 h11)
    (cut0_7_z_us r 3 4 h19)
    (cut0_3_z_7s r 3 h13)
    (cut8_0_z_us r 0 3 h23)
    (cut8_4_z_us r 0 8 h20)
    (cut8_7_z_us r 0 4 h17)
    (cut8_3_z_us r 0 7 h21)
    (cut4_0_8_us r 3 h10)
    (cut4_8_z_us r 8 0 h15)
    (cut4_7_8_us r 4 h8)
    (cut4_3_8_7s r h5)
    (cut7_0_z_us r 4 3 h24)
    (cut7_8_z_us r 4 0 h14)
    (cut7_4_z_8s r 4 h7)
    (cut7_3_z_us r 4 7 h22)
    (cut3_0_7_us r 3 h12)
    (cut3_8_7_us r 0 h9)
    (cut3_4_7_8s r h6)
    (cut3_7_z_us r 7 4 h18)

theorem seed24898 (r : Model) : Yes (asgn r) (seeds 24898) :=
  moveClause r 24898 (sparseMask 0x33018f01ab051b05db060f06af06c1082d084b08c508ef0b630c4d30e930eb30f130f532db32dd33333335335737c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6854 r) rfl
  let h9 := neg h (eq6853 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_4_5_8s r h9)
    (cut0_7_5_us r 4 h14)
    (cut0_5_z_7s r 5 h15)
    (cut8_0_z_us r 0 5 h23)
    (cut8_4_z_us r 0 8 h22)
    (cut8_7_z_us r 0 4 h18)
    (cut8_5_z_us r 0 7 h20)
    (cut4_0_8_5s r h8)
    (cut4_8_z_us r 8 0 h17)
    (cut4_7_8_us r 4 h11)
    (cut4_5_8_7s r h6)
    (cut7_0_z_us r 4 5 h24)
    (cut7_8_z_us r 4 0 h16)
    (cut7_4_z_8s r 4 h10)
    (cut7_5_z_us r 4 7 h21)
    (cut5_0_7_us r 5 h13)
    (cut5_8_7_us r 0 h7)
    (cut5_4_7_8s r h5)
    (cut5_7_z_us r 7 4 h19)

theorem seed24899 (r : Model) : Yes (asgn r) (seeds 24899) :=
  moveClause r 24899 (sparseMask 0x3d018f01ab051b05db06ed07810791083d084b08c508ef0b630c4d3129312b3131313532db32dd33c133c333df37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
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
  fiveTest r.q 0 8 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h12)
    (cut0_4_6_8s r h9)
    (cut0_7_6_us r 4 h14)
    (cut0_6_z_7s r 6 h15)
    (cut8_0_z_us r 0 6 h23)
    (cut8_4_z_us r 0 8 h22)
    (cut8_7_z_us r 0 4 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut4_0_8_6s r h8)
    (cut4_8_z_us r 8 0 h17)
    (cut4_7_8_us r 4 h11)
    (cut4_6_8_7s r h6)
    (cut7_0_z_us r 4 6 h24)
    (cut7_8_z_us r 4 0 h16)
    (cut7_4_z_8s r 4 h10)
    (cut7_6_z_us r 4 7 h21)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut6_4_7_8s r h5)
    (cut6_7_z_us r 7 4 h19)

theorem seed24900 (r : Model) : Yes (asgn r) (seeds 24900) :=
  moveClause r 24900 (sparseMask 0x5b01aa01c0051b05db05ec084b085608c508ef08f609050969096e0b630c4d317b317d318331b732db32dd346b346d37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq7010 r) rfl
  let h7 := neg h (eq7009 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_4_9_8s r h7)
    (cut0_7_9_us r 4 h13)
    (cut0_9_z_7s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_4_z_us r 0 8 h18)
    (cut8_7_z_us r 0 4 h17)
    (cut8_9_z_up r 0 7 h24)
    (cut4_0_8_9s r h6)
    (cut4_8_z_us r 8 0 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h5)
    (cut7_0_z_9s r 4 h11)
    (cut7_8_z_us r 4 0 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h14)
    (cut9_0_z_up r 7 9 h20)
    (cut9_8_z_up r 7 0 h23)
    (cut9_4_z_up r 7 8 h21)
    (cut9_7_z_up r 7 4 h22)

theorem seed24901 (r : Model) : Yes (asgn r) (seeds 24901) :=
  moveClause r 24901 (sparseMask 0x6501a6051b05db084b08c508ef097909cd09d00b630c4d31853187318d31bf32db32dd346f347137cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_4_10_8s r h7)
    (cut0_7_10_us r 4 h13)
    (cut0_10_z_7s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_4_z_us r 0 8 h18)
    (cut8_7_z_us r 0 4 h17)
    (cut8_10_z_up r 0 7 h20)
    (cut4_0_8_10s r h6)
    (cut4_8_z_us r 8 0 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h5)
    (cut7_0_z_10s r 4 h11)
    (cut7_8_z_us r 4 0 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed24902 (r : Model) : Yes (asgn r) (seeds 24902) :=
  moveClause r 24902 (sparseMask 0x1ab01c001f702c202d4051b05db05ec087d08c508f609130921096e0a4f0b710c4d309f30a530c330c531ef32df38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h16)
    (cut0_4_z_8s r 1 h10)
    (cut0_9_z_us r 1 4 h14)
    (cut0_1_z_9s r 1 h12)
    (cut8_0_z_us r 0 1 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut8_1_z_9p r 0 h20)
    (cut4_0_8_us r 1 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut4_9_8_us r 4 h7)
    (cut4_1_8_9s r h5)
    (cut9_0_z_up r 4 1 h19)
    (cut9_8_z_up r 4 0 h23)
    (cut9_4_z_up r 4 8 h22)
    (cut9_1_z_up r 4 9 h21)
    (cut1_0_9_us r 1 h11)
    (cut1_8_9_us r 0 h8)
    (cut1_4_9_8s r h6)
    (cut1_9_z_us r 9 4 h13)

theorem seed24903 (r : Model) : Yes (asgn r) (seeds 24903) :=
  moveClause r 24903 (sparseMask 0x1ab01c0030b03d003e2051b05db05ec087d08c508f60913092f096e09d10b710c4d30a130a730c330c531f132df38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_4_z_8s r 2 h10)
    (cut0_9_z_us r 2 4 h14)
    (cut0_2_z_9s r 2 h12)
    (cut8_0_z_us r 0 2 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut8_2_z_9p r 0 h20)
    (cut4_0_8_us r 2 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut4_9_8_us r 4 h7)
    (cut4_2_8_9s r h5)
    (cut9_0_z_up r 4 2 h19)
    (cut9_8_z_up r 4 0 h23)
    (cut9_4_z_up r 4 8 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut2_0_9_us r 2 h11)
    (cut2_8_9_us r 0 h8)
    (cut2_4_9_8s r h6)
    (cut2_9_z_us r 9 4 h13)

theorem seed24906 (r : Model) : Yes (asgn r) (seeds 24906) :=
  moveClause r 24906 (sparseMask 0x3301ab01c0051b05db05ec061b06c006d008c508f60957096e0b710c4d30f530fd30ff310532df33333335338338773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6854 r) rfl
  let h9 := neg h (eq6853 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h14)
    (cut0_4_5_8s r h9)
    (cut0_9_5_us r 4 h12)
    (cut0_5_z_9s r 5 h13)
    (cut8_0_z_us r 0 5 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut8_5_z_9p r 0 h21)
    (cut4_0_8_5s r h8)
    (cut4_8_z_us r 8 0 h16)
    (cut4_9_8_us r 4 h10)
    (cut4_5_8_9s r h6)
    (cut9_0_z_up r 4 5 h19)
    (cut9_8_z_up r 4 0 h23)
    (cut9_4_z_up r 4 8 h20)
    (cut9_5_z_up r 4 9 h22)
    (cut5_0_9_us r 5 h11)
    (cut5_8_9_us r 0 h7)
    (cut5_4_9_8s r h5)
    (cut5_9_z_us r 9 4 h15)

theorem seed24909 (r : Model) : Yes (asgn r) (seeds 24909) :=
  moveClause r 24909 (sparseMask 0x3d01ab01c0051b05db05ec06f90790079e08c508f60961096e0b710c4d3135313d313f314532df33c133c333ff387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6925 r) rfl
  let h9 := neg h (eq6924 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h14)
    (cut0_4_6_8s r h9)
    (cut0_9_6_us r 4 h12)
    (cut0_6_z_9s r 6 h13)
    (cut8_0_z_us r 0 6 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut8_6_z_9p r 0 h21)
    (cut4_0_8_6s r h8)
    (cut4_8_z_us r 8 0 h16)
    (cut4_9_8_us r 4 h10)
    (cut4_6_8_9s r h6)
    (cut9_0_z_up r 4 6 h19)
    (cut9_8_z_up r 4 0 h23)
    (cut9_4_z_up r 4 8 h20)
    (cut9_6_z_up r 4 9 h22)
    (cut6_0_9_us r 6 h11)
    (cut6_8_9_us r 0 h7)
    (cut6_4_9_8s r h5)
    (cut6_9_z_us r 9 4 h15)

theorem seed24911 (r : Model) : Yes (asgn r) (seeds 24911) :=
  moveClause r 24911 (sparseMask 0x4701ab01c0051b05c605db05ec07c1084a085608c508ee08f60969096e0b710c4d3173317b317d318332df342b342d387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_4_7_8s r h7)
    (cut0_9_7_us r 4 h10)
    (cut0_7_z_9s r 7 h11)
    (cut8_0_z_us r 0 7 h16)
    (cut8_4_z_us r 0 8 h15)
    (cut8_9_z_up r 0 4 h24)
    (cut8_7_z_9p r 0 h20)
    (cut4_0_8_7s r h6)
    (cut4_8_z_us r 8 0 h14)
    (cut4_9_8_us r 4 h8)
    (cut4_7_8_9s r h5)
    (cut9_0_z_up r 4 7 h17)
    (cut9_8_z_up r 4 0 h23)
    (cut9_4_z_up r 4 8 h19)
    (cut9_7_z_up r 4 9 h21)
    (cut7_0_9_us r 7 h9)
    (cut7_8_9_up r 0 h22)
    (cut7_4_9_8p r h18)
    (cut7_9_z_us r 9 4 h13)

theorem seed24913 (r : Model) : Yes (asgn r) (seeds 24913) :=
  moveClause r 24913 (sparseMask 0x6501a6051b05db05ec08c508f6096e09810b710c4d31bf31f331f532df346f34713881) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq212 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_4_10_8s r h7)
    (cut0_9_10_us r 4 h10)
    (cut0_10_z_9s r 10 h9)
    (cut8_0_z_10p r 0 h14)
    (cut8_4_z_us r 0 8 h13)
    (cut8_9_z_up r 0 4 h17)
    (cut8_10_z_9p r 0)
    (cut4_0_8_10s r h6)
    (cut4_8_z_us r 8 0 h12)
    (cut4_9_8_us r 4 h8)
    (cut4_10_8_9s r h5)
    (cut9_0_z_10p r 4)
    (cut9_8_z_up r 4 0 h16)
    (cut9_4_z_up r 4 8 h15)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed24914 (r : Model) : Yes (asgn r) (seeds 24914) :=
  moveClause r 24914 (sparseMask 0x1ab01fd02c0051b05db087d08c50985099109d00a4f0b750c4d30ab30b130c330c5322332e1381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h16)
    (cut0_4_z_8s r 1 h10)
    (cut0_10_z_us r 1 4 h14)
    (cut0_1_z_10s r 1 h12)
    (cut8_0_z_us r 0 1 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut8_1_z_10p r 0 h19)
    (cut4_0_8_us r 1 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut4_10_8_us r 4 h7)
    (cut4_1_8_10s r h5)
    (cut10_0_z_up r 4 1)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)
    (cut10_1_z_up r 4 10)
    (cut1_0_10_us r 1 h11)
    (cut1_8_10_us r 0 h8)
    (cut1_4_10_8s r h6)
    (cut1_10_z_us r 10 4 h13)

theorem seed24915 (r : Model) : Yes (asgn r) (seeds 24915) :=
  moveClause r 24915 (sparseMask 0x1ab031103ce051b05db087d08c50985099d09d009d10b750c4d30ad30b330c330c5322532e138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_4_z_8s r 2 h10)
    (cut0_10_z_us r 2 4 h14)
    (cut0_2_z_10s r 2 h12)
    (cut8_0_z_us r 0 2 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut8_2_z_10p r 0 h19)
    (cut4_0_8_us r 2 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut4_10_8_us r 4 h7)
    (cut4_2_8_10s r h5)
    (cut10_0_z_up r 4 2)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h11)
    (cut2_8_10_us r 0 h8)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h13)

theorem seed24920 (r : Model) : Yes (asgn r) (seeds 24920) :=
  moveClause r 24920 (sparseMask 0x3d01ab051b05db06ff078e08c509c709d00b750c4d313531473149314f32e133c133c3340d38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6925 r) rfl
  let h9 := neg h (eq6924 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h14)
    (cut0_4_6_8s r h9)
    (cut0_10_6_us r 4 h12)
    (cut0_6_z_10s r 6 h13)
    (cut8_0_z_us r 0 6 h18)
    (cut8_4_z_us r 0 8 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut8_6_z_10p r 0 h19)
    (cut4_0_8_6s r h8)
    (cut4_8_z_us r 8 0 h16)
    (cut4_10_8_us r 4 h10)
    (cut4_6_8_10s r h6)
    (cut10_0_z_up r 4 6)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut6_0_10_us r 6 h11)
    (cut6_8_10_us r 0 h7)
    (cut6_4_10_8s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed24922 (r : Model) : Yes (asgn r) (seeds 24922) :=
  moveClause r 24922 (sparseMask 0x4701ab051b05c405db07c7084808c508ec09cd09d00b750c4d317331853187318d32e1342b342d388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_4_7_8s r h7)
    (cut0_10_7_us r 4 h10)
    (cut0_7_z_10s r 7 h11)
    (cut8_0_z_us r 0 7 h16)
    (cut8_4_z_us r 0 8 h15)
    (cut8_10_z_up r 0 4 h20)
    (cut8_7_z_10p r 0 h18)
    (cut4_0_8_7s r h6)
    (cut4_8_z_us r 8 0 h14)
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut10_0_z_up r 4 7)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_0_10_us r 7 h9)
    (cut7_8_10_up r 0 h19)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h13)

theorem seed24924 (r : Model) : Yes (asgn r) (seeds 24924) :=
  moveClause r 24924 (sparseMask 0x5b01aa051b05db08c5090f09d00b750c4d31b731f331f532e1346b346d388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7010 r) rfl
  let h7 := neg h (eq7009 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_4_9_8s r h7)
    (cut0_10_9_us r 4 h9)
    (cut0_9_z_10s r 9 h10)
    (cut8_0_z_9p r 0 h14)
    (cut8_4_z_us r 0 8 h13)
    (cut8_10_z_up r 0 4 h15)
    (cut8_9_z_10p r 0)
    (cut4_0_8_9s r h6)
    (cut4_8_z_us r 8 0 h12)
    (cut4_10_8_us r 4 h8)
    (cut4_9_8_10s r h5)
    (cut10_0_z_up r 4 9)
    (cut10_8_z_up r 4 0)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed24925 (r : Model) : Yes (asgn r) (seeds 24925) :=
  moveClause r 24925 (sparseMask 0x6901ab020102c3040104d9061506c1087d088f08d50a4f0ac30c4d3073307930cf30d330f330fb319f31a33237326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 5 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_5_z_8s r 1 h11)
    (cut0_3_z_5s r 1 h15)
    (cut0_1_z_us r 1 3 h22)
    (cut8_0_z_us r 0 1 h23)
    (cut8_5_z_us r 0 8 h19)
    (cut8_3_z_us r 0 5 h20)
    (cut8_1_z_us r 0 3 h21)
    (cut5_0_8_us r 1 h10)
    (cut5_8_z_us r 8 0 h16)
    (cut5_3_8_us r 5 h5)
    (cut5_1_8_us r 3 h8)
    (cut3_0_5_us r 1 h14)
    (cut3_8_5_us r 0 h7)
    (cut3_5_z_8s r 5 h6)
    (cut3_1_5_us r 3 h12)
    (cut1_0_z_us r 3 1 h24)
    (cut1_8_z_us r 3 0 h17)
    (cut1_5_z_8s r 3 h9)
    (cut1_3_z_5s r 3 h13)

theorem seed24926 (r : Model) : Yes (asgn r) (seeds 24926) :=
  moveClause r 24926 (sparseMask 0xa301ab031503d1050905db061506c1087d08a108d509d10b330c4d30b730b930d930dd30f330fb31a131a532b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 8 5 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_5_z_8s r 2 h11)
    (cut0_4_z_5s r 2 h15)
    (cut0_2_z_us r 2 4 h22)
    (cut8_0_z_us r 0 2 h23)
    (cut8_5_z_us r 0 8 h19)
    (cut8_4_z_us r 0 5 h20)
    (cut8_2_z_us r 0 4 h21)
    (cut5_0_8_us r 2 h10)
    (cut5_8_z_us r 8 0 h16)
    (cut5_4_8_us r 5 h5)
    (cut5_2_8_us r 4 h8)
    (cut4_0_5_us r 2 h14)
    (cut4_8_5_us r 0 h7)
    (cut4_5_z_8s r 5 h6)
    (cut4_2_5_us r 4 h12)
    (cut2_0_z_us r 4 2 h24)
    (cut2_8_z_us r 4 0 h17)
    (cut2_5_z_8s r 4 h9)
    (cut2_4_z_5s r 4 h13)

theorem seed24927 (r : Model) : Yes (asgn r) (seeds 24927) :=
  moveClause r 24927 (sparseMask 0xdd01ab042304d9050905db061506c1087d08b308d509e90b410c4d30b730b930f330fb322f3231326f327132b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 8 5 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_5_z_8s r 3 h13)
    (cut0_4_z_5s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut8_0_z_us r 0 3 h23)
    (cut8_5_z_us r 0 8 h19)
    (cut8_4_z_us r 0 5 h20)
    (cut8_3_z_us r 0 4 h21)
    (cut5_0_8_us r 3 h12)
    (cut5_8_z_us r 8 0 h16)
    (cut5_4_8_us r 5 h5)
    (cut5_3_8_us r 4 h8)
    (cut4_0_5_us r 3 h14)
    (cut4_8_5_us r 0 h7)
    (cut4_5_z_8s r 5 h6)
    (cut4_3_5_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_8_z_us r 4 0 h17)
    (cut3_5_z_8s r 4 h9)
    (cut3_4_z_5s r 4 h11)

theorem seed24928 (r : Model) : Yes (asgn r) (seeds 24928) :=
  moveClause r 24928 (sparseMask 0x3d016d01ab050905b105db061506c10703079108d508e30b590c4d313532af32b332d332d5332b332d3363336533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6850 r) rfl
  let h10 := neg h (eq6849 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq6598 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 5 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h15)
    (cut0_5_6_8s r h6)
    (cut0_4_6_5s r h10)
    (cut0_6_z_us r 6 4 h19)
    (cut8_0_z_us r 0 6 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_4_z_us r 0 5 h21)
    (cut8_6_z_us r 0 4 h18)
    (cut5_0_8_6s r h5)
    (cut5_8_z_us r 8 0 h17)
    (cut5_4_8_us r 5 h11)
    (cut5_6_8_us r 4 h8)
    (cut4_0_5_6s r h9)
    (cut4_8_5_us r 0 h13)
    (cut4_5_z_8s r 5 h12)
    (cut4_6_5_us r 4 h14)
    (cut6_0_z_us r 4 6 h24)
    (cut6_8_z_us r 4 0 h16)
    (cut6_5_z_8s r 4 h7)
    (cut6_4_z_us r 4 5 h22)

theorem seed24929 (r : Model) : Yes (asgn r) (seeds 24929) :=
  moveClause r 24929 (sparseMask 0x47018f01ab050905c705db061506c107cb084b08d508ef0b630c4d317332b132b332d332d5332f33313369336b34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6852 r) rfl
  let h10 := neg h (eq6851 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h15)
    (cut0_5_7_8s r h6)
    (cut0_4_7_5s r h10)
    (cut0_7_z_us r 7 4 h19)
    (cut8_0_z_us r 0 7 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_4_z_us r 0 5 h21)
    (cut8_7_z_us r 0 4 h18)
    (cut5_0_8_7s r h5)
    (cut5_8_z_us r 8 0 h17)
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h8)
    (cut4_0_5_7s r h9)
    (cut4_8_5_us r 0 h13)
    (cut4_5_z_8s r 5 h12)
    (cut4_7_5_us r 4 h14)
    (cut7_0_z_us r 4 7 h24)
    (cut7_8_z_us r 4 0 h16)
    (cut7_5_z_8s r 4 h7)
    (cut7_4_z_us r 4 5 h22)

theorem seed24930 (r : Model) : Yes (asgn r) (seeds 24930) :=
  moveClause r 24930 (sparseMask 0x5b01aa01c0050905db05ec061506c106d008d508f60913096e0b710c4d31b732b332b532d332d533373339336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h14)
    (cut0_5_9_8s r h6)
    (cut0_4_9_5s r h9)
    (cut0_9_z_us r 9 4 h15)
    (cut8_0_z_9p r 0 h19)
    (cut8_5_z_us r 0 8 h17)
    (cut8_4_z_us r 0 5 h18)
    (cut8_9_z_up r 0 4 h24)
    (cut5_0_8_9s r h5)
    (cut5_8_z_us r 8 0 h16)
    (cut5_4_8_us r 5 h10)
    (cut5_9_8_us r 4 h7)
    (cut4_0_5_9s r h8)
    (cut4_8_5_us r 0 h13)
    (cut4_5_z_8s r 5 h11)
    (cut4_9_5_us r 4 h12)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_5_z_up r 4 8 h22)
    (cut9_4_z_up r 4 5 h21)

theorem seed24931 (r : Model) : Yes (asgn r) (seeds 24931) :=
  moveClause r 24931 (sparseMask 0x16d01ab01e5029902c3061506c106e70791087d08d508e30a4f0c4d307b308130e130e330f330fb3137336333653619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6599 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6557 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 5 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_5_z_8s r 1 h11)
    (cut0_6_z_5s r 1 h13)
    (cut0_1_z_6s r 1 h15)
    (cut8_0_z_us r 0 1 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_6_z_us r 0 5 h19)
    (cut8_1_z_us r 0 6 h21)
    (cut5_0_8_us r 1 h10)
    (cut5_8_z_us r 8 0 h17)
    (cut5_6_8_us r 5 h8)
    (cut5_1_8_6s r h5)
    (cut6_0_z_us r 5 1 h24)
    (cut6_8_z_us r 5 0 h16)
    (cut6_5_z_8s r 5 h7)
    (cut6_1_z_us r 5 6 h22)
    (cut1_0_6_us r 1 h14)
    (cut1_8_6_us r 0 h9)
    (cut1_5_6_8s r h6)
    (cut1_6_z_5s r 6 h12)

theorem seed24932 (r : Model) : Yes (asgn r) (seeds 24932) :=
  moveClause r 24932 (sparseMask 0x16d01ab040704af04d9061506c106e70791087d08d508e309e90c4d307f308530e130f330fb3233324b3363336536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_5_z_8s r 3 h12)
    (cut0_6_z_5s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut8_0_z_us r 0 3 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_6_z_us r 0 5 h19)
    (cut8_3_z_us r 0 6 h21)
    (cut5_0_8_us r 3 h11)
    (cut5_8_z_us r 8 0 h17)
    (cut5_6_8_us r 5 h8)
    (cut5_3_8_6s r h5)
    (cut6_0_z_us r 5 3 h24)
    (cut6_8_z_us r 5 0 h16)
    (cut6_5_z_8s r 5 h7)
    (cut6_3_z_us r 5 6 h22)
    (cut3_0_6_us r 3 h14)
    (cut3_8_6_us r 0 h9)
    (cut3_5_6_8s r h6)
    (cut3_6_z_5s r 6 h10)

theorem seed24933 (r : Model) : Yes (asgn r) (seeds 24933) :=
  moveClause r 24933 (sparseMask 0x47018f01ab061506c106e70781079107b5083d084b08d508e308ef0c4d312b31313173333f33633365336b3437343936fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6859 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_5_7_8s r h7)
    (cut0_6_7_5s r h11)
    (cut0_7_z_6s r 7 h14)
    (cut8_0_z_us r 0 7 h23)
    (cut8_5_z_us r 0 8 h22)
    (cut8_6_z_us r 0 5 h20)
    (cut8_7_z_us r 0 6 h18)
    (cut5_0_8_7s r h6)
    (cut5_8_z_us r 8 0 h17)
    (cut5_6_8_us r 5 h10)
    (cut5_7_8_6s r h5)
    (cut6_0_z_7s r 5 h13)
    (cut6_8_z_us r 5 0 h16)
    (cut6_5_z_8s r 5 h9)
    (cut6_7_z_us r 5 6 h19)
    (cut7_0_z_us r 6 7 h24)
    (cut7_8_z_us r 6 0 h15)
    (cut7_5_z_8s r 6 h8)
    (cut7_6_z_us r 6 5 h21)

theorem seed24934 (r : Model) : Yes (asgn r) (seeds 24934) :=
  moveClause r 24934 (sparseMask 0x18f01ab01eb02af02c3061506c107b1084b087d08d508ef0a4f0c4d3087308d30eb30ed30f330fb31753369336b371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6562 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_5_z_8s r 1 h11)
    (cut0_7_z_5s r 1 h13)
    (cut0_1_z_7s r 1 h15)
    (cut8_0_z_us r 0 1 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_1_z_us r 0 7 h21)
    (cut5_0_8_us r 1 h10)
    (cut5_8_z_us r 8 0 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_1_8_7s r h5)
    (cut7_0_z_us r 5 1 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_1_z_us r 5 7 h22)
    (cut1_0_7_us r 1 h14)
    (cut1_8_7_us r 0 h9)
    (cut1_5_7_8s r h6)
    (cut1_7_z_5s r 7 h12)

theorem seed24935 (r : Model) : Yes (asgn r) (seeds 24935) :=
  moveClause r 24935 (sparseMask 0x18f01ab02ff03bd03d1061506c107b1084b087d08d508ef09d10c4d3089308f30eb30ef30f330fb31773369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_5_z_8s r 2 h11)
    (cut0_7_z_5s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut8_0_z_us r 0 2 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_2_z_us r 0 7 h21)
    (cut5_0_8_us r 2 h10)
    (cut5_8_z_us r 8 0 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_2_8_7s r h5)
    (cut7_0_z_us r 5 2 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_2_z_us r 5 7 h22)
    (cut2_0_7_us r 2 h14)
    (cut2_8_7_us r 0 h9)
    (cut2_5_7_8s r h6)
    (cut2_7_z_5s r 7 h12)

theorem seed24936 (r : Model) : Yes (asgn r) (seeds 24936) :=
  moveClause r 24936 (sparseMask 0x18f01ab040d04c504d9061506c107b1084b087d08d508ef09e90c4d308b309130eb30f330fb323532613369336b37973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_5_z_8s r 3 h12)
    (cut0_7_z_5s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut8_0_z_us r 0 3 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_3_z_us r 0 7 h21)
    (cut5_0_8_us r 3 h11)
    (cut5_8_z_us r 8 0 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_3_8_7s r h5)
    (cut7_0_z_us r 5 3 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_3_z_us r 5 7 h22)
    (cut3_0_7_us r 3 h14)
    (cut3_8_7_us r 0 h9)
    (cut3_5_7_8s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed24937 (r : Model) : Yes (asgn r) (seeds 24937) :=
  moveClause r 24937 (sparseMask 0x18f01ab051505c705db061506c107b1084b087d08d508ef09fd0c4d30bf30c130eb30f330fb32b132cd3369336b37c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h18)
    (cut0_5_z_8s r 4 h12)
    (cut0_7_z_5s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut8_0_z_us r 0 4 h23)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_4_z_us r 0 7 h21)
    (cut5_0_8_us r 4 h11)
    (cut5_8_z_us r 8 0 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_4_8_7s r h5)
    (cut7_0_z_us r 5 4 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_4_z_us r 5 7 h22)
    (cut4_0_7_us r 4 h14)
    (cut4_8_7_us r 0 h9)
    (cut4_5_7_8s r h6)
    (cut4_7_z_5s r 7 h10)

theorem seed24938 (r : Model) : Yes (asgn r) (seeds 24938) :=
  moveClause r 24938 (sparseMask 0x3d018f01ab061506c106ed0781079107b1083d084b08d508ef0c4d312931313135334f3369336b33d133d333df37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h13)
    (cut0_5_6_8s r h9)
    (cut0_7_6_5s r h12)
    (cut0_6_z_7s r 6 h15)
    (cut8_0_z_us r 0 6 h23)
    (cut8_5_z_us r 0 8 h22)
    (cut8_7_z_us r 0 5 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut5_0_8_6s r h8)
    (cut5_8_z_us r 8 0 h17)
    (cut5_7_8_us r 5 h11)
    (cut5_6_8_7s r h6)
    (cut7_0_z_us r 5 6 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut7_5_z_8s r 5 h10)
    (cut7_6_z_us r 5 7 h21)
    (cut6_0_7_us r 6 h14)
    (cut6_8_7_us r 0 h7)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h19)

theorem seed24939 (r : Model) : Yes (asgn r) (seeds 24939) :=
  moveClause r 24939 (sparseMask 0x5b01aa01c0061506c106d007b1084b085608d508ef08f609050969096e0c4d317d318331b733593369336b3473347537eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6872 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6634 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_5_9_8s r h7)
    (cut0_7_9_5s r h10)
    (cut0_9_z_7s r 9 h13)
    (cut8_0_z_9p r 0 h19)
    (cut8_5_z_us r 0 8 h18)
    (cut8_7_z_us r 0 5 h17)
    (cut8_9_z_up r 0 7 h24)
    (cut5_0_8_9s r h6)
    (cut5_8_z_us r 8 0 h16)
    (cut5_7_8_us r 5 h9)
    (cut5_9_8_7s r h5)
    (cut7_0_z_9s r 5 h12)
    (cut7_8_z_us r 5 0 h15)
    (cut7_5_z_8s r 5 h8)
    (cut7_9_z_us r 5 7 h14)
    (cut9_0_z_up r 7 9 h20)
    (cut9_8_z_up r 7 0 h23)
    (cut9_5_z_up r 7 8 h21)
    (cut9_7_z_up r 7 5 h22)

theorem seed24940 (r : Model) : Yes (asgn r) (seeds 24940) :=
  moveClause r 24940 (sparseMask 0x6501a6061506c107b1084b08d508ef097909cd09d00c4d3187318d31bf335d3369336b3477347937ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6874 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6639 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_5_10_8s r h7)
    (cut0_7_10_5s r h10)
    (cut0_10_z_7s r 10 h13)
    (cut8_0_z_10p r 0 h19)
    (cut8_5_z_us r 0 8 h18)
    (cut8_7_z_us r 0 5 h17)
    (cut8_10_z_up r 0 7 h20)
    (cut5_0_8_10s r h6)
    (cut5_8_z_us r 8 0 h16)
    (cut5_7_8_us r 5 h9)
    (cut5_10_8_7s r h5)
    (cut7_0_z_10s r 5 h12)
    (cut7_8_z_us r 5 0 h15)
    (cut7_5_z_8s r 5 h8)
    (cut7_10_z_us r 5 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)

theorem seed24941 (r : Model) : Yes (asgn r) (seeds 24941) :=
  moveClause r 24941 (sparseMask 0x1ab01c001f702c202d4061506c106d0087d08d508f608fd096e0a4f0c4d309f30a530f330fb30ff310131ef336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6572 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6526 r) rfl
  let h14 := neg h (eq6523 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h16)
    (cut0_5_z_8s r 1 h12)
    (cut0_9_z_5s r 1 h10)
    (cut0_1_z_9s r 1 h14)
    (cut8_0_z_us r 0 1 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut8_1_z_9p r 0 h20)
    (cut5_0_8_us r 1 h11)
    (cut5_8_z_us r 8 0 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_1_8_9s r h5)
    (cut9_0_z_up r 5 1 h19)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_1_z_up r 5 9 h21)
    (cut1_0_9_us r 1 h13)
    (cut1_8_9_us r 0 h8)
    (cut1_5_9_8s r h6)
    (cut1_9_z_5s r 9 h9)

theorem seed24942 (r : Model) : Yes (asgn r) (seeds 24942) :=
  moveClause r 24942 (sparseMask 0x1ab01c0030b03d003e2061506c106d0087d08d508f608fd096e09d10c4d30a130a730f330fb30ff310331f1336f38373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6573 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_5_z_8s r 2 h12)
    (cut0_9_z_5s r 2 h10)
    (cut0_2_z_9s r 2 h14)
    (cut8_0_z_us r 0 2 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut8_2_z_9p r 0 h20)
    (cut5_0_8_us r 2 h11)
    (cut5_8_z_us r 8 0 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_2_8_9s r h5)
    (cut9_0_z_up r 5 2 h19)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_2_z_up r 5 9 h21)
    (cut2_0_9_us r 2 h13)
    (cut2_8_9_us r 0 h8)
    (cut2_5_9_8s r h6)
    (cut2_9_z_5s r 9 h9)

theorem seed24943 (r : Model) : Yes (asgn r) (seeds 24943) :=
  moveClause r 24943 (sparseMask 0x1ab01c0041904d804ea061506c106d0087d08d508f608fd096e09e90c4d30a330a930f330fb30ff32393293336f385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_5_z_8s r 3 h12)
    (cut0_9_z_5s r 3 h10)
    (cut0_3_z_9s r 3 h14)
    (cut8_0_z_us r 0 3 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut8_3_z_9p r 0 h20)
    (cut5_0_8_us r 3 h11)
    (cut5_8_z_us r 8 0 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_3_8_9s r h5)
    (cut9_0_z_up r 5 3 h19)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_3_z_up r 5 9 h21)
    (cut3_0_9_us r 3 h13)
    (cut3_8_9_us r 0 h8)
    (cut3_5_9_8s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed24944 (r : Model) : Yes (asgn r) (seeds 24944) :=
  moveClause r 24944 (sparseMask 0x1ab01c0052105da05ec061506c106d0087d08d508f608fd096e09fd0c4d30c730c930f330fb30ff32b532ef336f38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_5_z_8s r 4 h12)
    (cut0_9_z_5s r 4 h10)
    (cut0_4_z_9s r 4 h14)
    (cut8_0_z_us r 0 4 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut8_4_z_9p r 0 h20)
    (cut5_0_8_us r 4 h11)
    (cut5_8_z_us r 8 0 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_4_8_9s r h5)
    (cut9_0_z_up r 5 4 h19)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut4_0_9_us r 4 h13)
    (cut4_8_9_us r 0 h8)
    (cut4_5_9_8s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed24947 (r : Model) : Yes (asgn r) (seeds 24947) :=
  moveClause r 24947 (sparseMask 0x3d01ab01c0061506c106d006f90790079e08d508f608fd0961096e0c4d3135313d3145336f337533d133d333ff388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6886 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h14)
    (cut0_5_6_8s r h9)
    (cut0_9_6_5s r h10)
    (cut0_6_z_9s r 6 h13)
    (cut8_0_z_us r 0 6 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_9_z_up r 0 5 h24)
    (cut8_6_z_9p r 0 h21)
    (cut5_0_8_6s r h8)
    (cut5_8_z_us r 8 0 h16)
    (cut5_9_8_us r 5 h11)
    (cut5_6_8_9s r h6)
    (cut9_0_z_up r 5 6 h19)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h20)
    (cut9_6_z_up r 5 9 h22)
    (cut6_0_9_us r 6 h12)
    (cut6_8_9_us r 0 h7)
    (cut6_5_9_8s r h5)
    (cut6_9_z_us r 9 5 h15)

theorem seed24949 (r : Model) : Yes (asgn r) (seeds 24949) :=
  moveClause r 24949 (sparseMask 0x4701ab01c0061506ae06c106d007c1084a085608d508ee08f608fd0969096e0c4d3173317b3183336f337b343734393893) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6889 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_5_7_8s r h7)
    (cut0_9_7_5s r h8)
    (cut0_7_z_9s r 7 h11)
    (cut8_0_z_us r 0 7 h16)
    (cut8_5_z_us r 0 8 h15)
    (cut8_9_z_up r 0 5 h24)
    (cut8_7_z_9p r 0 h20)
    (cut5_0_8_7s r h6)
    (cut5_8_z_us r 8 0 h14)
    (cut5_9_8_us r 5 h9)
    (cut5_7_8_9s r h5)
    (cut9_0_z_up r 5 7 h17)
    (cut9_8_z_up r 5 0 h23)
    (cut9_5_z_up r 5 8 h19)
    (cut9_7_z_up r 5 9 h21)
    (cut7_0_9_us r 7 h10)
    (cut7_8_9_up r 0 h22)
    (cut7_5_9_8p r h18)
    (cut7_9_z_us r 9 5 h13)

theorem seed24951 (r : Model) : Yes (asgn r) (seeds 24951) :=
  moveClause r 24951 (sparseMask 0x25013901a606c106d008d508f608fd096e09810c4d31bf31f5336f3385347734793895) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6894 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq212 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 5 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_5_10_8s r h7)
    (cut0_9_10_5s r h8)
    (cut0_10_z_9s r 10 h10)
    (cut8_0_z_10p r 0 h14)
    (cut8_5_z_us r 0 8 h13)
    (cut8_9_z_up r 0 5 h17)
    (cut8_10_z_9p r 0)
    (cut5_0_8_10s r h6)
    (cut5_8_z_us r 8 0 h12)
    (cut5_9_8_us r 5 h9)
    (cut5_10_8_9s r h5)
    (cut9_0_z_10p r 5)
    (cut9_8_z_up r 5 0 h16)
    (cut9_5_z_up r 5 8 h15)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)

theorem seed24954 (r : Model) : Yes (asgn r) (seeds 24954) :=
  moveClause r 24954 (sparseMask 0x3d01ab061506c106ff078e08d5097109c709d00c4d31353147314f3373338933d133d3340d38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6896 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h14)
    (cut0_5_6_8s r h9)
    (cut0_10_6_5s r h10)
    (cut0_6_z_10s r 6 h13)
    (cut8_0_z_us r 0 6 h18)
    (cut8_5_z_us r 0 8 h17)
    (cut8_10_z_up r 0 5 h20)
    (cut8_6_z_10p r 0 h19)
    (cut5_0_8_6s r h8)
    (cut5_8_z_us r 8 0 h16)
    (cut5_10_8_us r 5 h11)
    (cut5_6_8_10s r h6)
    (cut10_0_z_up r 5 6)
    (cut10_8_z_up r 5 0)
    (cut10_5_z_up r 5 8)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h12)
    (cut6_8_10_us r 0 h7)
    (cut6_5_10_8s r h5)
    (cut6_10_z_us r 10 5 h15)

theorem seed24956 (r : Model) : Yes (asgn r) (seeds 24956) :=
  moveClause r 24956 (sparseMask 0x4701ab061506ac06c107c7084808d508ec097109cd09d00c4d31733185318d3373338f34373439389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6899 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_5_7_8s r h7)
    (cut0_10_7_5s r h8)
    (cut0_7_z_10s r 7 h11)
    (cut8_0_z_us r 0 7 h16)
    (cut8_5_z_us r 0 8 h15)
    (cut8_10_z_up r 0 5 h20)
    (cut8_7_z_10p r 0 h18)
    (cut5_0_8_7s r h6)
    (cut5_8_z_us r 8 0 h14)
    (cut5_10_8_us r 5 h9)
    (cut5_7_8_10s r h5)
    (cut10_0_z_up r 5 7)
    (cut10_8_z_up r 5 0)
    (cut10_5_z_up r 5 8)
    (cut10_7_z_up r 5 10)
    (cut7_0_10_us r 7 h10)
    (cut7_8_10_up r 0 h19)
    (cut7_5_10_8p r h17)
    (cut7_10_z_us r 10 5 h13)

theorem seed24958 (r : Model) : Yes (asgn r) (seeds 24958) :=
  moveClause r 24958 (sparseMask 0x5b01aa061506c108d5090f097109d00c4d31b731f33373339934733475389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6904 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_5_9_8s r h7)
    (cut0_10_9_5s r h8)
    (cut0_9_z_10s r 9 h10)
    (cut8_0_z_9p r 0 h14)
    (cut8_5_z_us r 0 8 h13)
    (cut8_10_z_up r 0 5 h15)
    (cut8_9_z_10p r 0)
    (cut5_0_8_9s r h6)
    (cut5_8_z_us r 8 0 h12)
    (cut5_10_8_us r 5 h9)
    (cut5_9_8_10s r h5)
    (cut10_0_z_up r 5 9)
    (cut10_8_z_up r 5 0)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)

theorem seed24959 (r : Model) : Yes (asgn r) (seeds 24959) :=
  moveClause r 24959 (sparseMask 0xa301ab031503d1050f05db06f30791087d08a108e309d10b330c4d30bb30bd311b311f3133313b31a931ad32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 8 6 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_6_z_8s r 2 h11)
    (cut0_4_z_6s r 2 h15)
    (cut0_2_z_us r 2 4 h22)
    (cut8_0_z_us r 0 2 h23)
    (cut8_6_z_us r 0 8 h19)
    (cut8_4_z_us r 0 6 h20)
    (cut8_2_z_us r 0 4 h21)
    (cut6_0_8_us r 2 h10)
    (cut6_8_z_us r 8 0 h16)
    (cut6_4_8_us r 6 h5)
    (cut6_2_8_us r 4 h8)
    (cut4_0_6_us r 2 h14)
    (cut4_8_6_us r 0 h7)
    (cut4_6_z_8s r 6 h6)
    (cut4_2_6_us r 4 h12)
    (cut2_0_z_us r 4 2 h24)
    (cut2_8_z_us r 4 0 h17)
    (cut2_6_z_8s r 4 h9)
    (cut2_4_z_6s r 4 h13)

end ElevenFiveSAT
