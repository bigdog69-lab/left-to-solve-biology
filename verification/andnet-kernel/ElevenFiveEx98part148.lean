import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23680 (r : Model) : Yes (asgn r) (seeds 23680) :=
  moveClause r 23680 (sparseMask 0x11701c001fd052b05ec0913094b09810a4f0b230b7130ab30b131f531f732033207322732f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h15)
    (cut0_9_z_us r 1 4 h14)
    (cut0_10_z_9s r 1 h10)
    (cut0_1_z_10s r 1 h12)
    (cut4_0_z_us r 0 1 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut4_10_z_9s r 0 h5)
    (cut4_1_z_10s r 0 h7)
    (cut9_0_z_up r 4 1 h17)
    (cut9_4_z_up r 4 0 h18)
    (cut9_10_z_up r 4 9)
    (cut9_1_z_10p r 4)
    (cut10_0_z_up r 9 1)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_1_z_up r 9 10)
    (cut1_0_10_us r 1 h11)
    (cut1_4_10_us r 0 h8)
    (cut1_9_10_us r 4 h6)
    (cut1_10_z_9s r 10 h9)

theorem seed23681 (r : Model) : Yes (asgn r) (seeds 23681) :=
  moveClause r 23681 (sparseMask 0x11701c0041f052b05ec0913094b098109e90b230b7130af30b531f53295329b329d32ad32f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h15)
    (cut0_9_z_us r 3 4 h14)
    (cut0_10_z_9s r 3 h10)
    (cut0_3_z_10s r 3 h12)
    (cut4_0_z_us r 0 3 h16)
    (cut4_9_z_us r 0 4 h13)
    (cut4_10_z_9s r 0 h5)
    (cut4_3_z_10s r 0 h7)
    (cut9_0_z_up r 4 3 h17)
    (cut9_4_z_up r 4 0 h18)
    (cut9_10_z_up r 4 9)
    (cut9_3_z_10p r 4)
    (cut10_0_z_up r 9 3)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_3_z_up r 9 10)
    (cut3_0_10_us r 3 h11)
    (cut3_4_10_us r 0 h8)
    (cut3_9_10_us r 4 h6)
    (cut3_10_z_9s r 10 h9)

theorem seed23682 (r : Model) : Yes (asgn r) (seeds 23682) :=
  moveClause r 23682 (sparseMask 0x3d01c005ec06ff094b09810b230b7130bb30bd313f3147314f32f132f732f93403340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_9_6_us r 4 h13)
    (cut0_10_6_9s r h6)
    (cut0_6_z_10s r 6 h12)
    (cut4_0_z_6s r 0 h14)
    (cut4_9_z_us r 0 4 h16)
    (cut4_10_z_9s r 0 h10)
    (cut4_6_z_10s r 0 h9)
    (cut9_0_z_up r 4 6 h17)
    (cut9_4_z_up r 4 0 h18)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut10_0_z_up r 9 6)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut6_0_10_us r 6 h11)
    (cut6_4_10_us r 0 h8)
    (cut6_9_10_us r 4 h5)
    (cut6_10_z_9s r 10 h7)

theorem seed23683 (r : Model) : Yes (asgn r) (seeds 23683) :=
  moveClause r 23683 (sparseMask 0x4701c005ec07c7094b0966098109ca0b230b7130bf30c1317d3185318d32f132fb32fd3459) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 4 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_9_7_us r 4 h11)
    (cut0_10_7_9s r h5)
    (cut0_7_z_10s r 7 h10)
    (cut4_0_z_7s r 0 h12)
    (cut4_9_z_us r 0 4 h14)
    (cut4_10_z_9s r 0 h8)
    (cut4_7_z_10s r 0 h7)
    (cut9_0_z_up r 4 7 h15)
    (cut9_4_z_up r 4 0 h16)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut10_0_z_up r 9 7)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut7_0_10_us r 7 h9)
    (cut7_4_10_us r 0 h6)
    (cut7_9_10_up r 4 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed23684 (r : Model) : Yes (asgn r) (seeds 23684) :=
  moveClause r 23684 (sparseMask 0x5101a601c005d805ec0879094b09810b230b7130c330c531b931bf32f132ff3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_9_8_us r 4 h9)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h8)
    (cut4_0_z_8s r 0 h10)
    (cut4_9_z_us r 0 4 h12)
    (cut4_10_z_9s r 0 h7)
    (cut4_8_z_10s r 0 h6)
    (cut9_0_z_up r 4 8 h14)
    (cut9_4_z_up r 4 0 h16)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_0_z_up r 9 8)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h13)
    (cut8_4_10_up r 0 h15)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed23685 (r : Model) : Yes (asgn r) (seeds 23685) :=
  moveClause r 23685 (sparseMask 0xa3011701fd03150375052b056309850991099d09b509d109e30b230b7530ab30b13203320732973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 4 10 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_z_us r 2 0 h16)
    (cut0_10_z_us r 2 4 h14)
    (cut0_1_z_10s r 2 h10)
    (cut0_2_z_us r 2 1 h18)
    (cut4_0_z_us r 0 2 h19)
    (cut4_10_z_us r 0 4 h11)
    (cut4_1_z_10s r 0 h7)
    (cut4_2_z_us r 0 1 h17)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_1_z_up r 4 10)
    (cut10_2_z_up r 4 1)
    (cut1_0_10_us r 2 h9)
    (cut1_4_10_us r 0 h8)
    (cut1_10_z_us r 10 4 h13)
    (cut1_2_10_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_4_z_us r 1 0 h15)
    (cut2_10_z_us r 1 4 h12)
    (cut2_1_z_10s r 1 h5)

theorem seed23686 (r : Model) : Yes (asgn r) (seeds 23686) :=
  moveClause r 23686 (sparseMask 0x690117020102670311052b054709850991099d09b50a4f0a5f0b230b7530ad30b33205320932973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 4 10 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h16)
    (cut0_10_z_us r 1 4 h14)
    (cut0_2_z_10s r 1 h10)
    (cut0_1_z_us r 1 2 h18)
    (cut4_0_z_us r 0 1 h19)
    (cut4_10_z_us r 0 4 h11)
    (cut4_2_z_10s r 0 h7)
    (cut4_1_z_us r 0 2 h17)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_2_z_up r 4 10)
    (cut10_1_z_up r 4 2)
    (cut2_0_10_us r 1 h9)
    (cut2_4_10_us r 0 h8)
    (cut2_10_z_us r 10 4 h12)
    (cut2_1_10_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_4_z_us r 2 0 h15)
    (cut1_10_z_us r 2 4 h13)
    (cut1_2_z_10s r 2 h6)

theorem seed23687 (r : Model) : Yes (asgn r) (seeds 23687) :=
  moveClause r 23687 (sparseMask 0xdd011703110423047d052b057f0985099d09a909b509e90a6d0b230b7530ad30b331fd320132053209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6704 r) rfl
  let h6 := neg h (eq6702 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6530 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 4 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_z_us r 3 0 h16)
    (cut0_10_z_us r 3 4 h14)
    (cut0_2_z_10s r 3 h10)
    (cut0_3_z_us r 3 2 h18)
    (cut4_0_z_us r 0 3 h19)
    (cut4_10_z_us r 0 4 h11)
    (cut4_2_z_10s r 0 h5)
    (cut4_3_z_us r 0 2 h17)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut2_0_10_us r 3 h9)
    (cut2_4_10_us r 0 h6)
    (cut2_10_z_us r 10 4 h13)
    (cut2_3_10_us r 2 h8)
    (cut3_0_z_us r 2 3 h20)
    (cut3_4_z_us r 2 0 h15)
    (cut3_10_z_us r 2 4 h12)
    (cut3_2_z_10s r 2 h7)

theorem seed23688 (r : Model) : Yes (asgn r) (seeds 23688) :=
  moveClause r 23688 (sparseMask 0x3d016d031105b10703075b099d09b509c70a970b230b7530bb30bd3149320532093215321933a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h13)
    (cut0_10_6_us r 4 h11)
    (cut0_2_6_10s r h6)
    (cut0_6_z_us r 6 2 h18)
    (cut4_0_z_6s r 0 h12)
    (cut4_10_z_us r 0 4 h15)
    (cut4_2_z_10s r 0 h9)
    (cut4_6_z_us r 0 2 h17)
    (cut10_0_z_up r 4 6)
    (cut10_4_z_up r 4 0)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut2_0_10_6s r h5)
    (cut2_4_10_us r 0 h10)
    (cut2_10_z_us r 10 4 h16)
    (cut2_6_10_us r 2 h8)
    (cut6_0_z_us r 2 6 h20)
    (cut6_4_z_us r 2 0 h19)
    (cut6_10_z_us r 2 4 h14)
    (cut6_2_z_10s r 2 h7)

theorem seed23689 (r : Model) : Yes (asgn r) (seeds 23689) :=
  moveClause r 23689 (sparseMask 0x69011702010267041f052b05470985099109a909b50a4f0ac30b230b7530af30b531fb31ff329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6699 r) rfl
  let h8 := neg h (eq6697 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6531 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 4 10 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h16)
    (cut0_10_z_us r 1 4 h14)
    (cut0_3_z_10s r 1 h10)
    (cut0_1_z_us r 1 3 h18)
    (cut4_0_z_us r 0 1 h19)
    (cut4_10_z_us r 0 4 h11)
    (cut4_3_z_10s r 0 h5)
    (cut4_1_z_us r 0 3 h17)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_1_z_up r 4 3)
    (cut3_0_10_us r 1 h9)
    (cut3_4_10_us r 0 h6)
    (cut3_10_z_us r 10 4 h12)
    (cut3_1_10_us r 3 h7)
    (cut1_0_z_us r 3 1 h20)
    (cut1_4_z_us r 3 0 h15)
    (cut1_10_z_us r 3 4 h13)
    (cut1_3_z_10s r 3 h8)

theorem seed23690 (r : Model) : Yes (asgn r) (seeds 23690) :=
  moveClause r 23690 (sparseMask 0xa3011703150375041f052b05630985099d09a909b509d10ad10b230b7530af30b531fd3201329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6534 r) rfl
  let h10 := neg h (eq6531 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 4 10 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h16)
    (cut0_10_z_us r 2 4 h14)
    (cut0_3_z_10s r 2 h10)
    (cut0_2_z_us r 2 3 h18)
    (cut4_0_z_us r 0 2 h19)
    (cut4_10_z_us r 0 4 h11)
    (cut4_3_z_10s r 0 h5)
    (cut4_2_z_us r 0 3 h17)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_2_z_up r 4 3)
    (cut3_0_10_us r 2 h9)
    (cut3_4_10_us r 0 h6)
    (cut3_10_z_us r 10 4 h12)
    (cut3_2_10_us r 3 h7)
    (cut2_0_z_us r 3 2 h20)
    (cut2_4_z_us r 3 0 h15)
    (cut2_10_z_us r 3 4 h13)
    (cut2_3_z_10s r 3 h8)

theorem seed23691 (r : Model) : Yes (asgn r) (seeds 23691) :=
  moveClause r 23691 (sparseMask 0x330145041f05990625068509a909b509bf0aed0b230b7530b730b93109329b329d329f32a133273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 4 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_5_us r 0 h13)
    (cut0_10_5_us r 4 h11)
    (cut0_3_5_10s r h6)
    (cut0_5_z_us r 5 3 h18)
    (cut4_0_z_5s r 0 h12)
    (cut4_10_z_us r 0 4 h15)
    (cut4_3_z_10s r 0 h9)
    (cut4_5_z_us r 0 3 h17)
    (cut10_0_z_up r 4 5)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_5_z_up r 4 3)
    (cut3_0_10_5s r h5)
    (cut3_4_10_us r 0 h10)
    (cut3_10_z_us r 10 4 h16)
    (cut3_5_10_us r 3 h8)
    (cut5_0_z_us r 3 5 h20)
    (cut5_4_z_us r 3 0 h19)
    (cut5_10_z_us r 3 4 h14)
    (cut5_3_z_10s r 3 h7)

theorem seed23692 (r : Model) : Yes (asgn r) (seeds 23692) :=
  moveClause r 23692 (sparseMask 0x47018f041f05c707cb081b09a909b509cd0b030b230b7530bf30c13187329b329d32a732a934273429) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6976 r) rfl
  let h6 := neg h (eq6975 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 10 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_10_7_us r 4 h11)
    (cut0_3_7_10s r h6)
    (cut0_7_z_us r 7 3 h18)
    (cut4_0_z_7s r 0 h12)
    (cut4_10_z_us r 0 4 h15)
    (cut4_3_z_10s r 0 h9)
    (cut4_7_z_us r 0 3 h17)
    (cut10_0_z_up r 4 7)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut3_0_10_7s r h5)
    (cut3_4_10_us r 0 h10)
    (cut3_10_z_us r 10 4 h16)
    (cut3_7_10_us r 3 h8)
    (cut7_0_z_us r 3 7 h20)
    (cut7_4_z_us r 3 0 h19)
    (cut7_10_z_us r 3 4 h14)
    (cut7_3_z_10s r 3 h7)

theorem seed23693 (r : Model) : Yes (asgn r) (seeds 23693) :=
  moveClause r 23693 (sparseMask 0x5101ab041f04d605db087d08c509a909b509d00b0b0b230b7530c330c531c1329b329d32ab34673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_10_8_us r 4 h10)
    (cut0_3_8_10s r h6)
    (cut0_8_z_us r 8 3 h16)
    (cut4_0_z_8s r 0 h11)
    (cut4_10_z_us r 0 4 h13)
    (cut4_3_z_10s r 0 h8)
    (cut4_8_z_us r 0 3 h15)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut3_0_10_8s r h5)
    (cut3_4_10_us r 0 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut3_8_10_us r 3 h7)
    (cut8_0_z_us r 3 8 h18)
    (cut8_4_z_us r 3 0 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed23694 (r : Model) : Yes (asgn r) (seeds 23694) :=
  moveClause r 23694 (sparseMask 0x5b01c0041f05ec0913094b09a909b50b110b230b7530c730c931f5329b329d32ad348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h12)
    (cut0_10_9_us r 4 h10)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut4_0_z_9s r 0 h11)
    (cut4_10_z_us r 0 4 h13)
    (cut4_3_z_10s r 0 h8)
    (cut4_9_z_us r 0 3 h15)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut3_0_10_9s r h5)
    (cut3_4_10_us r 0 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut3_9_10_us r 3 h7)
    (cut9_0_z_up r 3 9 h17)
    (cut9_4_z_up r 3 0 h18)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)

theorem seed23695 (r : Model) : Yes (asgn r) (seeds 23695) :=
  moveClause r 23695 (sparseMask 0x11701df052b0621098509b509bf0a4f0b230b75306f307530d730db3107310b310f320b320f32f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h19)
    (cut0_10_z_us r 1 4 h18)
    (cut0_5_z_10s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut4_0_z_us r 0 1 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_5_z_10s r 0 h6)
    (cut4_1_z_5s r 0 h12)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_1_z_up r 4 5)
    (cut5_0_10_us r 1 h9)
    (cut5_4_10_us r 0 h5)
    (cut5_10_z_us r 10 4 h16)
    (cut5_1_10_us r 5 h7)
    (cut1_0_5_us r 1 h14)
    (cut1_4_5_us r 0 h13)
    (cut1_10_5_us r 4 h10)
    (cut1_5_z_10s r 5 h8)

theorem seed23696 (r : Model) : Yes (asgn r) (seeds 23696) :=
  moveClause r 23696 (sparseMask 0x11702f3052b0621098509b509bf09d10b230b753071307730d930dd3107310d310f320d321132f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h19)
    (cut0_10_z_us r 2 4 h18)
    (cut0_5_z_10s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut4_0_z_us r 0 2 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_5_z_10s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_2_z_up r 4 5)
    (cut5_0_10_us r 2 h9)
    (cut5_4_10_us r 0 h5)
    (cut5_10_z_us r 10 4 h16)
    (cut5_2_10_us r 5 h7)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_10_5_us r 4 h10)
    (cut2_5_z_10s r 5 h8)

theorem seed23697 (r : Model) : Yes (asgn r) (seeds 23697) :=
  moveClause r 23697 (sparseMask 0x3d016d05b1062106e709b509bf09c70b230b7530bb30bd30e1314932af32f332f5338b338d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 4 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_10_6_us r 4 h12)
    (cut0_5_6_10s r h6)
    (cut0_6_z_5s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_10_z_us r 0 4 h18)
    (cut4_5_z_10s r 0 h10)
    (cut4_6_z_5s r 0 h11)
    (cut10_0_z_up r 4 6)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut5_0_10_6s r h5)
    (cut5_4_10_us r 0 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_6_10_us r 5 h8)
    (cut6_0_z_us r 5 6 h20)
    (cut6_4_z_us r 5 0 h19)
    (cut6_10_z_us r 5 4 h16)
    (cut6_5_z_10s r 5 h7)

theorem seed23698 (r : Model) : Yes (asgn r) (seeds 23698) :=
  moveClause r 23698 (sparseMask 0x47018f05c7062107b109b509bf09cd0b230b7530bf30c130eb318732b132f332f533913393343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 4 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_7_us r 0 h15)
    (cut0_10_7_us r 4 h12)
    (cut0_5_7_10s r h6)
    (cut0_7_z_5s r 7 h13)
    (cut4_0_z_7s r 0 h14)
    (cut4_10_z_us r 0 4 h18)
    (cut4_5_z_10s r 0 h10)
    (cut4_7_z_5s r 0 h11)
    (cut10_0_z_up r 4 7)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut5_0_10_7s r h5)
    (cut5_4_10_us r 0 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_0_z_us r 5 7 h20)
    (cut7_4_z_us r 5 0 h19)
    (cut7_10_z_us r 5 4 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed23699 (r : Model) : Yes (asgn r) (seeds 23699) :=
  moveClause r 23699 (sparseMask 0x5b01c005ec062108fd09b509bf0b230b7530c730c930ff31f532b532f332f5339b34973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h14)
    (cut0_10_9_us r 4 h11)
    (cut0_5_9_10s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut4_0_z_9s r 0 h13)
    (cut4_10_z_us r 0 4 h16)
    (cut4_5_z_10s r 0 h9)
    (cut4_9_z_5s r 0 h10)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_0_10_9s r h5)
    (cut5_4_10_us r 0 h8)
    (cut5_10_z_us r 10 4 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_0_z_up r 5 9 h17)
    (cut9_4_z_up r 5 0 h18)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed23700 (r : Model) : Yes (asgn r) (seeds 23700) :=
  moveClause r 23700 (sparseMask 0x11701e5052b06ff098509b509c70a4f0b230b75307b30813119311d3147314b314f3213321732f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h19)
    (cut0_10_z_us r 1 4 h18)
    (cut0_6_z_10s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut4_0_z_us r 0 1 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_6_z_10s r 0 h6)
    (cut4_1_z_6s r 0 h12)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_6_z_up r 4 10)
    (cut10_1_z_up r 4 6)
    (cut6_0_10_us r 1 h9)
    (cut6_4_10_us r 0 h5)
    (cut6_10_z_us r 10 4 h16)
    (cut6_1_10_us r 6 h7)
    (cut1_0_6_us r 1 h14)
    (cut1_4_6_us r 0 h13)
    (cut1_10_6_us r 4 h10)
    (cut1_6_z_10s r 6 h8)

theorem seed23701 (r : Model) : Yes (asgn r) (seeds 23701) :=
  moveClause r 23701 (sparseMask 0x11702f9052b06ff098509b509c709d10b230b75307d3083311b311f3147314d314f3215321932f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h19)
    (cut0_10_z_us r 2 4 h18)
    (cut0_6_z_10s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut4_0_z_us r 0 2 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_6_z_10s r 0 h6)
    (cut4_2_z_6s r 0 h12)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_6_z_up r 4 10)
    (cut10_2_z_up r 4 6)
    (cut6_0_10_us r 2 h9)
    (cut6_4_10_us r 0 h5)
    (cut6_10_z_us r 10 4 h16)
    (cut6_2_10_us r 6 h7)
    (cut2_0_6_us r 2 h14)
    (cut2_4_6_us r 0 h13)
    (cut2_10_6_us r 4 h10)
    (cut2_6_z_10s r 6 h8)

theorem seed23702 (r : Model) : Yes (asgn r) (seeds 23702) :=
  moveClause r 23702 (sparseMask 0x5101ab05db06ff078e086909b509c709d00b230b7530c330c5313531c132bf32f732f9340d347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h14)
    (cut0_10_8_us r 4 h11)
    (cut0_6_8_10s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut4_0_z_8s r 0 h13)
    (cut4_10_z_us r 0 4 h16)
    (cut4_6_z_10s r 0 h9)
    (cut4_8_z_6s r 0 h10)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)
    (cut10_6_z_up r 4 10)
    (cut10_8_z_up r 4 6)
    (cut6_0_10_8s r h5)
    (cut6_4_10_us r 0 h8)
    (cut6_10_z_us r 10 4 h15)
    (cut6_8_10_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_4_z_us r 6 0 h17)
    (cut8_10_z_up r 6 4 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed23703 (r : Model) : Yes (asgn r) (seeds 23703) :=
  moveClause r 23703 (sparseMask 0x5b01c005ec06ff090109b509c70b230b7530c730c9313f31f532c132f732f93411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 4 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h14)
    (cut0_10_9_us r 4 h11)
    (cut0_6_9_10s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut4_0_z_9s r 0 h13)
    (cut4_10_z_us r 0 4 h16)
    (cut4_6_z_10s r 0 h9)
    (cut4_9_z_6s r 0 h10)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut6_0_10_9s r h5)
    (cut6_4_10_us r 0 h8)
    (cut6_10_z_us r 10 4 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_0_z_up r 6 9 h17)
    (cut9_4_z_up r 6 0 h18)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)

theorem seed23704 (r : Model) : Yes (asgn r) (seeds 23704) :=
  moveClause r 23704 (sparseMask 0x11701eb052b07c7098509b509cd0a4f0b230b753087308d3159315d31853189318d321b321f32fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h19)
    (cut0_10_z_us r 1 4 h18)
    (cut0_7_z_10s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut4_0_z_us r 0 1 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_7_z_10s r 0 h6)
    (cut4_1_z_7s r 0 h12)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_1_z_up r 4 7)
    (cut7_0_10_us r 1 h9)
    (cut7_4_10_us r 0 h5)
    (cut7_10_z_us r 10 4 h16)
    (cut7_1_10_us r 7 h7)
    (cut1_0_7_us r 1 h14)
    (cut1_4_7_us r 0 h13)
    (cut1_10_7_us r 4 h10)
    (cut1_7_z_10s r 7 h8)

theorem seed23705 (r : Model) : Yes (asgn r) (seeds 23705) :=
  moveClause r 23705 (sparseMask 0x11702ff052b07c7098509b509cd09d10b230b753089308f315b315f3185318b318d321d322132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h19)
    (cut0_10_z_us r 2 4 h18)
    (cut0_7_z_10s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut4_0_z_us r 0 2 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_7_z_10s r 0 h6)
    (cut4_2_z_7s r 0 h12)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_2_z_up r 4 7)
    (cut7_0_10_us r 2 h9)
    (cut7_4_10_us r 0 h5)
    (cut7_10_z_us r 10 4 h16)
    (cut7_2_10_us r 7 h7)
    (cut2_0_7_us r 2 h14)
    (cut2_4_7_us r 0 h13)
    (cut2_10_7_us r 4 h10)
    (cut2_7_z_10s r 7 h8)

theorem seed23706 (r : Model) : Yes (asgn r) (seeds 23706) :=
  moveClause r 23706 (sparseMask 0x117040d052b07c7098509b509cd09e90b230b75308b30913185318d32553257326532a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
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
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h19)
    (cut0_10_z_us r 3 4 h18)
    (cut0_7_z_10s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut4_0_z_us r 0 3 h20)
    (cut4_10_z_us r 0 4 h17)
    (cut4_7_z_10s r 0 h6)
    (cut4_3_z_7s r 0 h10)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_3_z_up r 4 7)
    (cut7_0_10_us r 3 h12)
    (cut7_4_10_us r 0 h5)
    (cut7_10_z_us r 10 4 h16)
    (cut7_3_10_us r 7 h7)
    (cut3_0_7_us r 3 h14)
    (cut3_4_7_us r 0 h11)
    (cut3_10_7_us r 4 h9)
    (cut3_7_z_10s r 7 h8)

theorem seed23707 (r : Model) : Yes (asgn r) (seeds 23707) :=
  moveClause r 23707 (sparseMask 0x33060f07c709b509cd0b230b7530b730b930e930f13109318d32c532c732fb32fd335d335f33913393) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6901 r) rfl
  let h6 := neg h (eq6900 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6874 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTest r.q 0 4 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_5_us r 0 h18)
    (cut0_10_5_us r 4 h14)
    (cut0_7_5_10s r h8)
    (cut0_5_z_7s r 5 h16)
    (cut4_0_z_5s r 0 h17)
    (cut4_10_z_us r 0 4 h20)
    (cut4_7_z_10s r 0 h10)
    (cut4_5_z_7s r 0 h12)
    (cut10_0_z_up r 4 5)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut7_0_10_us r 5 h13)
    (cut7_4_10_us r 0 h9)
    (cut7_10_z_us r 10 4 h19)
    (cut7_5_10_us r 7 h5)
    (cut5_0_7_us r 5 h15)
    (cut5_4_7_us r 0 h11)
    (cut5_10_7_us r 4 h7)
    (cut5_7_z_10s r 7 h6)

theorem seed23708 (r : Model) : Yes (asgn r) (seeds 23708) :=
  moveClause r 23708 (sparseMask 0x3d06ed07c709b509cd0b230b7530bb30bd312931313149318d32c932cb32fb32fd33e533e734073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6942 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6538 r) rfl
  let h18 := neg h (eq6537 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTest r.q 0 4 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h18)
    (cut0_10_6_us r 4 h14)
    (cut0_7_6_10s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut4_0_z_6s r 0 h17)
    (cut4_10_z_us r 0 4 h20)
    (cut4_7_z_10s r 0 h10)
    (cut4_6_z_7s r 0 h12)
    (cut10_0_z_up r 4 6)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut7_0_10_us r 6 h13)
    (cut7_4_10_us r 0 h9)
    (cut7_10_z_us r 10 4 h19)
    (cut7_6_10_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_4_7_us r 0 h11)
    (cut6_10_7_us r 4 h7)
    (cut6_7_z_10s r 7 h6)

theorem seed23709 (r : Model) : Yes (asgn r) (seeds 23709) :=
  moveClause r 23709 (sparseMask 0x51018a01ab05db07c70848086d08ec09b509cd09d00b230b7530c330c5317331c132cd32fb32fd3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_8_us r 0 h12)
    (cut0_10_8_us r 4 h9)
    (cut0_7_8_10s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut4_0_z_8s r 0 h11)
    (cut4_10_z_us r 0 4 h14)
    (cut4_7_z_10s r 0 h7)
    (cut4_8_z_7s r 0 h8)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut7_0_10_8p r h17)
    (cut7_4_10_us r 0 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_0_z_us r 7 8 h16)
    (cut8_4_z_us r 7 0 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed23710 (r : Model) : Yes (asgn r) (seeds 23710) :=
  moveClause r 23710 (sparseMask 0x5b018601c005ec07c70905096609b509cd0b230b7530c730c9317d31f532cf32fb32fd349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 4 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h12)
    (cut0_10_9_us r 4 h9)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut4_0_z_9s r 0 h11)
    (cut4_10_z_us r 0 4 h14)
    (cut4_7_z_10s r 0 h7)
    (cut4_9_z_7s r 0 h8)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_0_10_9p r h15)
    (cut7_4_10_us r 0 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_0_z_up r 7 9 h16)
    (cut9_4_z_up r 7 0 h17)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed23711 (r : Model) : Yes (asgn r) (seeds 23711) :=
  moveClause r 23711 (sparseMask 0x11701a601f102c0052b05d80879098509b509d00a4f0b230b75309330993197319b31bf31c3322332ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h15)
    (cut0_10_z_us r 1 4 h14)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h12)
    (cut4_0_z_us r 0 1 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_8_z_10s r 0 h5)
    (cut4_1_z_8s r 0 h9)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_1_z_up r 4 8)
    (cut8_0_10_up r 1 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut8_1_10_up r 8 h18)
    (cut1_0_8_us r 1 h11)
    (cut1_4_8_us r 0 h10)
    (cut1_10_8_us r 4 h7)
    (cut1_8_z_10s r 8 h6)

theorem seed23712 (r : Model) : Yes (asgn r) (seeds 23712) :=
  moveClause r 23712 (sparseMask 0x11701a6030503ce052b05d80879098509b509d009d10b230b753095309b3199319d31bf31c5322532ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h15)
    (cut0_10_z_us r 2 4 h14)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h12)
    (cut4_0_z_us r 0 2 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_8_z_10s r 0 h5)
    (cut4_2_z_8s r 0 h9)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_2_z_up r 4 8)
    (cut8_0_10_up r 2 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut8_2_10_up r 8 h18)
    (cut2_0_8_us r 2 h11)
    (cut2_4_8_us r 0 h10)
    (cut2_10_8_us r 4 h7)
    (cut2_8_z_10s r 8 h6)

theorem seed23713 (r : Model) : Yes (asgn r) (seeds 23713) :=
  moveClause r 23713 (sparseMask 0x11701a6041304d6052b05d80879098509b509d009e90b230b753097309d31bf326b326d327d32ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h15)
    (cut0_10_z_us r 3 4 h14)
    (cut0_8_z_10s r 3 h10)
    (cut0_3_z_8s r 3 h12)
    (cut4_0_z_us r 0 3 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_8_z_10s r 0 h5)
    (cut4_3_z_8s r 0 h8)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_3_z_up r 4 8)
    (cut8_0_10_up r 3 h17)
    (cut8_4_10_up r 0 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_0_8_us r 3 h11)
    (cut3_4_8_us r 0 h9)
    (cut3_10_8_us r 4 h7)
    (cut3_8_z_10s r 8 h6)

theorem seed23714 (r : Model) : Yes (asgn r) (seeds 23714) :=
  moveClause r 23714 (sparseMask 0x3d01a605d806f3078e087909b509d00b230b7530bb30bd3133313b314932d732d932ff33f333f5340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_6_us r 0 h15)
    (cut0_10_6_us r 4 h11)
    (cut0_8_6_10s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut4_0_z_6s r 0 h14)
    (cut4_10_z_us r 0 4 h16)
    (cut4_8_z_10s r 0 h8)
    (cut4_6_z_8s r 0 h10)
    (cut10_0_z_up r 4 6)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_6_z_up r 4 8)
    (cut8_0_10_up r 6 h17)
    (cut8_4_10_up r 0 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_6_10_up r 8 h19)
    (cut6_0_8_us r 6 h12)
    (cut6_4_8_us r 0 h9)
    (cut6_10_8_us r 4 h6)
    (cut6_8_z_10s r 8 h5)

theorem seed23715 (r : Model) : Yes (asgn r) (seeds 23715) :=
  moveClause r 23715 (sparseMask 0x4701a605d807bb0848087908ec09b509cc09d00b230b7530bf30c131713179318732db32dd32ff3451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_10_7_us r 4 h9)
    (cut0_8_7_10s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_10_z_us r 0 4 h14)
    (cut4_8_z_10s r 0 h6)
    (cut4_7_z_8s r 0 h8)
    (cut10_0_z_up r 4 7)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut8_0_10_up r 7 h15)
    (cut8_4_10_up r 0 h16)
    (cut8_10_z_up r 10 4 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_0_8_us r 7 h10)
    (cut7_4_8_us r 0 h7)
    (cut7_10_8_up r 4 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed23716 (r : Model) : Yes (asgn r) (seeds 23716) :=
  moveClause r 23716 (sparseMask 0x5b01c005d805ec0879090909b509d00b230b7530c730c931b931f532df32ff34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 4 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_4_9_us r 0 h11)
    (cut0_10_9_us r 4 h8)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut4_0_z_9s r 0 h10)
    (cut4_10_z_us r 0 4 h12)
    (cut4_8_z_10s r 0 h6)
    (cut4_9_z_8s r 0 h7)
    (cut10_0_z_up r 4 9)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_0_10_9p r )
    (cut8_4_10_up r 0 h14)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_4_z_up r 8 0 h15)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed23717 (r : Model) : Yes (asgn r) (seeds 23717) :=
  moveClause r 23717 (sparseMask 0x11701f7052b090f098509b50a4f0b230b75309f30a531cf31d331f331f732273301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq253 r) rfl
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
  fiveTest r.q 0 4 10 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 1 0 h15)
    (cut0_10_z_us r 1 4 h14)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h12)
    (cut4_0_z_us r 0 1 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_9_z_10s r 0 h5)
    (cut4_1_z_9s r 0 h9)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut9_0_10_up r 1)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_1_10_up r 9)
    (cut1_0_9_us r 1 h11)
    (cut1_4_9_us r 0 h10)
    (cut1_10_9_us r 4 h7)
    (cut1_9_z_10s r 9 h6)

theorem seed23718 (r : Model) : Yes (asgn r) (seeds 23718) :=
  moveClause r 23718 (sparseMask 0x117030b052b090f098509b509d10b230b7530a130a731d131d531f331f932293301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 2 0 h15)
    (cut0_10_z_us r 2 4 h14)
    (cut0_9_z_10s r 2 h8)
    (cut0_2_z_9s r 2 h12)
    (cut4_0_z_us r 0 2 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_9_z_10s r 0 h5)
    (cut4_2_z_9s r 0 h9)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_2_z_up r 4 9)
    (cut9_0_10_up r 2)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_2_10_up r 9)
    (cut2_0_9_us r 2 h11)
    (cut2_4_9_us r 0 h10)
    (cut2_10_9_us r 4 h7)
    (cut2_9_z_10s r 9 h6)

theorem seed23719 (r : Model) : Yes (asgn r) (seeds 23719) :=
  moveClause r 23719 (sparseMask 0x1170419052b090f098509b509e90b230b7530a330a931f332833285329532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  fiveTest r.q 0 4 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_z_us r 3 0 h15)
    (cut0_10_z_us r 3 4 h14)
    (cut0_9_z_10s r 3 h10)
    (cut0_3_z_9s r 3 h12)
    (cut4_0_z_us r 0 3 h16)
    (cut4_10_z_us r 0 4 h13)
    (cut4_9_z_10s r 0 h5)
    (cut4_3_z_9s r 0 h8)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_3_z_up r 4 9)
    (cut9_0_10_up r 3)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_3_10_up r 9)
    (cut3_0_9_us r 3 h11)
    (cut3_4_9_us r 0 h9)
    (cut3_10_9_us r 4 h7)
    (cut3_9_z_10s r 9 h6)

theorem seed23720 (r : Model) : Yes (asgn r) (seeds 23720) :=
  moveClause r 23720 (sparseMask 0x4707c1090f096609b509ca0b230b7530bf30c1317b3183318732eb32ed33013455) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6639 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 0 4 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_7_us r 0 h13)
    (cut0_10_7_us r 4 h9)
    (cut0_9_7_10s r h5)
    (cut0_7_z_9s r 7 h11)
    (cut4_0_z_7s r 0 h12)
    (cut4_10_z_us r 0 4 h14)
    (cut4_9_z_10s r 0 h6)
    (cut4_7_z_9s r 0 h8)
    (cut10_0_z_up r 4 7)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_0_10_up r 7)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_0_9_us r 7 h10)
    (cut7_4_9_us r 0 h7)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed23721 (r : Model) : Yes (asgn r) (seeds 23721) :=
  moveClause r 23721 (sparseMask 0x5101aa05da0873090f09b50b230b7530c330c531b731c132ef33013487) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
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
  fiveTest r.q 0 4 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_4_8_us r 0 h11)
    (cut0_10_8_us r 4 h8)
    (cut0_9_8_10s r h5)
    (cut0_8_z_9s r 8 h9)
    (cut4_0_z_8s r 0 h10)
    (cut4_10_z_us r 0 4 h12)
    (cut4_9_z_10s r 0 h6)
    (cut4_8_z_9s r 0 h7)
    (cut10_0_z_up r 4 8)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut9_0_10_up r 8)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_8_10_up r 9)
    (cut8_0_9_up r 8 h13)
    (cut8_4_9_up r 0 h14)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)

theorem seed23722 (r : Model) : Yes (asgn r) (seeds 23722) :=
  moveClause r 23722 (sparseMask 0xdd0117014501df02810423047d0497052b057f05990625063d066d068509f909fd0adf0b81306f307530cf30d330d730db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6553 r) rfl
  let h6 := neg h (eq6551 r) rfl
  let h7 := neg h (eq6549 r) rfl
  let h8 := neg h (eq6547 r) rfl
  let h9 := neg h (eq6502 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 1 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h14)
    (cut0_1_z_5s r 4 h10)
    (cut0_3_z_us r 4 1 h20)
    (cut0_4_z_us r 4 3 h17)
    (cut5_0_z_us r 0 4 h22)
    (cut5_1_z_us r 0 5 h21)
    (cut5_3_z_us r 0 1 h18)
    (cut5_4_z_us r 0 3 h15)
    (cut1_0_5_us r 4 h9)
    (cut1_5_z_us r 5 0 h13)
    (cut1_3_5_us r 1 h8)
    (cut1_4_5_us r 3 h6)
    (cut3_0_z_us r 1 4 h24)
    (cut3_5_z_us r 1 0 h12)
    (cut3_1_z_5s r 1 h7)
    (cut3_4_z_us r 1 3 h16)
    (cut4_0_z_us r 3 4 h23)
    (cut4_5_z_us r 3 0 h11)
    (cut4_1_z_5s r 3 h5)
    (cut4_3_z_us r 3 1 h19)

theorem seed23729 (r : Model) : Yes (asgn r) (seeds 23729) :=
  moveClause r 23729 (sparseMask 0x145016d01df02810299050f05b10625063d069b0703075b076f09fd0a2b0b81306f307530bb30bd30e332b932bb34e734e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7072 r) rfl
  let h6 := neg h (eq7071 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6557 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 1 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h19)
    (cut0_1_z_5s r 4 h13)
    (cut0_6_z_us r 4 1 h16)
    (cut0_4_z_6s r 4 h11)
    (cut5_0_z_us r 0 4 h24)
    (cut5_1_z_us r 0 5 h22)
    (cut5_6_z_us r 0 1 h14)
    (cut5_4_z_6s r 0 h7)
    (cut1_0_5_us r 4 h12)
    (cut1_5_z_us r 5 0 h18)
    (cut1_6_5_us r 1 h9)
    (cut1_4_5_6s r h6)
    (cut6_0_z_us r 1 4 h23)
    (cut6_5_z_us r 1 0 h17)
    (cut6_1_z_us r 1 5 h21)
    (cut6_4_z_us r 1 6 h20)
    (cut4_0_6_us r 4 h10)
    (cut4_5_6_us r 0 h8)
    (cut4_1_6_5s r h5)
    (cut4_6_z_us r 6 1 h15)

theorem seed23731 (r : Model) : Yes (asgn r) (seeds 23731) :=
  moveClause r 23731 (sparseMask 0x47018f01df0281029902af063d069b06af076f078107b5083d0a2b0b8130e330e930f13129312b3131334134a734a934eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq7040 r) rfl
  let h7 := neg h (eq7039 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq800 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 1 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h13)
    (cut0_1_7_5s r h7)
    (cut0_6_7_us r 1 h11)
    (cut0_7_z_6s r 7 h10)
    (cut5_0_z_7s r 0 h12)
    (cut5_1_z_us r 0 5 h23)
    (cut5_6_z_us r 0 1 h17)
    (cut5_7_z_6s r 0 h8)
    (cut1_0_5_7s r h6)
    (cut1_5_z_us r 5 0 h20)
    (cut1_6_5_us r 1 h14)
    (cut1_7_5_6s r h5)
    (cut6_0_z_7s r 1 h9)
    (cut6_5_z_us r 1 0 h19)
    (cut6_1_z_us r 1 5 h22)
    (cut6_7_z_us r 1 6 h15)
    (cut7_0_z_us r 6 7 h24)
    (cut7_5_z_us r 6 0 h18)
    (cut7_1_z_us r 6 5 h21)
    (cut7_6_z_us r 6 1 h16)

theorem seed23742 (r : Model) : Yes (asgn r) (seeds 23742) :=
  moveClause r 23742 (sparseMask 0x3d018f01df028102af063d06af06ed0781082d083d0a370b8130df30e730ed3129312b3131316d3351335334a334a534ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq7038 r) rfl
  let h7 := neg h (eq7037 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 1 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_1_6_5s r h7)
    (cut0_7_6_us r 1 h12)
    (cut0_6_z_7s r 6 h13)
    (cut5_0_z_6s r 0 h15)
    (cut5_1_z_us r 0 5 h23)
    (cut5_7_z_us r 0 1 h18)
    (cut5_6_z_7s r 0 h9)
    (cut1_0_5_6s r h6)
    (cut1_5_z_us r 5 0 h21)
    (cut1_7_5_us r 1 h14)
    (cut1_6_5_7s r h5)
    (cut7_0_z_us r 1 6 h24)
    (cut7_5_z_us r 1 0 h20)
    (cut7_1_z_us r 1 5 h22)
    (cut7_6_z_us r 1 7 h19)
    (cut6_0_7_us r 6 h11)
    (cut6_5_7_us r 0 h8)
    (cut6_1_7_us r 5 h10)
    (cut6_7_z_us r 7 1 h17)

theorem seed23752 (r : Model) : Yes (asgn r) (seeds 23752) :=
  moveClause r 23752 (sparseMask 0x14501ab01df028102c3051b05db0625063d06c1087d08c508d509fd0a410b81306f307530c330c530f732d332d5350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7092 r) rfl
  let h6 := neg h (eq7091 r) rfl
  let h7 := neg h (eq6806 r) rfl
  let h8 := neg h (eq6805 r) rfl
  let h9 := neg h (eq6567 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 1 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h19)
    (cut0_1_z_5s r 4 h13)
    (cut0_8_z_us r 4 1 h16)
    (cut0_4_z_8s r 4 h11)
    (cut5_0_z_us r 0 4 h24)
    (cut5_1_z_us r 0 5 h22)
    (cut5_8_z_us r 0 1 h14)
    (cut5_4_z_8s r 0 h7)
    (cut1_0_5_us r 4 h12)
    (cut1_5_z_us r 5 0 h18)
    (cut1_8_5_us r 1 h9)
    (cut1_4_5_8s r h6)
    (cut8_0_z_us r 1 4 h23)
    (cut8_5_z_us r 1 0 h17)
    (cut8_1_z_us r 1 5 h21)
    (cut8_4_z_us r 1 8 h20)
    (cut4_0_8_us r 4 h10)
    (cut4_5_8_us r 0 h8)
    (cut4_1_8_5s r h5)
    (cut4_8_z_us r 8 1 h15)

theorem seed23754 (r : Model) : Yes (asgn r) (seeds 23754) :=
  moveClause r 23754 (sparseMask 0x3d01ab01df028102c3063d06c106f3079108d508e30a410b8130df30e730f731333135313b31ab3363336534a334a53513) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7093 r) rfl
  let h6 := neg h (eq7038 r) rfl
  let h7 := neg h (eq7037 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 1 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_1_6_5s r h7)
    (cut0_8_6_us r 1 h12)
    (cut0_6_z_8s r 6 h13)
    (cut5_0_z_6s r 0 h15)
    (cut5_1_z_us r 0 5 h23)
    (cut5_8_z_us r 0 1 h18)
    (cut5_6_z_8s r 0 h9)
    (cut1_0_5_6s r h6)
    (cut1_5_z_us r 5 0 h21)
    (cut1_8_5_us r 1 h14)
    (cut1_6_5_8s r h5)
    (cut8_0_z_us r 1 6 h24)
    (cut8_5_z_us r 1 0 h20)
    (cut8_1_z_us r 1 5 h22)
    (cut8_6_z_us r 1 8 h19)
    (cut6_0_8_us r 6 h11)
    (cut6_5_8_us r 0 h8)
    (cut6_1_8_us r 5 h10)
    (cut6_8_z_us r 8 1 h17)

theorem seed23757 (r : Model) : Yes (asgn r) (seeds 23757) :=
  moveClause r 23757 (sparseMask 0x5b01aa01c001df028102c302d4063d06c106d008d508f60909096e0a410b8130f730fd310531b731b9336f34af34b13517) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7095 r) rfl
  let h6 := neg h (eq7044 r) rfl
  let h7 := neg h (eq7043 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq322 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 1 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h12)
    (cut0_1_9_5s r h7)
    (cut0_8_9_us r 1 h10)
    (cut0_9_z_8s r 9 h9)
    (cut5_0_z_9s r 0 h11)
    (cut5_1_z_us r 0 5 h18)
    (cut5_8_z_us r 0 1 h14)
    (cut5_9_z_8s r 0 h8)
    (cut1_0_5_9s r h6)
    (cut1_5_z_us r 5 0 h16)
    (cut1_8_5_us r 1 h13)
    (cut1_9_5_8s r h5)
    (cut8_0_z_9p r 1 h19)
    (cut8_5_z_us r 1 0 h15)
    (cut8_1_z_us r 1 5 h17)
    (cut8_9_z_up r 1 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_5_z_up r 8 0 h22)
    (cut9_1_z_up r 8 5 h21)
    (cut9_8_z_up r 8 1 h23)

theorem seed23769 (r : Model) : Yes (asgn r) (seeds 23769) :=
  moveClause r 23769 (sparseMask 0x4701c001df028102d4063d06d007c10856095709690a490b8130e930f13101317b317d318331eb337d337f34a734a93529) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7104 r) rfl
  let h6 := neg h (eq7040 r) rfl
  let h7 := neg h (eq7039 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 1 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h16)
    (cut0_1_7_5s r h7)
    (cut0_9_7_us r 1 h12)
    (cut0_7_z_9s r 7 h13)
    (cut5_0_z_7s r 0 h15)
    (cut5_1_z_us r 0 5 h20)
    (cut5_9_z_us r 0 1 h18)
    (cut5_7_z_9s r 0 h9)
    (cut1_0_5_7s r h6)
    (cut1_5_z_us r 5 0 h19)
    (cut1_9_5_us r 1 h14)
    (cut1_7_5_9s r h5)
    (cut9_0_z_up r 1 7 h21)
    (cut9_5_z_up r 1 0 h23)
    (cut9_1_z_up r 1 5 h22)
    (cut9_7_z_up r 1 9 h24)
    (cut7_0_9_us r 7 h11)
    (cut7_5_9_us r 0 h8)
    (cut7_1_9_us r 5 h10)
    (cut7_9_z_us r 9 1 h17)

theorem seed23771 (r : Model) : Yes (asgn r) (seeds 23771) :=
  moveClause r 23771 (sparseMask 0x5101aa01c001df028102c202d4063d06c006d0087308f60957096e0a490b8130f330fb310131b731b9338334ab34ad352b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7105 r) rfl
  let h6 := neg h (eq7042 r) rfl
  let h7 := neg h (eq7041 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 1 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h13)
    (cut0_1_8_5s r h7)
    (cut0_9_8_us r 1 h9)
    (cut0_8_z_9s r 8 h10)
    (cut5_0_z_8s r 0 h12)
    (cut5_1_z_us r 0 5 h16)
    (cut5_9_z_us r 0 1 h14)
    (cut5_8_z_9s r 0 h8)
    (cut1_0_5_8s r h6)
    (cut1_5_z_us r 5 0 h15)
    (cut1_9_5_us r 1 h11)
    (cut1_8_5_9s r h5)
    (cut9_0_z_up r 1 8 h18)
    (cut9_5_z_up r 1 0 h22)
    (cut9_1_z_up r 1 5 h20)
    (cut9_8_z_up r 1 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_5_9_up r 0 h21)
    (cut8_1_9_up r 5 h19)
    (cut8_9_z_up r 9 1 h24)

theorem seed23781 (r : Model) : Yes (asgn r) (seeds 23781) :=
  moveClause r 23781 (sparseMask 0x4701df0281063d07c709bf09cd0a4d0b8130e930f1310b31853187318d321f3391339334a734a9353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq7040 r) rfl
  let h7 := neg h (eq7039 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 0 5 1 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h16)
    (cut0_1_7_5s r h7)
    (cut0_10_7_us r 1 h12)
    (cut0_7_z_10s r 7 h13)
    (cut5_0_z_7s r 0 h15)
    (cut5_1_z_us r 0 5 h20)
    (cut5_10_z_us r 0 1 h18)
    (cut5_7_z_10s r 0 h9)
    (cut1_0_5_7s r h6)
    (cut1_5_z_us r 5 0 h19)
    (cut1_10_5_us r 1 h14)
    (cut1_7_5_10s r h5)
    (cut10_0_z_up r 1 7)
    (cut10_5_z_up r 1 0)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut7_0_10_us r 7 h11)
    (cut7_5_10_us r 0 h8)
    (cut7_1_10_us r 5 h10)
    (cut7_10_z_us r 10 1 h17)

theorem seed23784 (r : Model) : Yes (asgn r) (seeds 23784) :=
  moveClause r 23784 (sparseMask 0x19008b01ab028102c3038f03d1063d065506c1087d088f08d50a410a5f0b813093309930f330f930fb322b322d330b330d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq6834 r) rfl
  let h6 := neg h (eq6833 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 5 2 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h11)
    (cut0_2_8_5s r h6)
    (cut0_1_8_us r 2 h13)
    (cut0_8_z_us r 8 1 h16)
    (cut5_0_z_8s r 0 h9)
    (cut5_2_z_us r 0 5 h21)
    (cut5_1_z_us r 0 2 h23)
    (cut5_8_z_us r 0 1 h14)
    (cut2_0_5_8s r h5)
    (cut2_5_z_us r 5 0 h18)
    (cut2_1_5_us r 2 h7)
    (cut2_8_5_us r 1 h10)
    (cut1_0_z_8s r 2 h12)
    (cut1_5_z_us r 2 0 h19)
    (cut1_2_z_5s r 2 h8)
    (cut1_8_z_us r 2 1 h15)
    (cut8_0_z_us r 1 8 h24)
    (cut8_5_z_us r 1 0 h17)
    (cut8_2_z_us r 1 5 h20)
    (cut8_1_z_us r 1 2 h22)

theorem seed23785 (r : Model) : Yes (asgn r) (seeds 23785) :=
  moveClause r 23785 (sparseMask 0x1f008b01c0028102d4038f03e2063d065506d00913092109570a490a5f0b81309f30a530fd31033105322b322d330f3311) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6836 r) rfl
  let h6 := neg h (eq6835 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h11)
    (cut0_2_9_5s r h6)
    (cut0_1_9_us r 2 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut5_0_z_9s r 0 h9)
    (cut5_2_z_us r 0 5 h19)
    (cut5_1_z_us r 0 2 h20)
    (cut5_9_z_us r 0 1 h14)
    (cut2_0_5_9s r h5)
    (cut2_5_z_us r 5 0 h17)
    (cut2_1_5_us r 2 h7)
    (cut2_9_5_us r 1 h10)
    (cut1_0_z_9s r 2 h12)
    (cut1_5_z_us r 2 0 h18)
    (cut1_2_z_5s r 2 h8)
    (cut1_9_z_us r 2 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_5_z_up r 1 0 h24)
    (cut9_2_z_up r 1 5 h23)
    (cut9_1_z_up r 1 2 h22)

theorem seed23786 (r : Model) : Yes (asgn r) (seeds 23786) :=
  moveClause r 23786 (sparseMask 0x25008b0281038f063d06550985099109bf0a4d0a5f0b8130ab30b13107310d310f322b322d33133315) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6838 r) rfl
  let h6 := neg h (eq6837 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 0 5 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h11)
    (cut0_2_10_5s r h6)
    (cut0_1_10_us r 2 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut5_0_z_10s r 0 h9)
    (cut5_2_z_us r 0 5 h19)
    (cut5_1_z_us r 0 2 h20)
    (cut5_10_z_us r 0 1 h14)
    (cut2_0_5_10s r h5)
    (cut2_5_z_us r 5 0 h17)
    (cut2_1_5_us r 2 h7)
    (cut2_10_5_us r 1 h10)
    (cut1_0_z_10s r 2 h12)
    (cut1_5_z_us r 2 0 h18)
    (cut1_2_z_5s r 2 h8)
    (cut1_10_z_us r 2 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)

theorem seed23787 (r : Model) : Yes (asgn r) (seeds 23787) :=
  moveClause r 23787 (sparseMask 0x1f008b01c0038f03e2049704ea0655066d06d00913093d09570a6d0b110b8130a330a930d130d530fd31033105330f3311) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6836 r) rfl
  let h6 := neg h (eq6835 r) rfl
  let h7 := neg h (eq6574 r) rfl
  let h8 := neg h (eq6573 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_2_9_5s r h6)
    (cut0_3_9_us r 2 h13)
    (cut0_9_z_us r 9 3 h16)
    (cut5_0_z_9s r 0 h7)
    (cut5_2_z_us r 0 5 h20)
    (cut5_3_z_us r 0 2 h19)
    (cut5_9_z_us r 0 3 h14)
    (cut2_0_5_9s r h5)
    (cut2_5_z_us r 5 0 h18)
    (cut2_3_5_us r 2 h11)
    (cut2_9_5_us r 3 h8)
    (cut3_0_z_9s r 2 h12)
    (cut3_5_z_us r 2 0 h17)
    (cut3_2_z_5s r 2 h10)
    (cut3_9_z_us r 2 3 h15)
    (cut9_0_z_up r 3 9 h21)
    (cut9_5_z_up r 3 0 h24)
    (cut9_2_z_up r 3 5 h22)
    (cut9_3_z_up r 3 2 h23)

theorem seed23788 (r : Model) : Yes (asgn r) (seeds 23788) :=
  moveClause r 23788 (sparseMask 0xdd0117014502f3038f0423047d0497052b057f059906250655066d068509e90a7d0b410b813071307730d130d530d930dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6554 r) rfl
  let h6 := neg h (eq6552 r) rfl
  let h7 := neg h (eq6550 r) rfl
  let h8 := neg h (eq6548 r) rfl
  let h9 := neg h (eq6503 r) rfl
  let h10 := neg h (eq6500 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 2 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h14)
    (cut0_2_z_5s r 3 h10)
    (cut0_4_z_us r 3 2 h17)
    (cut0_3_z_us r 3 4 h20)
    (cut5_0_z_us r 0 3 h22)
    (cut5_2_z_us r 0 5 h21)
    (cut5_4_z_us r 0 2 h15)
    (cut5_3_z_us r 0 4 h18)
    (cut2_0_5_us r 3 h9)
    (cut2_5_z_us r 5 0 h13)
    (cut2_4_5_us r 2 h6)
    (cut2_3_5_us r 4 h8)
    (cut4_0_z_us r 2 3 h23)
    (cut4_5_z_us r 2 0 h11)
    (cut4_2_z_5s r 2 h5)
    (cut4_3_z_us r 2 4 h19)
    (cut3_0_z_us r 4 3 h24)
    (cut3_5_z_us r 4 0 h12)
    (cut3_2_z_5s r 4 h7)
    (cut3_4_z_us r 4 2 h16)

theorem seed23789 (r : Model) : Yes (asgn r) (seeds 23789) :=
  moveClause r 23789 (sparseMask 0x1f008b01c0038f03e2059905ec0655068506d00913094b09570a7d0b710b8130c730c930d930dd30fd31033105330f3311) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6836 r) rfl
  let h6 := neg h (eq6835 r) rfl
  let h7 := neg h (eq6574 r) rfl
  let h8 := neg h (eq6573 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_2_9_5s r h6)
    (cut0_4_9_us r 2 h13)
    (cut0_9_z_us r 9 4 h16)
    (cut5_0_z_9s r 0 h7)
    (cut5_2_z_us r 0 5 h20)
    (cut5_4_z_us r 0 2 h19)
    (cut5_9_z_us r 0 4 h14)
    (cut2_0_5_9s r h5)
    (cut2_5_z_us r 5 0 h18)
    (cut2_4_5_us r 2 h11)
    (cut2_9_5_us r 4 h8)
    (cut4_0_z_9s r 2 h12)
    (cut4_5_z_us r 2 0 h17)
    (cut4_2_z_5s r 2 h10)
    (cut4_9_z_us r 2 4 h15)
    (cut9_0_z_up r 4 9 h21)
    (cut9_5_z_up r 4 0 h24)
    (cut9_2_z_up r 4 5 h22)
    (cut9_4_z_up r 4 2 h23)

theorem seed23790 (r : Model) : Yes (asgn r) (seeds 23790) :=
  moveClause r 23790 (sparseMask 0x145016d01e5029902f3038f03a706250655069b07030719076f0a4f0a970b8130713077307b308130e53121312534df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq244 r) rfl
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
  fiveTest r.q 0 5 2 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h19)
    (cut0_2_z_5s r 1 h13)
    (cut0_6_z_us r 1 2 h16)
    (cut0_1_z_6s r 1 h11)
    (cut5_0_z_us r 0 1 h24)
    (cut5_2_z_us r 0 5 h21)
    (cut5_6_z_us r 0 2 h14)
    (cut5_1_z_6s r 0 h7)
    (cut2_0_5_us r 1 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut2_6_5_us r 2 h9)
    (cut2_1_5_6s r h5)
    (cut6_0_z_us r 2 1 h23)
    (cut6_5_z_us r 2 0 h17)
    (cut6_2_z_us r 2 5 h20)
    (cut6_1_z_us r 2 6 h22)
    (cut1_0_6_us r 1 h10)
    (cut1_5_6_us r 0 h8)
    (cut1_2_6_5s r h6)
    (cut1_6_z_us r 6 2 h15)

theorem seed23795 (r : Model) : Yes (asgn r) (seeds 23795) :=
  moveClause r 23795 (sparseMask 0x145016d02f3038f03a7050f05b106250655069b0703075b076f09fd0a970b813071307730bb30bd30e532b932bb35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq649 r) rfl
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
  fiveTest r.q 0 5 2 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h19)
    (cut0_2_z_5s r 4 h13)
    (cut0_6_z_us r 4 2 h16)
    (cut0_4_z_6s r 4 h11)
    (cut5_0_z_us r 0 4 h24)
    (cut5_2_z_us r 0 5 h22)
    (cut5_6_z_us r 0 2 h14)
    (cut5_4_z_6s r 0 h7)
    (cut2_0_5_us r 4 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut2_6_5_us r 2 h9)
    (cut2_4_5_6s r h6)
    (cut6_0_z_us r 2 4 h23)
    (cut6_5_z_us r 2 0 h17)
    (cut6_2_z_us r 2 5 h21)
    (cut6_4_z_us r 2 6 h20)
    (cut4_0_6_us r 4 h10)
    (cut4_5_6_us r 0 h8)
    (cut4_2_6_5s r h5)
    (cut4_6_z_us r 6 2 h15)

theorem seed23802 (r : Model) : Yes (asgn r) (seeds 23802) :=
  moveClause r 23802 (sparseMask 0x145018f02f3038f03bd040d04c50625065506af07cb0807082d09e90aa10b8130713077308b309130ef3259325b35533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq520 r) rfl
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
  fiveTest r.q 0 5 2 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h19)
    (cut0_2_z_5s r 3 h13)
    (cut0_7_z_us r 3 2 h16)
    (cut0_3_z_7s r 3 h11)
    (cut5_0_z_us r 0 3 h24)
    (cut5_2_z_us r 0 5 h22)
    (cut5_7_z_us r 0 2 h14)
    (cut5_3_z_7s r 0 h7)
    (cut2_0_5_us r 3 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut2_7_5_us r 2 h9)
    (cut2_3_5_7s r h6)
    (cut7_0_z_us r 2 3 h23)
    (cut7_5_z_us r 2 0 h17)
    (cut7_2_z_us r 2 5 h21)
    (cut7_3_z_us r 2 7 h20)
    (cut3_0_7_us r 3 h10)
    (cut3_5_7_us r 0 h8)
    (cut3_2_7_5s r h5)
    (cut3_7_z_us r 7 2 h15)

theorem seed23807 (r : Model) : Yes (asgn r) (seeds 23807) :=
  moveClause r 23807 (sparseMask 0x19008b01ab038f03bd03d1065506af06c1082d084b086d08ef0aa10b8130ef30f330fb317131733179330b330d3357355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6834 r) rfl
  let h8 := neg h (eq6833 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 5 2 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h13)
    (cut0_2_8_5s r h8)
    (cut0_7_8_us r 2 h11)
    (cut0_8_z_7s r 8 h10)
    (cut5_0_z_8s r 0 h12)
    (cut5_2_z_us r 0 5 h23)
    (cut5_7_z_us r 0 2 h17)
    (cut5_8_z_7s r 0 h6)
    (cut2_0_5_8s r h7)
    (cut2_5_z_us r 5 0 h20)
    (cut2_7_5_us r 2 h14)
    (cut2_8_5_7s r h5)
    (cut7_0_z_8s r 2 h9)
    (cut7_5_z_us r 2 0 h19)
    (cut7_2_z_us r 2 5 h22)
    (cut7_8_z_us r 2 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_5_z_us r 7 0 h18)
    (cut8_2_z_us r 7 5 h21)
    (cut8_7_z_us r 7 2 h16)

theorem seed23826 (r : Model) : Yes (asgn r) (seeds 23826) :=
  moveClause r 23826 (sparseMask 0x25008b038f03e2065506d0095709810aaf0b8131033107310f31f331f53313331533873581) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6838 r) rfl
  let h8 := neg h (eq6837 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h12)
    (cut0_2_10_5s r h8)
    (cut0_9_10_us r 2 h10)
    (cut0_10_z_9s r 10 h9)
    (cut5_0_z_10s r 0 h11)
    (cut5_2_z_us r 0 5 h16)
    (cut5_9_z_us r 0 2 h14)
    (cut5_10_z_9s r 0 h6)
    (cut2_0_5_10s r h7)
    (cut2_5_z_us r 5 0 h15)
    (cut2_9_5_us r 2 h13)
    (cut2_10_5_9s r h5)
    (cut9_0_z_10p r 2)
    (cut9_5_z_up r 2 0 h18)
    (cut9_2_z_up r 2 5 h17)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_5_z_up r 9 0)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)

theorem seed23835 (r : Model) : Yes (asgn r) (seeds 23835) :=
  moveClause r 23835 (sparseMask 0x1f00c501c0028102d4049704ea063d066d06d00913092109570a490ac30b81309f30a530cf30d330fd3105323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6549 r) rfl
  let h11 := neg h (eq6547 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 3 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_3_9_5s r h6)
    (cut0_1_9_us r 3 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut5_0_z_9s r 0 h8)
    (cut5_3_z_us r 0 5 h19)
    (cut5_1_z_us r 0 3 h20)
    (cut5_9_z_us r 0 1 h14)
    (cut3_0_5_9s r h5)
    (cut3_5_z_us r 5 0 h17)
    (cut3_1_5_us r 3 h10)
    (cut3_9_5_us r 1 h7)
    (cut1_0_z_9s r 3 h12)
    (cut1_5_z_us r 3 0 h18)
    (cut1_3_z_5s r 3 h11)
    (cut1_9_z_us r 3 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_5_z_up r 1 0 h24)
    (cut9_3_z_up r 1 5 h23)
    (cut9_1_z_up r 1 3 h22)

theorem seed23836 (r : Model) : Yes (asgn r) (seeds 23836) :=
  moveClause r 23836 (sparseMask 0x2500c502810497063d066d0985099109bf0a4d0ac30b8130ab30b130cf30d33107310f323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6549 r) rfl
  let h11 := neg h (eq6547 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 0 5 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h9)
    (cut0_3_10_5s r h6)
    (cut0_1_10_us r 3 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut5_0_z_10s r 0 h8)
    (cut5_3_z_us r 0 5 h19)
    (cut5_1_z_us r 0 3 h20)
    (cut5_10_z_us r 0 1 h14)
    (cut3_0_5_10s r h5)
    (cut3_5_z_us r 5 0 h17)
    (cut3_1_5_us r 3 h10)
    (cut3_10_5_us r 1 h7)
    (cut1_0_z_10s r 3 h12)
    (cut1_5_z_us r 3 0 h18)
    (cut1_3_z_5s r 3 h11)
    (cut1_10_z_us r 3 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed23837 (r : Model) : Yes (asgn r) (seeds 23837) :=
  moveClause r 23837 (sparseMask 0x1f00c501c0038f03e2049704ea0655066d06d00913092f09570aaf0ad10b8130a130a730d130d530fd3105323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_3_9_5s r h6)
    (cut0_2_9_us r 3 h13)
    (cut0_9_z_us r 9 2 h16)
    (cut5_0_z_9s r 0 h8)
    (cut5_3_z_us r 0 5 h19)
    (cut5_2_z_us r 0 3 h20)
    (cut5_9_z_us r 0 2 h14)
    (cut3_0_5_9s r h5)
    (cut3_5_z_us r 5 0 h17)
    (cut3_2_5_us r 3 h10)
    (cut3_9_5_us r 2 h7)
    (cut2_0_z_9s r 3 h12)
    (cut2_5_z_us r 3 0 h18)
    (cut2_3_z_5s r 3 h11)
    (cut2_9_z_us r 3 2 h15)
    (cut9_0_z_up r 2 9 h21)
    (cut9_5_z_up r 2 0 h24)
    (cut9_3_z_up r 2 5 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed23838 (r : Model) : Yes (asgn r) (seeds 23838) :=
  moveClause r 23838 (sparseMask 0x2500c5038f04970655066d0985099d09bf0ab30ad10b8130ad30b330d130d53107310f323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 0 5 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h9)
    (cut0_3_10_5s r h6)
    (cut0_2_10_us r 3 h13)
    (cut0_10_z_us r 10 2 h16)
    (cut5_0_z_10s r 0 h8)
    (cut5_3_z_us r 0 5 h19)
    (cut5_2_z_us r 0 3 h20)
    (cut5_10_z_us r 0 2 h14)
    (cut3_0_5_10s r h5)
    (cut3_5_z_us r 5 0 h17)
    (cut3_2_5_us r 3 h10)
    (cut3_10_5_us r 2 h7)
    (cut2_0_z_10s r 3 h12)
    (cut2_5_z_us r 3 0 h18)
    (cut2_3_z_5s r 3 h11)
    (cut2_10_z_us r 3 2 h15)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)

theorem seed23839 (r : Model) : Yes (asgn r) (seeds 23839) :=
  moveClause r 23839 (sparseMask 0xa30117014503150375038f04010497052b0563059906250655066d068509d10adf0b330b813073307930d130d5322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6550 r) rfl
  let h8 := neg h (eq6548 r) rfl
  let h9 := neg h (eq6504 r) rfl
  let h10 := neg h (eq6501 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h14)
    (cut0_3_z_5s r 2 h10)
    (cut0_4_z_us r 2 3 h17)
    (cut0_2_z_us r 2 4 h21)
    (cut5_0_z_us r 0 2 h22)
    (cut5_3_z_us r 0 5 h18)
    (cut5_4_z_us r 0 3 h15)
    (cut5_2_z_us r 0 4 h19)
    (cut3_0_5_us r 2 h9)
    (cut3_5_z_us r 5 0 h12)
    (cut3_4_5_us r 3 h6)
    (cut3_2_5_us r 4 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_5_z_us r 3 0 h11)
    (cut4_3_z_5s r 3 h5)
    (cut4_2_z_us r 3 4 h20)
    (cut2_0_z_us r 4 2 h24)
    (cut2_5_z_us r 4 0 h13)
    (cut2_3_z_5s r 4 h8)
    (cut2_4_z_us r 4 3 h16)

end ElevenFiveSAT
