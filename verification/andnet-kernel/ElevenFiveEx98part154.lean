import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24640 (r : Model) : Yes (asgn r) (seeds 24640) :=
  moveClause r 24640 (sparseMask 0x6501a6060f06af06c1082d084b086508ef097d09cc09d00c0b3185318d31c133573371343f344137ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_5_10_7s r h7)
    (cut0_8_10_5s r h8)
    (cut0_10_z_8s r 10 h10)
    (cut7_0_z_10s r 0 h11)
    (cut7_5_z_us r 0 7 h17)
    (cut7_8_z_us r 0 5 h13)
    (cut7_10_z_8p r 0 h19)
    (cut5_0_7_10s r h6)
    (cut5_7_z_us r 7 0 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h5)
    (cut8_0_z_10p r 5 h18)
    (cut8_7_z_us r 5 0 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed24641 (r : Model) : Yes (asgn r) (seeds 24641) :=
  moveClause r 24641 (sparseMask 0x25013501a606af06c1082d084b086508ef097d09cc09d00c0b3185318d31c133573371343f344137ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 7 5 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_5_10_7s r h7)
    (cut0_8_10_5s r h8)
    (cut0_10_z_8s r 10 h10)
    (cut7_0_z_10s r 0 h11)
    (cut7_5_z_us r 0 7 h17)
    (cut7_8_z_us r 0 5 h13)
    (cut7_10_z_8p r 0 h19)
    (cut5_0_7_10s r h6)
    (cut5_7_z_us r 7 0 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h5)
    (cut8_0_z_10p r 5 h18)
    (cut8_7_z_us r 5 0 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed24642 (r : Model) : Yes (asgn r) (seeds 24642) :=
  moveClause r 24642 (sparseMask 0x18f01c0052105ec060f06af06d007cb082d085608fd096909fd0c0b30c730c930e930f130ff32b532eb32ed335b37cf37d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7444 r) rfl
  let h6 := neg h (eq7443 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6544 r) rfl
  let h15 := neg h (eq6543 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_5_z_7s r 4 h13)
    (cut0_9_z_5s r 4 h11)
    (cut0_4_z_9s r 4 h15)
    (cut7_0_z_us r 0 4 h20)
    (cut7_5_z_us r 0 7 h19)
    (cut7_9_z_us r 0 5 h16)
    (cut7_4_z_9s r 0 h8)
    (cut5_0_7_us r 4 h12)
    (cut5_7_z_us r 7 0 h17)
    (cut5_9_7_us r 5 h7)
    (cut5_4_7_9s r h5)
    (cut9_0_z_up r 5 4 h21)
    (cut9_7_z_up r 5 0 h24)
    (cut9_5_z_up r 5 7 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut4_0_9_us r 4 h14)
    (cut4_7_9_us r 0 h9)
    (cut4_5_9_7s r h6)
    (cut4_9_z_5s r 9 h10)

theorem seed24645 (r : Model) : Yes (asgn r) (seeds 24645) :=
  moveClause r 24645 (sparseMask 0x3d018f01c0060f06af06d006f9079e082d085608fd096109690c0b312b313d3145335b337533cd33cf33f933fb37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6931 r) rfl
  let h10 := neg h (eq6930 r) rfl
  let h11 := neg h (eq6886 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_5_6_7s r h10)
    (cut0_9_6_5s r h11)
    (cut0_6_z_9s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_5_z_us r 0 7 h19)
    (cut7_9_z_us r 0 5 h16)
    (cut7_6_z_9s r 0 h7)
    (cut5_0_7_6s r h9)
    (cut5_7_z_us r 7 0 h18)
    (cut5_9_7_us r 5 h12)
    (cut5_6_7_9s r h6)
    (cut9_0_z_up r 5 6 h21)
    (cut9_7_z_up r 5 0 h24)
    (cut9_5_z_up r 5 7 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut6_0_9_us r 6 h13)
    (cut6_7_9_us r 0 h8)
    (cut6_5_9_7s r h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed24647 (r : Model) : Yes (asgn r) (seeds 24647) :=
  moveClause r 24647 (sparseMask 0x5101aa01c0060f06af06c006d0082d084a0856087308ee08f608fd0969096e0c0b3171317931b7335b33813437343937f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6892 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_5_8_7s r h7)
    (cut0_9_8_5s r h8)
    (cut0_8_z_9s r 8 h10)
    (cut7_0_z_8s r 0 h11)
    (cut7_5_z_us r 0 7 h15)
    (cut7_9_z_us r 0 5 h13)
    (cut7_8_z_9p r 0 h22)
    (cut5_0_7_8s r h6)
    (cut5_7_z_us r 7 0 h14)
    (cut5_9_7_us r 5 h9)
    (cut5_8_7_9s r h5)
    (cut9_0_z_up r 5 8 h17)
    (cut9_7_z_up r 5 0 h21)
    (cut9_5_z_up r 5 7 h19)
    (cut9_8_z_up r 5 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_5_9_up r 7 h18)
    (cut8_9_z_up r 9 5 h24)

theorem seed24649 (r : Model) : Yes (asgn r) (seeds 24649) :=
  moveClause r 24649 (sparseMask 0x18f041f060f06af07cb082d097109cd09e90c0b30af30b530e930f13109323b32a732a9335f37b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6534 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_5_z_7s r 3 h13)
    (cut0_10_z_5s r 3 h11)
    (cut0_3_z_10s r 3 h15)
    (cut7_0_z_us r 0 3 h20)
    (cut7_5_z_us r 0 7 h19)
    (cut7_10_z_us r 0 5 h16)
    (cut7_3_z_10s r 0 h8)
    (cut5_0_7_us r 3 h12)
    (cut5_7_z_us r 7 0 h17)
    (cut5_10_7_us r 5 h7)
    (cut5_3_7_10s r h5)
    (cut10_0_z_up r 5 3)
    (cut10_7_z_up r 5 0)
    (cut10_5_z_up r 5 7)
    (cut10_3_z_up r 5 10)
    (cut3_0_10_us r 3 h14)
    (cut3_7_10_us r 0 h9)
    (cut3_5_10_7s r h6)
    (cut3_10_z_5s r 10 h10)

theorem seed24652 (r : Model) : Yes (asgn r) (seeds 24652) :=
  moveClause r 24652 (sparseMask 0x3d018f060f06af06ff082d097109c709cd0c0b312b3147314f335f338933cd33cf3407340937f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6931 r) rfl
  let h10 := neg h (eq6930 r) rfl
  let h11 := neg h (eq6896 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h15)
    (cut0_5_6_7s r h10)
    (cut0_10_6_5s r h11)
    (cut0_6_z_10s r 6 h14)
    (cut7_0_z_us r 0 6 h20)
    (cut7_5_z_us r 0 7 h19)
    (cut7_10_z_us r 0 5 h16)
    (cut7_6_z_10s r 0 h7)
    (cut5_0_7_6s r h9)
    (cut5_7_z_us r 7 0 h18)
    (cut5_10_7_us r 5 h12)
    (cut5_6_7_10s r h6)
    (cut10_0_z_up r 5 6)
    (cut10_7_z_up r 5 0)
    (cut10_5_z_up r 5 7)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h13)
    (cut6_7_10_us r 0 h8)
    (cut6_5_10_7s r h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed24654 (r : Model) : Yes (asgn r) (seeds 24654) :=
  moveClause r 24654 (sparseMask 0x5101a6060f06af06be082d0848087908ec097109cd09d00c0b3171317931bf335f33953437343937fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq6984 r) rfl
  let h7 := neg h (eq6983 r) rfl
  let h8 := neg h (eq6902 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_5_8_7s r h7)
    (cut0_10_8_5s r h8)
    (cut0_8_z_10s r 8 h10)
    (cut7_0_z_8s r 0 h11)
    (cut7_5_z_us r 0 7 h15)
    (cut7_10_z_us r 0 5 h13)
    (cut7_8_z_10p r 0 h19)
    (cut5_0_7_8s r h6)
    (cut5_7_z_us r 7 0 h14)
    (cut5_10_7_us r 5 h9)
    (cut5_8_7_10s r h5)
    (cut10_0_z_up r 5 8)
    (cut10_7_z_up r 5 0)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_5_10_up r 7 h17)
    (cut8_10_z_up r 10 5 h20)

theorem seed24656 (r : Model) : Yes (asgn r) (seeds 24656) :=
  moveClause r 24656 (sparseMask 0x5b060f06af082d090f0966097109cd0c0b317b318331f3335f3399343b343d37fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6904 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h12)
    (cut0_5_9_7s r h7)
    (cut0_10_9_5s r h8)
    (cut0_9_z_10s r 9 h10)
    (cut7_0_z_9s r 0 h11)
    (cut7_5_z_us r 0 7 h15)
    (cut7_10_z_us r 0 5 h13)
    (cut7_9_z_10p r 0 h16)
    (cut5_0_7_9s r h6)
    (cut5_7_z_us r 7 0 h14)
    (cut5_10_7_us r 5 h9)
    (cut5_9_7_10s r h5)
    (cut10_0_z_up r 5 9)
    (cut10_7_z_up r 5 0)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)

theorem seed24657 (r : Model) : Yes (asgn r) (seeds 24657) :=
  moveClause r 24657 (sparseMask 0xdd018f01e502af042304c506ed078107cb0807083d09e909f90c0b307b3081311131153129312d31313169316d325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 6 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_6_z_7s r 3 h11)
    (cut0_1_z_6s r 3 h15)
    (cut0_3_z_us r 3 1 h21)
    (cut7_0_z_us r 0 3 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_1_z_us r 0 6 h22)
    (cut7_3_z_us r 0 1 h20)
    (cut6_0_7_us r 3 h9)
    (cut6_7_z_us r 7 0 h16)
    (cut6_1_7_us r 6 h7)
    (cut6_3_7_us r 1 h5)
    (cut1_0_6_us r 3 h14)
    (cut1_7_6_us r 0 h10)
    (cut1_6_z_7s r 6 h8)
    (cut1_3_6_us r 1 h13)
    (cut3_0_z_us r 1 3 h24)
    (cut3_7_z_us r 1 0 h17)
    (cut3_6_z_7s r 1 h6)
    (cut3_1_z_6s r 1 h12)

theorem seed24658 (r : Model) : Yes (asgn r) (seeds 24658) :=
  moveClause r 24658 (sparseMask 0x25015d01e502af0781083d098509cd0a4d0c0b312d314b3169316d3185318d33e7344b344d34c334c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7054 r) rfl
  let h6 := neg h (eq7053 r) rfl
  let h7 := neg h (eq6994 r) rfl
  let h8 := neg h (eq6993 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 0 7 6 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_6_10_7s r h8)
    (cut0_1_10_6s r h6)
    (cut0_10_z_us r 10 1 h17)
    (cut7_0_z_10s r 0 h10)
    (cut7_6_z_us r 0 7 h19)
    (cut7_1_z_us r 0 6 h20)
    (cut7_10_z_us r 0 1 h16)
    (cut6_0_7_10s r h7)
    (cut6_7_z_us r 7 0 h18)
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut1_0_6_10s r h5)
    (cut1_7_6_us r 0 h15)
    (cut1_6_z_7s r 6 h13)
    (cut1_10_6_us r 1 h14)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)

theorem seed24659 (r : Model) : Yes (asgn r) (seeds 24659) :=
  moveClause r 24659 (sparseMask 0x69018f020102af02f903bd06ed078107cb07df083d0a4f0a5f0c0b307d30833129312f31313169316b316d316f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 6 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_6_z_7s r 1 h13)
    (cut0_2_z_6s r 1 h15)
    (cut0_1_z_us r 1 2 h22)
    (cut7_0_z_us r 0 1 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_2_z_us r 0 6 h20)
    (cut7_1_z_us r 0 2 h21)
    (cut6_0_7_us r 1 h11)
    (cut6_7_z_us r 7 0 h16)
    (cut6_2_7_us r 6 h7)
    (cut6_1_7_us r 2 h8)
    (cut2_0_6_us r 1 h14)
    (cut2_7_6_us r 0 h12)
    (cut2_6_z_7s r 6 h9)
    (cut2_1_6_us r 2 h5)
    (cut1_0_z_us r 2 1 h24)
    (cut1_7_z_us r 2 0 h17)
    (cut1_6_z_7s r 2 h10)
    (cut1_2_z_6s r 2 h6)

theorem seed24660 (r : Model) : Yes (asgn r) (seeds 24660) :=
  moveClause r 24660 (sparseMask 0x25015d02f903bd0781083d098509cd0ab30c0b312f314d316b316f3185318d33a933ab33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6913 r) rfl
  let h9 := neg h (eq6912 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 0 7 6 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_6_10_7s r h6)
    (cut0_2_10_6s r h9)
    (cut0_10_z_us r 10 2 h17)
    (cut7_0_z_10s r 0 h10)
    (cut7_6_z_us r 0 7 h19)
    (cut7_2_z_us r 0 6 h20)
    (cut7_10_z_us r 0 2 h16)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h18)
    (cut6_2_7_us r 6 h12)
    (cut6_10_7_us r 2 h7)
    (cut2_0_6_10s r h8)
    (cut2_7_6_us r 0 h15)
    (cut2_6_z_7s r 6 h13)
    (cut2_10_6_us r 2 h14)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_6_z_up r 2 7)
    (cut10_2_z_up r 2 6)

theorem seed24661 (r : Model) : Yes (asgn r) (seeds 24661) :=
  moveClause r 24661 (sparseMask 0x69018f020102af040704c506ed078107cb07df083d0a4f0ac30c0b307f308531113115312931313169316d3249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 6 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_6_z_7s r 1 h11)
    (cut0_3_z_6s r 1 h15)
    (cut0_1_z_us r 1 3 h22)
    (cut7_0_z_us r 0 1 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_3_z_us r 0 6 h20)
    (cut7_1_z_us r 0 3 h21)
    (cut6_0_7_us r 1 h10)
    (cut6_7_z_us r 7 0 h16)
    (cut6_3_7_us r 6 h5)
    (cut6_1_7_us r 3 h8)
    (cut3_0_6_us r 1 h14)
    (cut3_7_6_us r 0 h7)
    (cut3_6_z_7s r 6 h6)
    (cut3_1_6_us r 3 h12)
    (cut1_0_z_us r 3 1 h24)
    (cut1_7_z_us r 3 0 h17)
    (cut1_6_z_7s r 3 h9)
    (cut1_3_z_6s r 3 h13)

theorem seed24662 (r : Model) : Yes (asgn r) (seeds 24662) :=
  moveClause r 24662 (sparseMask 0x69018f020102af050f05c706ed078107cb07df083d0a4f0b250c0b30bb30bd3119311d312931313169316d32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 6 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_6_z_7s r 1 h11)
    (cut0_4_z_6s r 1 h15)
    (cut0_1_z_us r 1 4 h22)
    (cut7_0_z_us r 0 1 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_4_z_us r 0 6 h20)
    (cut7_1_z_us r 0 4 h21)
    (cut6_0_7_us r 1 h10)
    (cut6_7_z_us r 7 0 h16)
    (cut6_4_7_us r 6 h5)
    (cut6_1_7_us r 4 h8)
    (cut4_0_6_us r 1 h14)
    (cut4_7_6_us r 0 h7)
    (cut4_6_z_7s r 6 h6)
    (cut4_1_6_us r 4 h12)
    (cut1_0_z_us r 4 1 h24)
    (cut1_7_z_us r 4 0 h17)
    (cut1_6_z_7s r 4 h9)
    (cut1_4_z_6s r 4 h13)

theorem seed24663 (r : Model) : Yes (asgn r) (seeds 24663) :=
  moveClause r 24663 (sparseMask 0xa3018f031503bd050f05c706ed078107cb07f3083d09d10b330c0b30bb30bd311b311f31293131316b316f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 6 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_6_z_7s r 2 h11)
    (cut0_4_z_6s r 2 h15)
    (cut0_2_z_us r 2 4 h22)
    (cut7_0_z_us r 0 2 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_4_z_us r 0 6 h20)
    (cut7_2_z_us r 0 4 h21)
    (cut6_0_7_us r 2 h10)
    (cut6_7_z_us r 7 0 h16)
    (cut6_4_7_us r 6 h5)
    (cut6_2_7_us r 4 h8)
    (cut4_0_6_us r 2 h14)
    (cut4_7_6_us r 0 h7)
    (cut4_6_z_7s r 6 h6)
    (cut4_2_6_us r 4 h12)
    (cut2_0_z_us r 4 2 h24)
    (cut2_7_z_us r 4 0 h17)
    (cut2_6_z_7s r 4 h9)
    (cut2_4_z_6s r 4 h13)

theorem seed24664 (r : Model) : Yes (asgn r) (seeds 24664) :=
  moveClause r 24664 (sparseMask 0xdd018f042304c5050f05c706ed078107cb0807083d09e90b410c0b30bb30bd3129313132413243325d325f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_6_z_7s r 3 h13)
    (cut0_4_z_6s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut7_0_z_us r 0 3 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_4_z_us r 0 6 h20)
    (cut7_3_z_us r 0 4 h21)
    (cut6_0_7_us r 3 h12)
    (cut6_7_z_us r 7 0 h16)
    (cut6_4_7_us r 6 h5)
    (cut6_3_7_us r 4 h8)
    (cut4_0_6_us r 3 h14)
    (cut4_7_6_us r 0 h7)
    (cut4_6_z_7s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_7_z_us r 4 0 h17)
    (cut3_6_z_7s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed24665 (r : Model) : Yes (asgn r) (seeds 24665) :=
  moveClause r 24665 (sparseMask 0x330145018f050f05c7062506af06ed0781082d083d0b4d0c0b30eb313132b932bb32bd32c932cb332b332d333f33513353) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6869 r) rfl
  let h6 := neg h (eq6868 r) rfl
  let h7 := neg h (eq6859 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6793 r) rfl
  let h14 := neg h (eq6792 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6561 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 6 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h16)
    (cut0_6_5_7s r h7)
    (cut0_4_5_6s r h9)
    (cut0_5_z_us r 5 4 h21)
    (cut7_0_z_us r 0 5 h23)
    (cut7_6_z_us r 0 7 h19)
    (cut7_4_z_us r 0 6 h22)
    (cut7_5_z_us r 0 4 h20)
    (cut6_0_7_us r 5 h15)
    (cut6_7_z_us r 7 0 h17)
    (cut6_4_7_us r 6 h10)
    (cut6_5_7_us r 4 h5)
    (cut4_0_6_5s r h8)
    (cut4_7_6_us r 0 h12)
    (cut4_6_z_7s r 6 h11)
    (cut4_5_6_us r 4 h14)
    (cut5_0_z_us r 4 5 h24)
    (cut5_7_z_us r 4 0 h18)
    (cut5_6_z_7s r 4 h6)
    (cut5_4_z_6s r 4 h13)

theorem seed24666 (r : Model) : Yes (asgn r) (seeds 24666) :=
  moveClause r 24666 (sparseMask 0x5101ab050f05c705db06ed07810791083d084b087d08ef0b6b0c0b3171317932bd32bf32c932cb33c133c333df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6925 r) rfl
  let h9 := neg h (eq6924 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6628 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 6 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h15)
    (cut0_6_8_7s r h6)
    (cut0_4_8_6s r h9)
    (cut0_8_z_us r 8 4 h17)
    (cut7_0_z_8s r 0 h14)
    (cut7_6_z_us r 0 7 h21)
    (cut7_4_z_us r 0 6 h23)
    (cut7_8_z_us r 0 4 h16)
    (cut6_0_7_8s r h5)
    (cut6_7_z_us r 7 0 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_8_7_us r 4 h7)
    (cut4_0_6_8s r h8)
    (cut4_7_6_us r 0 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_8_6_us r 4 h12)
    (cut8_0_z_us r 4 8 h24)
    (cut8_7_z_us r 4 0 h18)
    (cut8_6_z_us r 4 7 h20)
    (cut8_4_z_us r 4 6 h22)

theorem seed24667 (r : Model) : Yes (asgn r) (seeds 24667) :=
  moveClause r 24667 (sparseMask 0x18f01df02af060906af06ed078107cb083d0a4f0c0b306f307530df30e730ed3121312531293131316d33413351335334ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6502 r) rfl
  let h18 := neg h (eq6499 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h20)
    (cut0_6_z_7s r 1 h11)
    (cut0_5_z_6s r 1 h16)
    (cut0_1_z_5s r 1 h18)
    (cut7_0_z_us r 0 1 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h22)
    (cut7_1_z_us r 0 5 h23)
    (cut6_0_7_us r 1 h10)
    (cut6_7_z_us r 7 0 h19)
    (cut6_5_7_us r 6 h6)
    (cut6_1_7_us r 5 h9)
    (cut5_0_6_us r 1 h15)
    (cut5_7_6_us r 0 h8)
    (cut5_6_z_7s r 6 h7)
    (cut5_1_6_us r 5 h12)
    (cut1_0_5_us r 1 h17)
    (cut1_7_5_us r 0 h14)
    (cut1_6_5_7s r h5)
    (cut1_5_z_6s r 5 h13)

theorem seed24668 (r : Model) : Yes (asgn r) (seeds 24668) :=
  moveClause r 24668 (sparseMask 0x18f02f303bd060906af06ed078107cb083d09d10c0b3071307730df30e730ef3123312731293131316f334133513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6627 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h20)
    (cut0_6_z_7s r 2 h11)
    (cut0_5_z_6s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut7_0_z_us r 0 2 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h22)
    (cut7_2_z_us r 0 5 h23)
    (cut6_0_7_us r 2 h10)
    (cut6_7_z_us r 7 0 h19)
    (cut6_5_7_us r 6 h6)
    (cut6_2_7_us r 5 h9)
    (cut5_0_6_us r 2 h15)
    (cut5_7_6_us r 0 h8)
    (cut5_6_z_7s r 6 h7)
    (cut5_2_6_us r 5 h12)
    (cut2_0_5_us r 2 h17)
    (cut2_7_5_us r 0 h14)
    (cut2_6_5_7s r h5)
    (cut2_5_z_6s r 5 h13)

theorem seed24669 (r : Model) : Yes (asgn r) (seeds 24669) :=
  moveClause r 24669 (sparseMask 0x5101ab060906af06c106ed07810791083d084b086508ef0c0b30f531713179334133453351335333d133d333df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6628 r) rfl
  let h16 := neg h (eq6566 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h15)
    (cut0_6_8_7s r h6)
    (cut0_5_8_6s r h9)
    (cut0_8_z_5s r 8 h16)
    (cut7_0_z_8s r 0 h14)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h23)
    (cut7_8_z_us r 0 5 h17)
    (cut6_0_7_8s r h5)
    (cut6_7_z_us r 7 0 h19)
    (cut6_5_7_us r 6 h10)
    (cut6_8_7_us r 5 h7)
    (cut5_0_6_8s r h8)
    (cut5_7_6_us r 0 h13)
    (cut5_6_z_7s r 6 h11)
    (cut5_8_6_us r 5 h12)
    (cut8_0_z_us r 5 8 h24)
    (cut8_7_z_us r 5 0 h18)
    (cut8_6_z_us r 5 7 h20)
    (cut8_5_z_us r 5 6 h22)

theorem seed24670 (r : Model) : Yes (asgn r) (seeds 24670) :=
  moveClause r 24670 (sparseMask 0x18f01ab01f102c306ed0781079107cb083d084b086908ef0a4f0c0b30933099312931313135313731af31b333df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h19)
    (cut0_6_z_7s r 1 h13)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut7_0_z_us r 0 1 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_1_z_8s r 0 h8)
    (cut6_0_7_us r 1 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_1_7_8s r h5)
    (cut8_0_z_us r 6 1 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h22)
    (cut1_0_8_us r 1 h14)
    (cut1_7_8_us r 0 h9)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h10)

theorem seed24671 (r : Model) : Yes (asgn r) (seeds 24671) :=
  moveClause r 24671 (sparseMask 0x18f01ab030503d106ed0781079107cb083d084b086908ef09d10c0b3095309b312931313135313931b131b533df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h19)
    (cut0_6_z_7s r 2 h13)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut7_0_z_us r 0 2 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_2_z_8s r 0 h8)
    (cut6_0_7_us r 2 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_2_7_8s r h5)
    (cut8_0_z_us r 6 2 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_2_z_us r 6 8 h22)
    (cut2_0_8_us r 2 h14)
    (cut2_7_8_us r 0 h9)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h10)

theorem seed24672 (r : Model) : Yes (asgn r) (seeds 24672) :=
  moveClause r 24672 (sparseMask 0x18f01ab041304d906ed0781079107cb083d084b086908ef09e90c0b3097309d312931313135324b3277327933df379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_6_z_7s r 3 h13)
    (cut0_8_z_6s r 3 h11)
    (cut0_3_z_8s r 3 h15)
    (cut7_0_z_us r 0 3 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_3_z_8s r 0 h8)
    (cut6_0_7_us r 3 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_3_7_8s r h5)
    (cut8_0_z_us r 6 3 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_3_z_us r 6 8 h22)
    (cut3_0_8_us r 3 h14)
    (cut3_7_8_us r 0 h9)
    (cut3_6_8_7s r h6)
    (cut3_8_z_6s r 8 h10)

theorem seed24673 (r : Model) : Yes (asgn r) (seeds 24673) :=
  moveClause r 24673 (sparseMask 0x18f01ab051b05db06ed0781079107cb083d084b086908ef09fd0c0b30c330c531293131313532bf32db32dd33df37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h19)
    (cut0_6_z_7s r 4 h13)
    (cut0_8_z_6s r 4 h11)
    (cut0_4_z_8s r 4 h15)
    (cut7_0_z_us r 0 4 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_4_z_8s r 0 h8)
    (cut6_0_7_us r 4 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_4_7_8s r h5)
    (cut8_0_z_us r 6 4 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_4_z_us r 6 8 h22)
    (cut4_0_8_us r 4 h14)
    (cut4_7_8_us r 0 h9)
    (cut4_6_8_7s r h6)
    (cut4_8_z_6s r 8 h10)

theorem seed24674 (r : Model) : Yes (asgn r) (seeds 24674) :=
  moveClause r 24674 (sparseMask 0x33018f01ab061506c106ed07810791083d084b086908ef0c0b30eb30f330fb3131333f334533613369336b33df37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6876 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6859 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6569 r) rfl
  let h15 := neg h (eq6565 r) rfl
  let h16 := neg h (eq6561 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h16)
    (cut0_6_5_7s r h12)
    (cut0_8_5_6s r h10)
    (cut0_5_z_8s r 5 h15)
    (cut7_0_z_us r 0 5 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h17)
    (cut7_5_z_8s r 0 h8)
    (cut6_0_7_us r 5 h13)
    (cut6_7_z_us r 7 0 h19)
    (cut6_8_7_us r 6 h7)
    (cut6_5_7_8s r h5)
    (cut8_0_z_us r 6 5 h23)
    (cut8_7_z_us r 6 0 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_5_z_us r 6 8 h22)
    (cut5_0_8_us r 5 h14)
    (cut5_7_8_us r 0 h9)
    (cut5_6_8_7s r h6)
    (cut5_8_z_6s r 8 h11)

theorem seed24675 (r : Model) : Yes (asgn r) (seeds 24675) :=
  moveClause r 24675 (sparseMask 0x5b01aa01c006ed07810791079e083d084b0856086908ef08f6090909600968096e0c0b317b318331b933df33ef34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_6_9_7s r h6)
    (cut0_8_9_6s r h7)
    (cut0_9_z_8s r 9 h9)
    (cut7_0_z_9s r 0 h10)
    (cut7_6_z_us r 0 7 h16)
    (cut7_8_z_us r 0 6 h12)
    (cut7_9_z_8p r 0 h23)
    (cut6_0_7_9s r h5)
    (cut6_7_z_us r 7 0 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_9_7_8p r h22)
    (cut8_0_z_9p r 6 h17)
    (cut8_7_z_us r 6 0 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_0_z_up r 8 9 h18)
    (cut9_7_z_up r 8 0 h20)
    (cut9_6_z_up r 8 7 h19)
    (cut9_8_z_up r 8 6 h21)

theorem seed24676 (r : Model) : Yes (asgn r) (seeds 24676) :=
  moveClause r 24676 (sparseMask 0x6501a606ed07810791083d084b086908ef097d09c609cc09d00c0b3185318d31c133df33f3344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_6_10_7s r h6)
    (cut0_8_10_6s r h7)
    (cut0_10_z_8s r 10 h9)
    (cut7_0_z_10s r 0 h10)
    (cut7_6_z_us r 0 7 h16)
    (cut7_8_z_us r 0 6 h12)
    (cut7_10_z_8p r 0 h19)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_0_z_10p r 6 h17)
    (cut8_7_z_us r 6 0 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed24677 (r : Model) : Yes (asgn r) (seeds 24677) :=
  moveClause r 24677 (sparseMask 0x25015d01a607810791083d084b086908ef097d09c609cc09d00c0b3185318d31c133df33f3344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 7 6 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_6_10_7s r h6)
    (cut0_8_10_6s r h7)
    (cut0_10_z_8s r 10 h9)
    (cut7_0_z_10s r 0 h10)
    (cut7_6_z_us r 0 7 h16)
    (cut7_8_z_us r 0 6 h12)
    (cut7_10_z_8p r 0 h19)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_0_z_10p r 6 h17)
    (cut8_7_z_us r 6 0 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed24678 (r : Model) : Yes (asgn r) (seeds 24678) :=
  moveClause r 24678 (sparseMask 0x18f01c0052105ec06ed0781079e07cb083d08560901096909fd0c0b30c730c931293131313f32c132eb32ed33e337d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6544 r) rfl
  let h15 := neg h (eq6543 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_6_z_7s r 4 h13)
    (cut0_9_z_6s r 4 h11)
    (cut0_4_z_9s r 4 h15)
    (cut7_0_z_us r 0 4 h20)
    (cut7_6_z_us r 0 7 h19)
    (cut7_9_z_us r 0 6 h16)
    (cut7_4_z_9s r 0 h8)
    (cut6_0_7_us r 4 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut6_9_7_us r 6 h7)
    (cut6_4_7_9s r h5)
    (cut9_0_z_up r 6 4 h21)
    (cut9_7_z_up r 6 0 h24)
    (cut9_6_z_up r 6 7 h23)
    (cut9_4_z_up r 6 9 h22)
    (cut4_0_9_us r 4 h14)
    (cut4_7_9_us r 0 h9)
    (cut4_6_9_7s r h6)
    (cut4_9_z_6s r 9 h10)

theorem seed24679 (r : Model) : Yes (asgn r) (seeds 24679) :=
  moveClause r 24679 (sparseMask 0x5101aa01c006ed07810790079e083d084a0856087308e208ee08f609010969096e0c0b3171317931b733e333fd34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6954 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_6_8_7s r h6)
    (cut0_9_8_6s r h7)
    (cut0_8_z_9s r 8 h9)
    (cut7_0_z_8s r 0 h10)
    (cut7_6_z_us r 0 7 h14)
    (cut7_9_z_us r 0 6 h12)
    (cut7_8_z_9p r 0 h22)
    (cut6_0_7_8s r h5)
    (cut6_7_z_us r 7 0 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut9_0_z_up r 6 8 h16)
    (cut9_7_z_up r 6 0 h20)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut8_0_9_up r 8 h15)
    (cut8_7_9_up r 0 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)

theorem seed24680 (r : Model) : Yes (asgn r) (seeds 24680) :=
  moveClause r 24680 (sparseMask 0x25015d0781079e083d085609010969098109c409ca0c0b3185318d31f533e33401344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6956 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 7 6 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_6_10_7s r h6)
    (cut0_9_10_6s r h7)
    (cut0_10_z_9s r 10 h9)
    (cut7_0_z_10s r 0 h10)
    (cut7_6_z_us r 0 7 h14)
    (cut7_9_z_us r 0 6 h12)
    (cut7_10_z_9p r 0 h18)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_10_7_9p r h17)
    (cut9_0_z_10p r 6)
    (cut9_7_z_up r 6 0 h16)
    (cut9_6_z_up r 6 7 h15)
    (cut9_10_z_up r 6 9)
    (cut10_0_z_up r 9 10)
    (cut10_7_z_up r 9 0)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)

theorem seed24681 (r : Model) : Yes (asgn r) (seeds 24681) :=
  moveClause r 24681 (sparseMask 0x18f031106ed078107cb083d097509cd09d10c0b30ad30b3312931313149314d321d322133e7378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_6_z_7s r 2 h13)
    (cut0_10_z_6s r 2 h11)
    (cut0_2_z_10s r 2 h15)
    (cut7_0_z_us r 0 2 h20)
    (cut7_6_z_us r 0 7 h19)
    (cut7_10_z_us r 0 6 h16)
    (cut7_2_z_10s r 0 h8)
    (cut6_0_7_us r 2 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_2_7_10s r h5)
    (cut10_0_z_up r 6 2)
    (cut10_7_z_up r 6 0)
    (cut10_6_z_up r 6 7)
    (cut10_2_z_up r 6 10)
    (cut2_0_10_us r 2 h14)
    (cut2_7_10_us r 0 h9)
    (cut2_6_10_7s r h6)
    (cut2_10_z_6s r 10 h10)

theorem seed24682 (r : Model) : Yes (asgn r) (seeds 24682) :=
  moveClause r 24682 (sparseMask 0x18f052706ed078107cb083d097509cd09fd0c0b30cb30cd31293131314932c332fb32fd33e737df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_6_z_7s r 4 h13)
    (cut0_10_z_6s r 4 h11)
    (cut0_4_z_10s r 4 h15)
    (cut7_0_z_us r 0 4 h20)
    (cut7_6_z_us r 0 7 h19)
    (cut7_10_z_us r 0 6 h16)
    (cut7_4_z_10s r 0 h8)
    (cut6_0_7_us r 4 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_4_7_10s r h5)
    (cut10_0_z_up r 6 4)
    (cut10_7_z_up r 6 0)
    (cut10_6_z_up r 6 7)
    (cut10_4_z_up r 6 10)
    (cut4_0_10_us r 4 h14)
    (cut4_7_10_us r 0 h9)
    (cut4_6_10_7s r h6)
    (cut4_10_z_6s r 10 h10)

theorem seed24683 (r : Model) : Yes (asgn r) (seeds 24683) :=
  moveClause r 24683 (sparseMask 0x5b06ed0781083d090f095e0966097509cd0c0b317b318331f333e7340f34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6963 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_6_9_7s r h6)
    (cut0_10_9_6s r h7)
    (cut0_9_z_10s r 9 h9)
    (cut7_0_z_9s r 0 h10)
    (cut7_6_z_us r 0 7 h14)
    (cut7_10_z_us r 0 6 h12)
    (cut7_9_z_10p r 0 h16)
    (cut6_0_7_9s r h5)
    (cut6_7_z_us r 7 0 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_9_7_10p r h15)
    (cut10_0_z_up r 6 9)
    (cut10_7_z_up r 6 0)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)

theorem seed24684 (r : Model) : Yes (asgn r) (seeds 24684) :=
  moveClause r 24684 (sparseMask 0xdd018f01ab01f102c3042304c504d907cb0807084b086d08ef09e909f90c0b3093309931733175318f319331af31b33261) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6748 r) rfl
  let h6 := neg h (eq6661 r) rfl
  let h7 := neg h (eq6659 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 8 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 3 0 h17)
    (cut0_8_z_7s r 3 h11)
    (cut0_1_z_8s r 3 h13)
    (cut0_3_z_us r 3 1 h20)
    (cut7_0_z_us r 0 3 h23)
    (cut7_8_z_us r 0 7 h14)
    (cut7_1_z_8s r 0 h6)
    (cut7_3_z_us r 0 1 h19)
    (cut8_0_z_us r 7 3 h22)
    (cut8_7_z_us r 7 0 h15)
    (cut8_1_z_us r 7 8 h21)
    (cut8_3_z_us r 7 1 h18)
    (cut1_0_8_us r 3 h12)
    (cut1_7_8_us r 0 h7)
    (cut1_8_z_7s r 8 h10)
    (cut1_3_8_us r 1 h9)
    (cut3_0_z_us r 1 3 h24)
    (cut3_7_z_us r 1 0 h16)
    (cut3_8_z_7s r 1 h5)
    (cut3_1_z_8s r 1 h8)

theorem seed24685 (r : Model) : Yes (asgn r) (seeds 24685) :=
  moveClause r 24685 (sparseMask 0x117018f01ab01f102c3052b05c705db07cb081b084b086d08ef09fd0a0d0c0b30933099317331753197319b31af31b332cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6802 r) rfl
  let h6 := neg h (eq6661 r) rfl
  let h7 := neg h (eq6659 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1039 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 7 8 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h17)
    (cut0_8_z_7s r 4 h11)
    (cut0_1_z_8s r 4 h13)
    (cut0_4_z_us r 4 1 h20)
    (cut7_0_z_us r 0 4 h23)
    (cut7_8_z_us r 0 7 h14)
    (cut7_1_z_8s r 0 h6)
    (cut7_4_z_us r 0 1 h19)
    (cut8_0_z_us r 7 4 h22)
    (cut8_7_z_us r 7 0 h15)
    (cut8_1_z_us r 7 8 h21)
    (cut8_4_z_us r 7 1 h18)
    (cut1_0_8_us r 4 h12)
    (cut1_7_8_us r 0 h7)
    (cut1_8_z_7s r 8 h10)
    (cut1_4_8_us r 1 h9)
    (cut4_0_z_us r 1 4 h24)
    (cut4_7_z_us r 1 0 h16)
    (cut4_8_z_7s r 1 h5)
    (cut4_1_z_8s r 1 h8)

theorem seed24686 (r : Model) : Yes (asgn r) (seeds 24686) :=
  moveClause r 24686 (sparseMask 0x330145018f01ab01f102c3062506af06c1082d084b086d08ef0a1d0c0b30eb3175319f31a331af31b33357336734ab34ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7042 r) rfl
  let h6 := neg h (eq7041 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 8 1 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h14)
    (cut0_8_5_7s r h7)
    (cut0_1_5_8s r h6)
    (cut0_5_z_us r 5 1 h20)
    (cut7_0_z_us r 0 5 h23)
    (cut7_8_z_us r 0 7 h15)
    (cut7_1_z_8s r 0 h9)
    (cut7_5_z_us r 0 1 h19)
    (cut8_0_z_us r 7 5 h22)
    (cut8_7_z_us r 7 0 h16)
    (cut8_1_z_us r 7 8 h21)
    (cut8_5_z_us r 7 1 h18)
    (cut1_0_8_5s r h5)
    (cut1_7_8_us r 0 h10)
    (cut1_8_z_7s r 8 h13)
    (cut1_5_8_us r 1 h12)
    (cut5_0_z_us r 1 5 h24)
    (cut5_7_z_us r 1 0 h17)
    (cut5_8_z_7s r 1 h8)
    (cut5_1_z_8s r 1 h11)

theorem seed24687 (r : Model) : Yes (asgn r) (seeds 24687) :=
  moveClause r 24687 (sparseMask 0x3d016d018f01ab01f102c3070307810791083d084b086d08ef0a2b0c0b312b317531a731ab31af31b333df33e934bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq899 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 8 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_8_6_7s r h7)
    (cut0_1_6_8s r h6)
    (cut0_6_z_us r 6 1 h20)
    (cut7_0_z_us r 0 6 h23)
    (cut7_8_z_us r 0 7 h15)
    (cut7_1_z_8s r 0 h9)
    (cut7_6_z_us r 0 1 h19)
    (cut8_0_z_us r 7 6 h22)
    (cut8_7_z_us r 7 0 h16)
    (cut8_1_z_us r 7 8 h21)
    (cut8_6_z_us r 7 1 h18)
    (cut1_0_8_6s r h5)
    (cut1_7_8_us r 0 h10)
    (cut1_8_z_7s r 8 h13)
    (cut1_6_8_us r 1 h12)
    (cut6_0_z_us r 1 6 h24)
    (cut6_7_z_us r 1 0 h17)
    (cut6_8_z_7s r 1 h8)
    (cut6_1_z_8s r 1 h11)

theorem seed24688 (r : Model) : Yes (asgn r) (seeds 24688) :=
  moveClause r 24688 (sparseMask 0xa3018f01ab031503bd03d1041304d907cb07f3084b086d08ef09d10ad10c0b3097309d3173317731913195326132773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h17)
    (cut0_8_z_7s r 2 h11)
    (cut0_3_z_8s r 2 h13)
    (cut0_2_z_us r 2 3 h21)
    (cut7_0_z_us r 0 2 h23)
    (cut7_8_z_us r 0 7 h14)
    (cut7_3_z_8s r 0 h5)
    (cut7_2_z_us r 0 3 h20)
    (cut8_0_z_us r 7 2 h22)
    (cut8_7_z_us r 7 0 h15)
    (cut8_3_z_us r 7 8 h18)
    (cut8_2_z_us r 7 3 h19)
    (cut3_0_8_us r 2 h12)
    (cut3_7_8_us r 0 h6)
    (cut3_8_z_7s r 8 h7)
    (cut3_2_8_us r 3 h8)
    (cut2_0_z_us r 3 2 h24)
    (cut2_7_z_us r 3 0 h16)
    (cut2_8_z_7s r 3 h10)
    (cut2_3_z_8s r 3 h9)

theorem seed24689 (r : Model) : Yes (asgn r) (seeds 24689) :=
  moveClause r 24689 (sparseMask 0x330145018f01ab041304d9062506af06c1082d084b086d08ef0aed0c0b30eb3261326f327132773279331f332133573367) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6879 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6844 r) rfl
  let h8 := neg h (eq6843 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 8 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h14)
    (cut0_8_5_7s r h5)
    (cut0_3_5_8s r h8)
    (cut0_5_z_us r 5 3 h20)
    (cut7_0_z_us r 0 5 h23)
    (cut7_8_z_us r 0 7 h15)
    (cut7_3_z_8s r 0 h9)
    (cut7_5_z_us r 0 3 h19)
    (cut8_0_z_us r 7 5 h22)
    (cut8_7_z_us r 7 0 h16)
    (cut8_3_z_us r 7 8 h21)
    (cut8_5_z_us r 7 3 h18)
    (cut3_0_8_5s r h7)
    (cut3_7_8_us r 0 h10)
    (cut3_8_z_7s r 8 h13)
    (cut3_5_8_us r 3 h12)
    (cut5_0_z_us r 3 5 h24)
    (cut5_7_z_us r 3 0 h17)
    (cut5_8_z_7s r 3 h6)
    (cut5_3_z_8s r 3 h11)

theorem seed24690 (r : Model) : Yes (asgn r) (seeds 24690) :=
  moveClause r 24690 (sparseMask 0x5b01aa01c0041304d904ea084b0856086d08ef08f609130969096e0b110c0b317b3183326132773279327b344f34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6995 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_8_9_7s r h7)
    (cut0_3_9_8s r h6)
    (cut0_9_z_us r 9 3 h15)
    (cut7_0_z_9s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut7_3_z_8s r 0 h9)
    (cut7_9_z_us r 0 3 h14)
    (cut8_0_z_9p r 7 h19)
    (cut8_7_z_us r 7 0 h17)
    (cut8_3_z_us r 7 8 h18)
    (cut8_9_z_up r 7 3 h24)
    (cut3_0_8_9s r h5)
    (cut3_7_8_us r 0 h10)
    (cut3_8_z_7s r 8 h11)
    (cut3_9_8_us r 3 h8)
    (cut9_0_z_up r 3 9 h20)
    (cut9_7_z_up r 3 0 h22)
    (cut9_8_z_up r 3 7 h23)
    (cut9_3_z_up r 3 8 h21)

theorem seed24691 (r : Model) : Yes (asgn r) (seeds 24691) :=
  moveClause r 24691 (sparseMask 0x6501a6041304d9084b086d08ef098509cd09d00b150c0b3185318d326132773279327d345134673469) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7008 r) rfl
  let h6 := neg h (eq7007 r) rfl
  let h7 := neg h (eq6996 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 8 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h13)
    (cut0_8_10_7s r h7)
    (cut0_3_10_8s r h6)
    (cut0_10_z_us r 10 3 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut7_3_z_8s r 0 h9)
    (cut7_10_z_us r 0 3 h14)
    (cut8_0_z_10p r 7 h19)
    (cut8_7_z_us r 7 0 h17)
    (cut8_3_z_us r 7 8 h18)
    (cut8_10_z_up r 7 3 h20)
    (cut3_0_8_10s r h5)
    (cut3_7_8_us r 0 h10)
    (cut3_8_z_7s r 8 h11)
    (cut3_10_8_us r 3 h8)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_8_z_up r 3 7)
    (cut10_3_z_up r 3 8)

theorem seed24692 (r : Model) : Yes (asgn r) (seeds 24692) :=
  moveClause r 24692 (sparseMask 0xdd018f01ab042304c504d9051b05db07cb0807084b086d08ef09e90b410c0b30c330c531733261326b326d32cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h17)
    (cut0_8_z_7s r 3 h11)
    (cut0_4_z_8s r 3 h13)
    (cut0_3_z_us r 3 4 h21)
    (cut7_0_z_us r 0 3 h23)
    (cut7_8_z_us r 0 7 h14)
    (cut7_4_z_8s r 0 h5)
    (cut7_3_z_us r 0 4 h20)
    (cut8_0_z_us r 7 3 h22)
    (cut8_7_z_us r 7 0 h15)
    (cut8_4_z_us r 7 8 h18)
    (cut8_3_z_us r 7 4 h19)
    (cut4_0_8_us r 3 h12)
    (cut4_7_8_us r 0 h6)
    (cut4_8_z_7s r 8 h7)
    (cut4_3_8_us r 4 h8)
    (cut3_0_z_us r 4 3 h24)
    (cut3_7_z_us r 4 0 h16)
    (cut3_8_z_7s r 4 h10)
    (cut3_4_z_8s r 4 h9)

theorem seed24693 (r : Model) : Yes (asgn r) (seeds 24693) :=
  moveClause r 24693 (sparseMask 0x3d016d018f01ab051b05db070307810791083d084b086d08ef0b590c0b312b32cd32d732d932db32dd33c133c333df33e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6944 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6925 r) rfl
  let h8 := neg h (eq6924 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6802 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq899 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_8_6_7s r h5)
    (cut0_4_6_8s r h8)
    (cut0_6_z_us r 6 4 h20)
    (cut7_0_z_us r 0 6 h23)
    (cut7_8_z_us r 0 7 h15)
    (cut7_4_z_8s r 0 h9)
    (cut7_6_z_us r 0 4 h19)
    (cut8_0_z_us r 7 6 h22)
    (cut8_7_z_us r 7 0 h16)
    (cut8_4_z_us r 7 8 h21)
    (cut8_6_z_us r 7 4 h18)
    (cut4_0_8_6s r h7)
    (cut4_7_8_us r 0 h10)
    (cut4_8_z_7s r 8 h13)
    (cut4_6_8_us r 4 h12)
    (cut6_0_z_us r 4 6 h24)
    (cut6_7_z_us r 4 0 h17)
    (cut6_8_z_7s r 4 h6)
    (cut6_4_z_8s r 4 h11)

theorem seed24694 (r : Model) : Yes (asgn r) (seeds 24694) :=
  moveClause r 24694 (sparseMask 0x5b01aa01c0051b05db05ec084b0856086d08ef08f609130969096e0b710c0b317b318332cd32db32dd32df344f346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6995 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_8_9_7s r h7)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h15)
    (cut7_0_z_9s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut7_4_z_8s r 0 h9)
    (cut7_9_z_us r 0 4 h14)
    (cut8_0_z_9p r 7 h19)
    (cut8_7_z_us r 7 0 h17)
    (cut8_4_z_us r 7 8 h18)
    (cut8_9_z_up r 7 4 h24)
    (cut4_0_8_9s r h5)
    (cut4_7_8_us r 0 h10)
    (cut4_8_z_7s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_0_z_up r 4 9 h20)
    (cut9_7_z_up r 4 0 h22)
    (cut9_8_z_up r 4 7 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed24695 (r : Model) : Yes (asgn r) (seeds 24695) :=
  moveClause r 24695 (sparseMask 0x18f01ab01df02af02c3061506c107cb084b086d08ef0a4f0c0b306f307530ed30f330fb3173319f31a333573369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7084 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h19)
    (cut0_8_z_7s r 1 h11)
    (cut0_5_z_8s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut7_0_z_us r 0 1 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_5_z_8s r 0 h6)
    (cut7_1_z_us r 0 5 h22)
    (cut8_0_z_us r 7 1 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut8_1_z_us r 7 5 h21)
    (cut5_0_8_us r 1 h12)
    (cut5_7_8_us r 0 h7)
    (cut5_8_z_7s r 8 h8)
    (cut5_1_8_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_7_5_us r 0 h14)
    (cut1_8_5_7s r h5)
    (cut1_5_z_8s r 5 h10)

theorem seed24696 (r : Model) : Yes (asgn r) (seeds 24696) :=
  moveClause r 24696 (sparseMask 0x18f01ab02f303bd03d1061506c107cb084b086d08ef09d10c0b3071307730ef30f330fb317331a131a533573369336b355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h19)
    (cut0_8_z_7s r 2 h11)
    (cut0_5_z_8s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut7_0_z_us r 0 2 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_5_z_8s r 0 h6)
    (cut7_2_z_us r 0 5 h22)
    (cut8_0_z_us r 7 2 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut8_2_z_us r 7 5 h21)
    (cut5_0_8_us r 2 h12)
    (cut5_7_8_us r 0 h7)
    (cut5_8_z_7s r 8 h8)
    (cut5_2_8_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_7_5_us r 0 h14)
    (cut2_8_5_7s r h5)
    (cut2_5_z_8s r 5 h10)

theorem seed24697 (r : Model) : Yes (asgn r) (seeds 24697) :=
  moveClause r 24697 (sparseMask 0x18f01ab040104c504d9061506c107cb084b086d08ef09e90c0b3073307930f330fb31733235326f327133573369336b35a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7166 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_8_z_7s r 3 h12)
    (cut0_5_z_8s r 3 h14)
    (cut0_3_z_5s r 3 h16)
    (cut7_0_z_us r 0 3 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_5_z_8s r 0 h6)
    (cut7_3_z_us r 0 5 h22)
    (cut8_0_z_us r 7 3 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_5_z_us r 7 8 h20)
    (cut8_3_z_us r 7 5 h21)
    (cut5_0_8_us r 3 h13)
    (cut5_7_8_us r 0 h7)
    (cut5_8_z_7s r 8 h8)
    (cut5_3_8_us r 5 h9)
    (cut3_0_5_us r 3 h15)
    (cut3_7_5_us r 0 h11)
    (cut3_8_5_7s r h5)
    (cut3_5_z_8s r 5 h10)

theorem seed24698 (r : Model) : Yes (asgn r) (seeds 24698) :=
  moveClause r 24698 (sparseMask 0x3d016d018f01ab061506c106e707810791083d084b086d08ef0c0b30e1312b3357336333653369336b33d133d333df33e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6944 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6933 r) rfl
  let h8 := neg h (eq6932 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6871 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq962 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_8_6_7s r h5)
    (cut0_5_6_8s r h8)
    (cut0_6_z_5s r 6 h15)
    (cut7_0_z_us r 0 6 h23)
    (cut7_8_z_us r 0 7 h16)
    (cut7_5_z_8s r 0 h9)
    (cut7_6_z_us r 0 5 h20)
    (cut8_0_z_us r 7 6 h22)
    (cut8_7_z_us r 7 0 h17)
    (cut8_5_z_us r 7 8 h21)
    (cut8_6_z_us r 7 5 h19)
    (cut5_0_8_6s r h7)
    (cut5_7_8_us r 0 h10)
    (cut5_8_z_7s r 8 h13)
    (cut5_6_8_us r 5 h12)
    (cut6_0_z_us r 5 6 h24)
    (cut6_7_z_us r 5 0 h18)
    (cut6_8_z_7s r 5 h6)
    (cut6_5_z_8s r 5 h11)

theorem seed24699 (r : Model) : Yes (asgn r) (seeds 24699) :=
  moveClause r 24699 (sparseMask 0x18f01ab01e502af02c306f3079107cb084b086d08ef0a4f0c0b307b3081312d3133313b317331a731ab33df33eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h19)
    (cut0_8_z_7s r 1 h11)
    (cut0_6_z_8s r 1 h13)
    (cut0_1_z_6s r 1 h16)
    (cut7_0_z_us r 0 1 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_6_z_8s r 0 h6)
    (cut7_1_z_us r 0 6 h22)
    (cut8_0_z_us r 7 1 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut8_1_z_us r 7 6 h21)
    (cut6_0_8_us r 1 h12)
    (cut6_7_8_us r 0 h7)
    (cut6_8_z_7s r 8 h8)
    (cut6_1_8_us r 6 h9)
    (cut1_0_6_us r 1 h15)
    (cut1_7_6_us r 0 h14)
    (cut1_8_6_7s r h5)
    (cut1_6_z_8s r 6 h10)

theorem seed24700 (r : Model) : Yes (asgn r) (seeds 24700) :=
  moveClause r 24700 (sparseMask 0x18f01ab02f903bd03d106f3079107cb084b086d08ef09d10c0b307d3083312f3133313b317331a931ad33df33eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h19)
    (cut0_8_z_7s r 2 h11)
    (cut0_6_z_8s r 2 h13)
    (cut0_2_z_6s r 2 h16)
    (cut7_0_z_us r 0 2 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_6_z_8s r 0 h6)
    (cut7_2_z_us r 0 6 h22)
    (cut8_0_z_us r 7 2 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut8_2_z_us r 7 6 h21)
    (cut6_0_8_us r 2 h12)
    (cut6_7_8_us r 0 h7)
    (cut6_8_z_7s r 8 h8)
    (cut6_2_8_us r 6 h9)
    (cut2_0_6_us r 2 h15)
    (cut2_7_6_us r 0 h14)
    (cut2_8_6_7s r h5)
    (cut2_6_z_8s r 6 h10)

theorem seed24701 (r : Model) : Yes (asgn r) (seeds 24701) :=
  moveClause r 24701 (sparseMask 0x18f01ab040704c504d906f3079107cb084b086d08ef09e90c0b307f30853133313b317332493273327533df33eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7291 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_8_z_7s r 3 h12)
    (cut0_6_z_8s r 3 h14)
    (cut0_3_z_6s r 3 h16)
    (cut7_0_z_us r 0 3 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_6_z_8s r 0 h6)
    (cut7_3_z_us r 0 6 h22)
    (cut8_0_z_us r 7 3 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut8_3_z_us r 7 6 h21)
    (cut6_0_8_us r 3 h13)
    (cut6_7_8_us r 0 h7)
    (cut6_8_z_7s r 8 h8)
    (cut6_3_8_us r 6 h9)
    (cut3_0_6_us r 3 h15)
    (cut3_7_6_us r 0 h11)
    (cut3_8_6_7s r h5)
    (cut3_6_z_8s r 6 h10)

theorem seed24702 (r : Model) : Yes (asgn r) (seeds 24702) :=
  moveClause r 24702 (sparseMask 0x18f01ab050f05c705db06f3079107cb084b086d08ef09fd0c0b30bb30bd3133313b317332bd32d732d933df33eb33ed36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h19)
    (cut0_8_z_7s r 4 h12)
    (cut0_6_z_8s r 4 h14)
    (cut0_4_z_6s r 4 h16)
    (cut7_0_z_us r 0 4 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut7_6_z_8s r 0 h6)
    (cut7_4_z_us r 0 6 h22)
    (cut8_0_z_us r 7 4 h23)
    (cut8_7_z_us r 7 0 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut8_4_z_us r 7 6 h21)
    (cut6_0_8_us r 4 h13)
    (cut6_7_8_us r 0 h7)
    (cut6_8_z_7s r 8 h8)
    (cut6_4_8_us r 6 h9)
    (cut4_0_6_us r 4 h15)
    (cut4_7_6_us r 0 h11)
    (cut4_8_6_7s r h5)
    (cut4_6_z_8s r 6 h10)

theorem seed24703 (r : Model) : Yes (asgn r) (seeds 24703) :=
  moveClause r 24703 (sparseMask 0x33018f01ab060906af06c106f30791084b086d08ef0c0b30df30e730eb313b3341334333633365336733df33eb33ed36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6879 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6861 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6601 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq6559 r) rfl
  let h17 := neg h (eq6555 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h15)
    (cut0_8_5_7s r h9)
    (cut0_6_5_8s r h12)
    (cut0_5_z_6s r 5 h17)
    (cut7_0_z_us r 0 5 h24)
    (cut7_8_z_us r 0 7 h18)
    (cut7_6_z_8s r 0 h6)
    (cut7_5_z_us r 0 6 h22)
    (cut8_0_z_us r 7 5 h23)
    (cut8_7_z_us r 7 0 h19)
    (cut8_6_z_us r 7 8 h20)
    (cut8_5_z_us r 7 6 h21)
    (cut6_0_8_us r 5 h14)
    (cut6_7_8_us r 0 h7)
    (cut6_8_z_7s r 8 h8)
    (cut6_5_8_us r 6 h10)
    (cut5_0_6_us r 5 h16)
    (cut5_7_6_us r 0 h13)
    (cut5_8_6_7s r h5)
    (cut5_6_z_8s r 6 h11)

theorem seed24704 (r : Model) : Yes (asgn r) (seeds 24704) :=
  moveClause r 24704 (sparseMask 0x5b01aa01c006f30791079e084b0856086d08ef08f609010969096e0c0b313f317b318333df33eb33ed33f1344f347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6995 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_8_9_7s r h7)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h14)
    (cut7_0_z_9s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut7_6_z_8s r 0 h9)
    (cut7_9_z_us r 0 6 h15)
    (cut8_0_z_9p r 7 h19)
    (cut8_7_z_us r 7 0 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_9_z_up r 7 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_7_8_us r 0 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_9_8_us r 6 h8)
    (cut9_0_z_up r 6 9 h20)
    (cut9_7_z_up r 6 0 h22)
    (cut9_8_z_up r 6 7 h23)
    (cut9_6_z_up r 6 8 h21)

theorem seed24705 (r : Model) : Yes (asgn r) (seeds 24705) :=
  moveClause r 24705 (sparseMask 0x18f01ab01c0030b03d003e207cb084b0856086d08ef08f609090968096e09d10c0b30a130a7317331b931bd31e931ed377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6690 r) rfl
  let h7 := neg h (eq6688 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h15)
    (cut0_8_z_7s r 2 h10)
    (cut0_9_z_8s r 2 h9)
    (cut0_2_z_9s r 2 h12)
    (cut7_0_z_us r 0 2 h17)
    (cut7_8_z_us r 0 7 h13)
    (cut7_9_z_8p r 0 h23)
    (cut7_2_z_9s r 0 h6)
    (cut8_0_z_us r 7 2 h16)
    (cut8_7_z_us r 7 0 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_2_z_9p r 7 h19)
    (cut9_0_z_up r 8 2 h18)
    (cut9_7_z_up r 8 0 h21)
    (cut9_8_z_up r 8 7 h22)
    (cut9_2_z_up r 8 9 h20)
    (cut2_0_9_us r 2 h11)
    (cut2_7_9_us r 0 h7)
    (cut2_8_9_7s r h5)
    (cut2_9_z_8s r 9 h8)

theorem seed24706 (r : Model) : Yes (asgn r) (seeds 24706) :=
  moveClause r 24706 (sparseMask 0x18f01ab01c0052105da05ec07cb084b0856086d08ef08f609090968096e09fd0c0b30c730c9317331b932df32eb32ed37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h15)
    (cut0_8_z_7s r 4 h10)
    (cut0_9_z_8s r 4 h9)
    (cut0_4_z_9s r 4 h12)
    (cut7_0_z_us r 0 4 h17)
    (cut7_8_z_us r 0 7 h13)
    (cut7_9_z_8p r 0 h23)
    (cut7_4_z_9s r 0 h6)
    (cut8_0_z_us r 7 4 h16)
    (cut8_7_z_us r 7 0 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_4_z_9p r 7 h19)
    (cut9_0_z_up r 8 4 h18)
    (cut9_7_z_up r 8 0 h21)
    (cut9_8_z_up r 8 7 h22)
    (cut9_4_z_up r 8 9 h20)
    (cut4_0_9_us r 4 h11)
    (cut4_7_9_us r 0 h7)
    (cut4_8_9_7s r h5)
    (cut4_9_z_8s r 9 h8)

theorem seed24707 (r : Model) : Yes (asgn r) (seeds 24707) :=
  moveClause r 24707 (sparseMask 0x3d018f01ab01c006f90790079e084b0856086d08e208ef08f609090968096e0c0b312b313d314533e933f133f933fb33fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6954 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6944 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := neg h (eq201 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h12)
    (cut0_8_6_7s r h9)
    (cut0_9_6_8s r h5)
    (cut0_6_z_9s r 6 h11)
    (cut7_0_z_us r 0 6 h16)
    (cut7_8_z_us r 0 7 h13)
    (cut7_9_z_8p r 0 h23)
    (cut7_6_z_9s r 0 h6)
    (cut8_0_z_us r 7 6 h15)
    (cut8_7_z_us r 7 0 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_6_z_9p r 7 h18)
    (cut9_0_z_up r 8 6 h17)
    (cut9_7_z_up r 8 0 h20)
    (cut9_8_z_up r 8 7 h22)
    (cut9_6_z_up r 8 9 h19)
    (cut6_0_9_us r 6 h10)
    (cut6_7_9_us r 0 h7)
    (cut6_8_9_7p r h21)
    (cut6_9_z_8s r 9 h8)

theorem seed24708 (r : Model) : Yes (asgn r) (seeds 24708) :=
  moveClause r 24708 (sparseMask 0x18f01ab031103ce07cb084b086d08ef097d09cc09d009d10c0b30ad30b3317331c131c5321d3221378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h15)
    (cut0_8_z_7s r 2 h10)
    (cut0_10_z_8s r 2 h9)
    (cut0_2_z_10s r 2 h12)
    (cut7_0_z_us r 0 2 h17)
    (cut7_8_z_us r 0 7 h13)
    (cut7_10_z_8p r 0 h19)
    (cut7_2_z_10s r 0 h6)
    (cut8_0_z_us r 7 2 h16)
    (cut8_7_z_us r 7 0 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_2_z_10p r 7 h18)
    (cut10_0_z_up r 8 2)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)
    (cut10_2_z_up r 8 10)
    (cut2_0_10_us r 2 h11)
    (cut2_7_10_us r 0 h7)
    (cut2_8_10_7s r h5)
    (cut2_10_z_8s r 10 h8)

theorem seed24709 (r : Model) : Yes (asgn r) (seeds 24709) :=
  moveClause r 24709 (sparseMask 0x18f01ab052705d807cb084b086d08ef097d09cc09d009fd0c0b30cb30cd317331c132e132fb32fd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h15)
    (cut0_8_z_7s r 4 h10)
    (cut0_10_z_8s r 4 h9)
    (cut0_4_z_10s r 4 h12)
    (cut7_0_z_us r 0 4 h17)
    (cut7_8_z_us r 0 7 h13)
    (cut7_10_z_8p r 0 h19)
    (cut7_4_z_10s r 0 h6)
    (cut8_0_z_us r 7 4 h16)
    (cut8_7_z_us r 7 0 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_4_z_10p r 7 h18)
    (cut10_0_z_up r 8 4)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)
    (cut10_4_z_up r 8 10)
    (cut4_0_10_us r 4 h11)
    (cut4_7_10_us r 0 h7)
    (cut4_8_10_7s r h5)
    (cut4_10_z_8s r 10 h8)

theorem seed24710 (r : Model) : Yes (asgn r) (seeds 24710) :=
  moveClause r 24710 (sparseMask 0x33018f01ab062106be084b086d08ef097d09cc09d00c0b30eb3107310f3367337333913393339537fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6879 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h13)
    (cut0_8_5_7s r h10)
    (cut0_10_5_8s r h6)
    (cut0_5_z_10s r 5 h12)
    (cut7_0_z_us r 0 5 h17)
    (cut7_8_z_us r 0 7 h14)
    (cut7_10_z_8p r 0 h19)
    (cut7_5_z_10s r 0 h7)
    (cut8_0_z_us r 7 5 h16)
    (cut8_7_z_us r 7 0 h15)
    (cut8_10_z_up r 7 8 h20)
    (cut8_5_z_10p r 7 h18)
    (cut10_0_z_up r 8 5)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)
    (cut10_5_z_up r 8 10)
    (cut5_0_10_us r 5 h11)
    (cut5_7_10_us r 0 h8)
    (cut5_8_10_7s r h5)
    (cut5_10_z_8s r 10 h9)

theorem seed24711 (r : Model) : Yes (asgn r) (seeds 24711) :=
  moveClause r 24711 (sparseMask 0x3d018f01ab06ff078e084b086d08e008ef097d09cc09d00c0b312b3147314f33e933f534073409340b) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6961 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6944 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := neg h (eq201 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h12)
    (cut0_8_6_7s r h9)
    (cut0_10_6_8s r h5)
    (cut0_6_z_10s r 6 h11)
    (cut7_0_z_us r 0 6 h16)
    (cut7_8_z_us r 0 7 h13)
    (cut7_10_z_8p r 0 h19)
    (cut7_6_z_10s r 0 h6)
    (cut8_0_z_us r 7 6 h15)
    (cut8_7_z_us r 7 0 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_6_z_10p r 7 h17)
    (cut10_0_z_up r 8 6)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)
    (cut10_6_z_up r 8 10)
    (cut6_0_10_us r 6 h10)
    (cut6_7_10_us r 0 h7)
    (cut6_8_10_7p r h18)
    (cut6_10_z_8s r 10 h8)

theorem seed24712 (r : Model) : Yes (asgn r) (seeds 24712) :=
  moveClause r 24712 (sparseMask 0x5b01aa084b086d08ef090f0966097d09cc09d00c0b317b318331f3344f3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_8_9_7s r h6)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h7)
    (cut7_0_z_9s r 0 h8)
    (cut7_8_z_us r 0 7 h10)
    (cut7_10_z_8p r 0 h14)
    (cut7_9_z_10p r 0 h13)
    (cut8_0_z_9p r 7 h12)
    (cut8_7_z_us r 7 0 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_0_z_up r 8 9)
    (cut10_7_z_up r 8 0)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed24713 (r : Model) : Yes (asgn r) (seeds 24713) :=
  moveClause r 24713 (sparseMask 0x117018f01c001f702d4052b05c705ec07cb081b08560905096909fd0a0d0c0b309f30a5317d317f31cf31d331e731eb32cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6689 r) rfl
  let h7 := neg h (eq6687 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_9_z_7s r 4 h11)
    (cut0_1_z_9s r 4 h13)
    (cut0_4_z_us r 4 1 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_9_z_us r 0 7 h14)
    (cut7_1_z_9s r 0 h6)
    (cut7_4_z_us r 0 1 h17)
    (cut9_0_z_up r 7 4 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_1_z_up r 7 9 h22)
    (cut9_4_z_up r 7 1 h23)
    (cut1_0_9_us r 4 h12)
    (cut1_7_9_us r 0 h7)
    (cut1_9_z_7s r 9 h10)
    (cut1_4_9_us r 1 h9)
    (cut4_0_z_us r 1 4 h20)
    (cut4_7_z_us r 1 0 h15)
    (cut4_9_z_7s r 1 h5)
    (cut4_1_z_9s r 1 h8)

theorem seed24714 (r : Model) : Yes (asgn r) (seeds 24714) :=
  moveClause r 24714 (sparseMask 0x117018f01c0030b03e2052b05c705ec07cb081b08560905096909fd0a7d0c0b30a130a7317d318131d131d531e931ed32cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6690 r) rfl
  let h7 := neg h (eq6688 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_9_z_7s r 4 h11)
    (cut0_2_z_9s r 4 h13)
    (cut0_4_z_us r 4 2 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_9_z_us r 0 7 h14)
    (cut7_2_z_9s r 0 h6)
    (cut7_4_z_us r 0 2 h17)
    (cut9_0_z_up r 7 4 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut9_4_z_up r 7 2 h23)
    (cut2_0_9_us r 4 h12)
    (cut2_7_9_us r 0 h7)
    (cut2_9_z_7s r 9 h10)
    (cut2_4_9_us r 2 h9)
    (cut4_0_z_us r 2 4 h20)
    (cut4_7_z_us r 2 0 h15)
    (cut4_9_z_7s r 2 h5)
    (cut4_2_z_9s r 2 h8)

theorem seed24715 (r : Model) : Yes (asgn r) (seeds 24715) :=
  moveClause r 24715 (sparseMask 0x3d016d018f01c0030b03e207030781079e083d0856090509690a970c0b312b318131e131e531e931ed33a533a733e333f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6951 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6911 r) rfl
  let h8 := neg h (eq6910 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_9_6_7s r h5)
    (cut0_2_6_9s r h8)
    (cut0_6_z_us r 6 2 h18)
    (cut7_0_z_us r 0 6 h19)
    (cut7_9_z_us r 0 7 h15)
    (cut7_2_z_9s r 0 h9)
    (cut7_6_z_us r 0 2 h17)
    (cut9_0_z_up r 7 6 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut9_6_z_up r 7 2 h23)
    (cut2_0_9_6s r h7)
    (cut2_7_9_us r 0 h10)
    (cut2_9_z_7s r 9 h13)
    (cut2_6_9_us r 2 h12)
    (cut6_0_z_us r 2 6 h20)
    (cut6_7_z_us r 2 0 h16)
    (cut6_9_z_7s r 2 h6)
    (cut6_2_z_9s r 2 h11)

theorem seed24716 (r : Model) : Yes (asgn r) (seeds 24716) :=
  moveClause r 24716 (sparseMask 0x65030b03e2085609050969098509cd0ab30c0b31813185318d31e931ed31f93455348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h12)
    (cut0_9_10_7s r h7)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut7_0_z_10s r 0 h11)
    (cut7_9_z_us r 0 7 h16)
    (cut7_2_z_9s r 0 h9)
    (cut7_10_z_us r 0 2 h14)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)
    (cut9_2_z_up r 7 9 h17)
    (cut9_10_z_up r 7 2)
    (cut2_0_9_10s r h5)
    (cut2_7_9_us r 0 h10)
    (cut2_9_z_7s r 9 h13)
    (cut2_10_9_us r 2 h8)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_9_z_up r 2 7)
    (cut10_2_z_up r 2 9)

theorem seed24717 (r : Model) : Yes (asgn r) (seeds 24717) :=
  moveClause r 24717 (sparseMask 0xa3018f01c0031503bd03e2041904ea07cb07f308560905096909d10ad10c0b30a330a9317d318131c931cd3263328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h16)
    (cut0_9_z_7s r 2 h11)
    (cut0_3_z_9s r 2 h13)
    (cut0_2_z_us r 2 3 h18)
    (cut7_0_z_us r 0 2 h19)
    (cut7_9_z_us r 0 7 h14)
    (cut7_3_z_9s r 0 h5)
    (cut7_2_z_us r 0 3 h17)
    (cut9_0_z_up r 7 2 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_3_z_up r 7 9 h23)
    (cut9_2_z_up r 7 3 h22)
    (cut3_0_9_us r 2 h12)
    (cut3_7_9_us r 0 h6)
    (cut3_9_z_7s r 9 h7)
    (cut3_2_9_us r 3 h8)
    (cut2_0_z_us r 3 2 h20)
    (cut2_7_z_us r 3 0 h15)
    (cut2_9_z_7s r 3 h10)
    (cut2_3_z_9s r 3 h9)

theorem seed24718 (r : Model) : Yes (asgn r) (seeds 24718) :=
  moveClause r 24718 (sparseMask 0x117018f01c0041904ea052b05c705ec07cb081b08560905096909fd0adf0c0b30a330a9317d326332833285328f329132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_9_z_7s r 4 h11)
    (cut0_3_z_9s r 4 h13)
    (cut0_4_z_us r 4 3 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_9_z_us r 0 7 h14)
    (cut7_3_z_9s r 0 h6)
    (cut7_4_z_us r 0 3 h17)
    (cut9_0_z_up r 7 4 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut9_4_z_up r 7 3 h23)
    (cut3_0_9_us r 4 h12)
    (cut3_7_9_us r 0 h7)
    (cut3_9_z_7s r 9 h10)
    (cut3_4_9_us r 3 h9)
    (cut4_0_z_us r 3 4 h20)
    (cut4_7_z_us r 3 0 h15)
    (cut4_9_z_7s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed24719 (r : Model) : Yes (asgn r) (seeds 24719) :=
  moveClause r 24719 (sparseMask 0x65041904ea085609050969098509cd0b150c0b3185318d3263328f329132953455348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h13)
    (cut0_9_10_7s r h7)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_9_z_us r 0 7 h16)
    (cut7_3_z_9s r 0 h9)
    (cut7_10_z_us r 0 3 h14)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)
    (cut9_3_z_up r 7 9 h17)
    (cut9_10_z_up r 7 3)
    (cut3_0_9_10s r h5)
    (cut3_7_9_us r 0 h10)
    (cut3_9_z_7s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_9_z_up r 3 7)
    (cut10_3_z_up r 3 9)

theorem seed24720 (r : Model) : Yes (asgn r) (seeds 24720) :=
  moveClause r 24720 (sparseMask 0xdd018f01c0042304c504ea052105ec07cb080708560905096909e90b410c0b30c730c9317d32633283328532cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h16)
    (cut0_9_z_7s r 3 h11)
    (cut0_4_z_9s r 3 h13)
    (cut0_3_z_us r 3 4 h18)
    (cut7_0_z_us r 0 3 h19)
    (cut7_9_z_us r 0 7 h14)
    (cut7_4_z_9s r 0 h5)
    (cut7_3_z_us r 0 4 h17)
    (cut9_0_z_up r 7 3 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut9_3_z_up r 7 4 h22)
    (cut4_0_9_us r 3 h12)
    (cut4_7_9_us r 0 h6)
    (cut4_9_z_7s r 9 h7)
    (cut4_3_9_us r 4 h8)
    (cut3_0_z_us r 4 3 h20)
    (cut3_7_z_us r 4 0 h15)
    (cut3_9_z_7s r 4 h10)
    (cut3_4_z_9s r 4 h9)

theorem seed24721 (r : Model) : Yes (asgn r) (seeds 24721) :=
  moveClause r 24721 (sparseMask 0x330145018f01c0052105ec062506af06d0082d0856090509690b4d0c0b30eb32cf32e332e532eb32ed33373339335b337b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6889 r) rfl
  let h6 := neg h (eq6873 r) rfl
  let h7 := neg h (eq6856 r) rfl
  let h8 := neg h (eq6855 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h14)
    (cut0_9_5_7s r h5)
    (cut0_4_5_9s r h8)
    (cut0_5_z_us r 5 4 h18)
    (cut7_0_z_us r 0 5 h19)
    (cut7_9_z_us r 0 7 h15)
    (cut7_4_z_9s r 0 h9)
    (cut7_5_z_us r 0 4 h17)
    (cut9_0_z_up r 7 5 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut9_5_z_up r 7 4 h23)
    (cut4_0_9_5s r h7)
    (cut4_7_9_us r 0 h10)
    (cut4_9_z_7s r 9 h13)
    (cut4_5_9_us r 4 h12)
    (cut5_0_z_us r 4 5 h20)
    (cut5_7_z_us r 4 0 h16)
    (cut5_9_z_7s r 4 h6)
    (cut5_4_z_9s r 4 h11)

theorem seed24722 (r : Model) : Yes (asgn r) (seeds 24722) :=
  moveClause r 24722 (sparseMask 0x3d016d018f01c0052105ec07030781079e083d0856090509690b590c0b312b32cf32e732e932eb32ed33c533c733e333f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6951 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_9_6_7s r h5)
    (cut0_4_6_9s r h8)
    (cut0_6_z_us r 6 4 h18)
    (cut7_0_z_us r 0 6 h19)
    (cut7_9_z_us r 0 7 h15)
    (cut7_4_z_9s r 0 h9)
    (cut7_6_z_us r 0 4 h17)
    (cut9_0_z_up r 7 6 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut9_6_z_up r 7 4 h23)
    (cut4_0_9_6s r h7)
    (cut4_7_9_us r 0 h10)
    (cut4_9_z_7s r 9 h13)
    (cut4_6_9_us r 4 h12)
    (cut6_0_z_us r 4 6 h20)
    (cut6_7_z_us r 4 0 h16)
    (cut6_9_z_7s r 4 h6)
    (cut6_4_z_9s r 4 h11)

theorem seed24723 (r : Model) : Yes (asgn r) (seeds 24723) :=
  moveClause r 24723 (sparseMask 0x5101ab01c0052105da05ec084b0856087d08ef08f609050969096e0b6b0c0b3171317932cf32eb32ed32ef3453346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6997 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h13)
    (cut0_9_8_7s r h7)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut7_0_z_8s r 0 h12)
    (cut7_9_z_us r 0 7 h14)
    (cut7_4_z_9s r 0 h9)
    (cut7_8_z_us r 0 4 h15)
    (cut9_0_z_up r 7 8 h19)
    (cut9_7_z_up r 7 0 h22)
    (cut9_4_z_up r 7 9 h21)
    (cut9_8_z_up r 7 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_7_9_us r 0 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_0_z_us r 4 8 h18)
    (cut8_7_z_us r 4 0 h17)
    (cut8_9_z_up r 4 7 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed24724 (r : Model) : Yes (asgn r) (seeds 24724) :=
  moveClause r 24724 (sparseMask 0x18f01c002f303bd03e2061b06d007cb08560905096909d10c0b3071307730ef30fd3105317d31d931dd335b337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7131 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_9_z_7s r 2 h11)
    (cut0_5_z_9s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut7_0_z_us r 0 2 h20)
    (cut7_9_z_us r 0 7 h17)
    (cut7_5_z_9s r 0 h6)
    (cut7_2_z_us r 0 5 h19)
    (cut9_0_z_up r 7 2 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut9_2_z_up r 7 5 h22)
    (cut5_0_9_us r 2 h12)
    (cut5_7_9_us r 0 h7)
    (cut5_9_z_7s r 9 h8)
    (cut5_2_9_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_7_5_us r 0 h14)
    (cut2_9_5_7s r h5)
    (cut2_5_z_9s r 5 h10)

theorem seed24725 (r : Model) : Yes (asgn r) (seeds 24725) :=
  moveClause r 24725 (sparseMask 0x18f01c0040104c504ea061b06d007cb08560905096909e90c0b3073307930fd3105317d323532873289335b337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_9_z_7s r 3 h12)
    (cut0_5_z_9s r 3 h14)
    (cut0_3_z_5s r 3 h16)
    (cut7_0_z_us r 0 3 h20)
    (cut7_9_z_us r 0 7 h17)
    (cut7_5_z_9s r 0 h6)
    (cut7_3_z_us r 0 5 h19)
    (cut9_0_z_up r 7 3 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut9_3_z_up r 7 5 h22)
    (cut5_0_9_us r 3 h13)
    (cut5_7_9_us r 0 h7)
    (cut5_9_z_7s r 9 h8)
    (cut5_3_9_us r 5 h9)
    (cut3_0_5_us r 3 h15)
    (cut3_7_5_us r 0 h11)
    (cut3_9_5_7s r h5)
    (cut3_5_z_9s r 5 h10)

theorem seed24726 (r : Model) : Yes (asgn r) (seeds 24726) :=
  moveClause r 24726 (sparseMask 0x3d016d018f01c0061b06d006e70781079e083d0856090509690c0b30e1312b335b33773379337d337f33d533d733e333f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6951 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6873 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_9_6_7s r h5)
    (cut0_5_6_9s r h8)
    (cut0_6_z_5s r 6 h15)
    (cut7_0_z_us r 0 6 h19)
    (cut7_9_z_us r 0 7 h16)
    (cut7_5_z_9s r 0 h9)
    (cut7_6_z_us r 0 5 h18)
    (cut9_0_z_up r 7 6 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_5_z_up r 7 9 h22)
    (cut9_6_z_up r 7 5 h23)
    (cut5_0_9_6s r h7)
    (cut5_7_9_us r 0 h10)
    (cut5_9_z_7s r 9 h13)
    (cut5_6_9_us r 5 h12)
    (cut6_0_z_us r 5 6 h20)
    (cut6_7_z_us r 5 0 h17)
    (cut6_9_z_7s r 5 h6)
    (cut6_5_z_9s r 5 h11)

theorem seed24727 (r : Model) : Yes (asgn r) (seeds 24727) :=
  moveClause r 24727 (sparseMask 0x5101ab01c0061b06c006d0084b0856086508ef08f609050969096e0c0b30f531713179335b337d337f3383345334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6997 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h13)
    (cut0_9_8_7s r h7)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h14)
    (cut7_0_z_8s r 0 h12)
    (cut7_9_z_us r 0 7 h15)
    (cut7_5_z_9s r 0 h9)
    (cut7_8_z_us r 0 5 h16)
    (cut9_0_z_up r 7 8 h19)
    (cut9_7_z_up r 7 0 h22)
    (cut9_5_z_up r 7 9 h21)
    (cut9_8_z_up r 7 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_7_9_us r 0 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_8_9_us r 5 h8)
    (cut8_0_z_us r 5 8 h18)
    (cut8_7_z_us r 5 0 h17)
    (cut8_9_z_up r 5 7 h24)
    (cut8_5_z_9p r 5 h20)

theorem seed24728 (r : Model) : Yes (asgn r) (seeds 24728) :=
  moveClause r 24728 (sparseMask 0x18f01c001e502af02d406f9079e07cb0856090509690a4f0c0b307b3081312d313d3145317d31df31e333e333f933fb3609) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7216 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_9_z_7s r 1 h11)
    (cut0_6_z_9s r 1 h13)
    (cut0_1_z_6s r 1 h16)
    (cut7_0_z_us r 0 1 h20)
    (cut7_9_z_us r 0 7 h17)
    (cut7_6_z_9s r 0 h6)
    (cut7_1_z_us r 0 6 h19)
    (cut9_0_z_up r 7 1 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut9_1_z_up r 7 6 h22)
    (cut6_0_9_us r 1 h12)
    (cut6_7_9_us r 0 h7)
    (cut6_9_z_7s r 9 h8)
    (cut6_1_9_us r 6 h9)
    (cut1_0_6_us r 1 h15)
    (cut1_7_6_us r 0 h14)
    (cut1_9_6_7s r h5)
    (cut1_6_z_9s r 6 h10)

theorem seed24729 (r : Model) : Yes (asgn r) (seeds 24729) :=
  moveClause r 24729 (sparseMask 0x18f01c002f903bd03e206f9079e07cb08560905096909d10c0b307d3083312f313d3145317d31e131e533e333f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h18)
    (cut0_9_z_7s r 2 h11)
    (cut0_6_z_9s r 2 h13)
    (cut0_2_z_6s r 2 h16)
    (cut7_0_z_us r 0 2 h20)
    (cut7_9_z_us r 0 7 h17)
    (cut7_6_z_9s r 0 h6)
    (cut7_2_z_us r 0 6 h19)
    (cut9_0_z_up r 7 2 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut9_2_z_up r 7 6 h22)
    (cut6_0_9_us r 2 h12)
    (cut6_7_9_us r 0 h7)
    (cut6_9_z_7s r 9 h8)
    (cut6_2_9_us r 6 h9)
    (cut2_0_6_us r 2 h15)
    (cut2_7_6_us r 0 h14)
    (cut2_9_6_7s r h5)
    (cut2_6_z_9s r 6 h10)

theorem seed24730 (r : Model) : Yes (asgn r) (seeds 24730) :=
  moveClause r 24730 (sparseMask 0x18f01c0050f05c705ec06f9079e07cb08560905096909fd0c0b30bb30bd313d3145317d32bd32e732e933e333f933fb36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h18)
    (cut0_9_z_7s r 4 h12)
    (cut0_6_z_9s r 4 h14)
    (cut0_4_z_6s r 4 h16)
    (cut7_0_z_us r 0 4 h20)
    (cut7_9_z_us r 0 7 h17)
    (cut7_6_z_9s r 0 h6)
    (cut7_4_z_us r 0 6 h19)
    (cut9_0_z_up r 7 4 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut9_4_z_up r 7 6 h22)
    (cut6_0_9_us r 4 h13)
    (cut6_7_9_us r 0 h7)
    (cut6_9_z_7s r 9 h8)
    (cut6_4_9_us r 6 h9)
    (cut4_0_6_us r 4 h15)
    (cut4_7_6_us r 0 h11)
    (cut4_9_6_7s r h5)
    (cut4_6_z_9s r 6 h10)

theorem seed24731 (r : Model) : Yes (asgn r) (seeds 24731) :=
  moveClause r 24731 (sparseMask 0x33018f01c0060906af06d006f9079e0856090509690c0b30df30e730eb31453341334733773379337b33e333f933fb36f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6889 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6863 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq6559 r) rfl
  let h17 := neg h (eq6555 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h15)
    (cut0_9_5_7s r h9)
    (cut0_6_5_9s r h12)
    (cut0_5_z_6s r 5 h17)
    (cut7_0_z_us r 0 5 h20)
    (cut7_9_z_us r 0 7 h18)
    (cut7_6_z_9s r 0 h6)
    (cut7_5_z_us r 0 6 h19)
    (cut9_0_z_up r 7 5 h21)
    (cut9_7_z_up r 7 0 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut6_0_9_us r 5 h14)
    (cut6_7_9_us r 0 h7)
    (cut6_9_z_7s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut5_0_6_us r 5 h16)
    (cut5_7_6_us r 0 h13)
    (cut5_9_6_7s r h5)
    (cut5_6_z_9s r 6 h11)

theorem seed24732 (r : Model) : Yes (asgn r) (seeds 24732) :=
  moveClause r 24732 (sparseMask 0x5101ab01c006f90790079e084b0856086908ef08f609050969096e0c0b31353171317933e333f933fb33ff3453347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6997 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h13)
    (cut0_9_8_7s r h7)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h14)
    (cut7_0_z_8s r 0 h12)
    (cut7_9_z_us r 0 7 h15)
    (cut7_6_z_9s r 0 h9)
    (cut7_8_z_us r 0 6 h16)
    (cut9_0_z_up r 7 8 h19)
    (cut9_7_z_up r 7 0 h22)
    (cut9_6_z_up r 7 9 h21)
    (cut9_8_z_up r 7 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_7_9_us r 0 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_8_9_us r 6 h8)
    (cut8_0_z_us r 6 8 h18)
    (cut8_7_z_us r 6 0 h17)
    (cut8_9_z_up r 6 7 h24)
    (cut8_6_z_9p r 6 h20)

theorem seed24733 (r : Model) : Yes (asgn r) (seeds 24733) :=
  moveClause r 24733 (sparseMask 0x6506f9079e085609050969097509cd0c0b31493185318d33e333f933fb34033455349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h13)
    (cut0_9_10_7s r h7)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h14)
    (cut7_0_z_10s r 0 h12)
    (cut7_9_z_us r 0 7 h16)
    (cut7_6_z_9s r 0 h9)
    (cut7_10_z_us r 0 6 h15)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut6_0_9_10s r h5)
    (cut6_7_9_us r 0 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_9_z_up r 6 7)
    (cut10_6_z_up r 6 9)

theorem seed24734 (r : Model) : Yes (asgn r) (seeds 24734) :=
  moveClause r 24734 (sparseMask 0x18f01aa01c001f102c202d407cb084a0856087308ee08f609050969096e0a4f0c0b30933099317d31af31b331b731ef3723) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h14)
    (cut0_9_z_7s r 1 h10)
    (cut0_8_z_9s r 1 h7)
    (cut0_1_z_8s r 1 h12)
    (cut7_0_z_us r 0 1 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_8_z_9p r 0 h22)
    (cut7_1_z_8s r 0 h8)
    (cut9_0_z_up r 7 1 h17)
    (cut9_7_z_up r 7 0 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_1_z_up r 7 8 h19)
    (cut8_0_9_up r 1 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_1_9_up r 8 h18)
    (cut1_0_8_us r 1 h11)
    (cut1_7_8_us r 0 h9)
    (cut1_9_8_7s r h5)
    (cut1_8_z_9s r 8 h6)

theorem seed24735 (r : Model) : Yes (asgn r) (seeds 24735) :=
  moveClause r 24735 (sparseMask 0x18f01aa01c0030503d003e207cb084a0856087308ee08f609050969096e09d10c0b3095309b317d31b131b531b731f13767) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h14)
    (cut0_9_z_7s r 2 h10)
    (cut0_8_z_9s r 2 h7)
    (cut0_2_z_8s r 2 h12)
    (cut7_0_z_us r 0 2 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_8_z_9p r 0 h22)
    (cut7_2_z_8s r 0 h8)
    (cut9_0_z_up r 7 2 h17)
    (cut9_7_z_up r 7 0 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_2_z_up r 7 8 h19)
    (cut8_0_9_up r 2 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_2_9_up r 8 h18)
    (cut2_0_8_us r 2 h11)
    (cut2_7_8_us r 0 h9)
    (cut2_9_8_7s r h5)
    (cut2_8_z_9s r 8 h6)

theorem seed24736 (r : Model) : Yes (asgn r) (seeds 24736) :=
  moveClause r 24736 (sparseMask 0x18f01aa01c0041304d804ea07cb084a0856087308ee08f609050969096e09e90c0b3097309d317d31b7327732793293379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h14)
    (cut0_9_z_7s r 3 h10)
    (cut0_8_z_9s r 3 h9)
    (cut0_3_z_8s r 3 h12)
    (cut7_0_z_us r 0 3 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_8_z_9p r 0 h22)
    (cut7_3_z_8s r 0 h7)
    (cut9_0_z_up r 7 3 h17)
    (cut9_7_z_up r 7 0 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_3_z_up r 7 8 h19)
    (cut8_0_9_up r 3 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_3_9_up r 8 h18)
    (cut3_0_8_us r 3 h11)
    (cut3_7_8_us r 0 h8)
    (cut3_9_8_7s r h5)
    (cut3_8_z_9s r 8 h6)

theorem seed24737 (r : Model) : Yes (asgn r) (seeds 24737) :=
  moveClause r 24737 (sparseMask 0x18f01aa01c0051b05da05ec07cb084a0856087308ee08f609050969096e09fd0c0b30c330c5317d31b732db32dd32ef37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h14)
    (cut0_9_z_7s r 4 h10)
    (cut0_8_z_9s r 4 h9)
    (cut0_4_z_8s r 4 h12)
    (cut7_0_z_us r 0 4 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_8_z_9p r 0 h22)
    (cut7_4_z_8s r 0 h7)
    (cut9_0_z_up r 7 4 h17)
    (cut9_7_z_up r 7 0 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_4_z_up r 7 8 h19)
    (cut8_0_9_up r 4 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_4_9_up r 8 h18)
    (cut4_0_8_us r 4 h11)
    (cut4_7_8_us r 0 h8)
    (cut4_9_8_7s r h5)
    (cut4_8_z_9s r 8 h6)

theorem seed24738 (r : Model) : Yes (asgn r) (seeds 24738) :=
  moveClause r 24738 (sparseMask 0x33018f01aa01c0061506c006d0084a0856087308ee08f609050969096e0c0b30eb30f330fb3369336b336d337b338337eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h13)
    (cut0_9_5_7s r h7)
    (cut0_8_5_9s r h8)
    (cut0_5_z_8s r 5 h12)
    (cut7_0_z_us r 0 5 h15)
    (cut7_9_z_us r 0 7 h14)
    (cut7_8_z_9p r 0 h22)
    (cut7_5_z_8s r 0 h9)
    (cut9_0_z_up r 7 5 h17)
    (cut9_7_z_up r 7 0 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_5_z_up r 7 8 h19)
    (cut8_0_9_up r 5 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_5_9_up r 8 h18)
    (cut5_0_8_us r 5 h11)
    (cut5_7_8_us r 0 h10)
    (cut5_9_8_7s r h5)
    (cut5_8_z_9s r 8 h6)

theorem seed24739 (r : Model) : Yes (asgn r) (seeds 24739) :=
  moveClause r 24739 (sparseMask 0x3d018f01aa01c006f30790079e084a0856087308ee08f6090509600969096e0c0b312b3133313b33eb33ed33ef33f733ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6951 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq201 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h12)
    (cut0_9_6_7s r h6)
    (cut0_8_6_9s r h7)
    (cut0_6_z_8s r 6 h11)
    (cut7_0_z_us r 0 6 h14)
    (cut7_9_z_us r 0 7 h13)
    (cut7_8_z_9p r 0 h21)
    (cut7_6_z_8s r 0 h8)
    (cut9_0_z_up r 7 6 h16)
    (cut9_7_z_up r 7 0 h20)
    (cut9_8_z_up r 7 9 h22)
    (cut9_6_z_up r 7 8 h18)
    (cut8_0_9_up r 6 h15)
    (cut8_7_9_up r 0 h19)
    (cut8_9_z_up r 9 7 h24)
    (cut8_6_9_up r 8 h17)
    (cut6_0_8_us r 6 h10)
    (cut6_7_8_us r 0 h9)
    (cut6_9_8_7p r h23)
    (cut6_8_z_9s r 8 h5)

theorem seed24740 (r : Model) : Yes (asgn r) (seeds 24740) :=
  moveClause r 24740 (sparseMask 0x65084a0856087308ee08f609050969096e097d09cc0c0b3185318d31c1345534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTest r.q 0 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_9_10_7s r h6)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h7)
    (cut7_0_z_10s r 0 h8)
    (cut7_9_z_us r 0 7 h10)
    (cut7_8_z_9p r 0 h13)
    (cut7_10_z_8p r 0 h16)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_0_9_10p r )
    (cut8_7_9_up r 0 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed24741 (r : Model) : Yes (asgn r) (seeds 24741) :=
  moveClause r 24741 (sparseMask 0x18f01c0041f07cb085609050969098109ca09e90c0b30af30b5317d31f5329532a732a937c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 7 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h14)
    (cut0_9_z_7s r 3 h10)
    (cut0_10_z_9s r 3 h9)
    (cut0_3_z_10s r 3 h12)
    (cut7_0_z_us r 0 3 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_10_z_9p r 0 h18)
    (cut7_3_z_10s r 0 h6)
    (cut9_0_z_up r 7 3 h16)
    (cut9_7_z_up r 7 0 h17)
    (cut9_10_z_up r 7 9)
    (cut9_3_z_10p r 7)
    (cut10_0_z_up r 9 3)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)
    (cut10_3_z_up r 9 10)
    (cut3_0_10_us r 3 h11)
    (cut3_7_10_us r 0 h7)
    (cut3_9_10_7s r h5)
    (cut3_10_z_9s r 10 h8)

theorem seed24742 (r : Model) : Yes (asgn r) (seeds 24742) :=
  moveClause r 24742 (sparseMask 0x18f01c0052707cb085609050969098109ca09fd0c0b30cb30cd317d31f532f132fb32fd37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 7 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h14)
    (cut0_9_z_7s r 4 h10)
    (cut0_10_z_9s r 4 h9)
    (cut0_4_z_10s r 4 h12)
    (cut7_0_z_us r 0 4 h15)
    (cut7_9_z_us r 0 7 h13)
    (cut7_10_z_9p r 0 h18)
    (cut7_4_z_10s r 0 h6)
    (cut9_0_z_up r 7 4 h16)
    (cut9_7_z_up r 7 0 h17)
    (cut9_10_z_up r 7 9)
    (cut9_4_z_10p r 7)
    (cut10_0_z_up r 9 4)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)
    (cut10_4_z_up r 9 10)
    (cut4_0_10_us r 4 h11)
    (cut4_7_10_us r 0 h7)
    (cut4_9_10_7s r h5)
    (cut4_10_z_9s r 10 h8)

theorem seed24743 (r : Model) : Yes (asgn r) (seeds 24743) :=
  moveClause r 24743 (sparseMask 0x33018f01c00621085609050969098109ca0c0b30eb3107310f337b338733913393339937fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6889 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 7 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h13)
    (cut0_9_5_7s r h10)
    (cut0_10_5_9s r h6)
    (cut0_5_z_10s r 5 h12)
    (cut7_0_z_us r 0 5 h15)
    (cut7_9_z_us r 0 7 h14)
    (cut7_10_z_9p r 0 h18)
    (cut7_5_z_10s r 0 h7)
    (cut9_0_z_up r 7 5 h16)
    (cut9_7_z_up r 7 0 h17)
    (cut9_10_z_up r 7 9)
    (cut9_5_z_10p r 7)
    (cut10_0_z_up r 9 5)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)
    (cut10_5_z_up r 9 10)
    (cut5_0_10_us r 5 h11)
    (cut5_7_10_us r 0 h8)
    (cut5_9_10_7s r h5)
    (cut5_10_z_9s r 10 h9)

theorem seed24744 (r : Model) : Yes (asgn r) (seeds 24744) :=
  moveClause r 24744 (sparseMask 0x3d018f01c006ff08560905095e0969098109ca0c0b312b3147314f33f7340334073409340f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6963 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6951 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq201 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1200 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 7 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h12)
    (cut0_9_6_7s r h9)
    (cut0_10_6_9s r h5)
    (cut0_6_z_10s r 6 h11)
    (cut7_0_z_us r 0 6 h14)
    (cut7_9_z_us r 0 7 h13)
    (cut7_10_z_9p r 0 h18)
    (cut7_6_z_10s r 0 h6)
    (cut9_0_z_up r 7 6 h15)
    (cut9_7_z_up r 7 0 h16)
    (cut9_10_z_up r 7 9)
    (cut9_6_z_10p r 7)
    (cut10_0_z_up r 9 6)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)
    (cut10_6_z_up r 9 10)
    (cut6_0_10_us r 6 h10)
    (cut6_7_10_us r 0 h7)
    (cut6_9_10_7p r h17)
    (cut6_10_z_9s r 10 h8)

theorem seed24745 (r : Model) : Yes (asgn r) (seeds 24745) :=
  moveClause r 24745 (sparseMask 0x5101a601c008480856087908ec09050969098109ca0c0b3171317931bf34533489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6997 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq212 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1068 r) rfl
  let h15 := pos h (eq1143 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 0 7 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h9)
    (cut0_9_8_7s r h6)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h7)
    (cut7_0_z_8s r 0 h8)
    (cut7_9_z_us r 0 7 h10)
    (cut7_10_z_9p r 0 h16)
    (cut7_8_z_10p r 0 h15)
    (cut9_0_z_up r 7 8 h12)
    (cut9_7_z_up r 7 0 h14)
    (cut9_10_z_up r 7 9)
    (cut9_8_z_10p r 7)
    (cut10_0_z_up r 9 8)
    (cut10_7_z_up r 9 0)
    (cut10_9_z_up r 9 7)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h11)
    (cut8_7_10_up r 0 h13)
    (cut8_9_10_up r 7)
    (cut8_10_z_9p r 10)

theorem seed24746 (r : Model) : Yes (asgn r) (seeds 24746) :=
  moveClause r 24746 (sparseMask 0xa3018f01fd031503bd07cb07f3097909cd09d109e30c0b30ab30b131873189318b321b321f32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 7 10 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 2 0 h16)
    (cut0_10_z_7s r 2 h11)
    (cut0_1_z_10s r 2 h13)
    (cut0_2_z_us r 2 1 h18)
    (cut7_0_z_us r 0 2 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_1_z_10s r 0 h7)
    (cut7_2_z_us r 0 1 h17)
    (cut10_0_z_up r 7 2)
    (cut10_7_z_up r 7 0)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut1_0_10_us r 2 h12)
    (cut1_7_10_us r 0 h8)
    (cut1_10_z_7s r 10 h10)
    (cut1_2_10_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_7_z_us r 1 0 h15)
    (cut2_10_z_7s r 1 h9)
    (cut2_1_z_10s r 1 h5)

theorem seed24747 (r : Model) : Yes (asgn r) (seeds 24747) :=
  moveClause r 24747 (sparseMask 0xdd018f01fd042304c507cb0807097909cd09e909f90c0b30ab30b13187318931fb31ff321b321f3265) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6750 r) rfl
  let h6 := neg h (eq6715 r) rfl
  let h7 := neg h (eq6713 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 10 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 3 0 h16)
    (cut0_10_z_7s r 3 h11)
    (cut0_1_z_10s r 3 h13)
    (cut0_3_z_us r 3 1 h18)
    (cut7_0_z_us r 0 3 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_1_z_10s r 0 h6)
    (cut7_3_z_us r 0 1 h17)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_1_z_up r 7 10)
    (cut10_3_z_up r 7 1)
    (cut1_0_10_us r 3 h12)
    (cut1_7_10_us r 0 h7)
    (cut1_10_z_7s r 10 h10)
    (cut1_3_10_us r 1 h9)
    (cut3_0_z_us r 1 3 h20)
    (cut3_7_z_us r 1 0 h15)
    (cut3_10_z_7s r 1 h5)
    (cut3_1_z_10s r 1 h8)

theorem seed24748 (r : Model) : Yes (asgn r) (seeds 24748) :=
  moveClause r 24748 (sparseMask 0x117018f01fd052b05c707cb081b097909cd09fd0a0d0c0b30ab30b13187318932033207321b321f32d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6715 r) rfl
  let h7 := neg h (eq6713 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 7 10 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_10_z_7s r 4 h11)
    (cut0_1_z_10s r 4 h13)
    (cut0_4_z_us r 4 1 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_1_z_10s r 0 h6)
    (cut7_4_z_us r 0 1 h17)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut1_0_10_us r 4 h12)
    (cut1_7_10_us r 0 h7)
    (cut1_10_z_7s r 10 h10)
    (cut1_4_10_us r 1 h9)
    (cut4_0_z_us r 1 4 h20)
    (cut4_7_z_us r 1 0 h15)
    (cut4_10_z_7s r 1 h5)
    (cut4_1_z_10s r 1 h8)

theorem seed24749 (r : Model) : Yes (asgn r) (seeds 24749) :=
  moveClause r 24749 (sparseMask 0x69018f020102af031107cb07df097909cd0a4f0a5f0c0b30ad30b331873189318b321d322132973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 10 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h16)
    (cut0_10_z_7s r 1 h11)
    (cut0_2_z_10s r 1 h13)
    (cut0_1_z_us r 1 2 h18)
    (cut7_0_z_us r 0 1 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_2_z_10s r 0 h7)
    (cut7_1_z_us r 0 2 h17)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_2_z_up r 7 10)
    (cut10_1_z_up r 7 2)
    (cut2_0_10_us r 1 h12)
    (cut2_7_10_us r 0 h8)
    (cut2_10_z_7s r 10 h9)
    (cut2_1_10_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_7_z_us r 2 0 h15)
    (cut1_10_z_7s r 2 h10)
    (cut1_2_z_10s r 2 h6)

theorem seed24750 (r : Model) : Yes (asgn r) (seeds 24750) :=
  moveClause r 24750 (sparseMask 0xdd018f0311042304c507cb0807097909cd09e90a6d0c0b30ad30b33187318b31fd3201321d32213265) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6750 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 3 0 h16)
    (cut0_10_z_7s r 3 h11)
    (cut0_2_z_10s r 3 h13)
    (cut0_3_z_us r 3 2 h18)
    (cut7_0_z_us r 0 3 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_2_z_10s r 0 h6)
    (cut7_3_z_us r 0 2 h17)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_2_z_up r 7 10)
    (cut10_3_z_up r 7 2)
    (cut2_0_10_us r 3 h12)
    (cut2_7_10_us r 0 h7)
    (cut2_10_z_7s r 10 h10)
    (cut2_3_10_us r 2 h9)
    (cut3_0_z_us r 2 3 h20)
    (cut3_7_z_us r 2 0 h15)
    (cut3_10_z_7s r 2 h5)
    (cut3_2_z_10s r 2 h8)

theorem seed24751 (r : Model) : Yes (asgn r) (seeds 24751) :=
  moveClause r 24751 (sparseMask 0x117018f0311052b05c707cb081b097909cd09fd0a7d0c0b30ad30b33187318b32053209321d322132d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 7 10 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_10_z_7s r 4 h11)
    (cut0_2_z_10s r 4 h13)
    (cut0_4_z_us r 4 2 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_2_z_10s r 0 h6)
    (cut7_4_z_us r 0 2 h17)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_2_z_up r 7 10)
    (cut10_4_z_up r 7 2)
    (cut2_0_10_us r 4 h12)
    (cut2_7_10_us r 0 h7)
    (cut2_10_z_7s r 10 h10)
    (cut2_4_10_us r 2 h9)
    (cut4_0_z_us r 2 4 h20)
    (cut4_7_z_us r 2 0 h15)
    (cut4_10_z_7s r 2 h5)
    (cut4_2_z_10s r 2 h8)

theorem seed24752 (r : Model) : Yes (asgn r) (seeds 24752) :=
  moveClause r 24752 (sparseMask 0x3d016d018f031107030781083d097909cd0a970c0b312b318b32153219321d322133a933ab33e73405) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6958 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6913 r) rfl
  let h8 := neg h (eq6912 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_6_us r 0 h14)
    (cut0_10_6_7s r h5)
    (cut0_2_6_10s r h8)
    (cut0_6_z_us r 6 2 h18)
    (cut7_0_z_us r 0 6 h19)
    (cut7_10_z_us r 0 7 h15)
    (cut7_2_z_10s r 0 h9)
    (cut7_6_z_us r 0 2 h17)
    (cut10_0_z_up r 7 6)
    (cut10_7_z_up r 7 0)
    (cut10_2_z_up r 7 10)
    (cut10_6_z_up r 7 2)
    (cut2_0_10_6s r h7)
    (cut2_7_10_us r 0 h10)
    (cut2_10_z_7s r 10 h13)
    (cut2_6_10_us r 2 h12)
    (cut6_0_z_us r 2 6 h20)
    (cut6_7_z_us r 2 0 h16)
    (cut6_10_z_7s r 2 h6)
    (cut6_2_z_10s r 2 h11)

theorem seed24753 (r : Model) : Yes (asgn r) (seeds 24753) :=
  moveClause r 24753 (sparseMask 0x69018f020102af041f07cb07df097909cd0a4f0ac30c0b30af30b53187318931fb31ff326532a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 7 10 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h16)
    (cut0_10_z_7s r 1 h11)
    (cut0_3_z_10s r 1 h13)
    (cut0_1_z_us r 1 3 h18)
    (cut7_0_z_us r 0 1 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_3_z_10s r 0 h5)
    (cut7_1_z_us r 0 3 h17)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_3_z_up r 7 10)
    (cut10_1_z_up r 7 3)
    (cut3_0_10_us r 1 h12)
    (cut3_7_10_us r 0 h6)
    (cut3_10_z_7s r 10 h7)
    (cut3_1_10_us r 3 h8)
    (cut1_0_z_us r 3 1 h20)
    (cut1_7_z_us r 3 0 h15)
    (cut1_10_z_7s r 3 h10)
    (cut1_3_z_10s r 3 h9)

theorem seed24754 (r : Model) : Yes (asgn r) (seeds 24754) :=
  moveClause r 24754 (sparseMask 0x117018f041f052b05c707cb081b097909cd09fd0adf0c0b30af30b531873265329b329d32a732a932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 7 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_z_us r 4 0 h16)
    (cut0_10_z_7s r 4 h11)
    (cut0_3_z_10s r 4 h13)
    (cut0_4_z_us r 4 3 h18)
    (cut7_0_z_us r 0 4 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_3_z_10s r 0 h6)
    (cut7_4_z_us r 0 3 h17)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut3_0_10_us r 4 h12)
    (cut3_7_10_us r 0 h7)
    (cut3_10_z_7s r 10 h10)
    (cut3_4_10_us r 3 h9)
    (cut4_0_z_us r 3 4 h20)
    (cut4_7_z_us r 3 0 h15)
    (cut4_10_z_7s r 3 h5)
    (cut4_3_z_10s r 3 h8)

theorem seed24755 (r : Model) : Yes (asgn r) (seeds 24755) :=
  moveClause r 24755 (sparseMask 0x5b01c0041f085609130969097909cd0b110c0b317b3183326532a732a932ad3459348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq7000 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_10_9_7s r h7)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut7_0_z_9s r 0 h12)
    (cut7_10_z_us r 0 7 h14)
    (cut7_3_z_10s r 0 h9)
    (cut7_9_z_us r 0 3 h15)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut3_0_10_9s r h5)
    (cut3_7_10_us r 0 h10)
    (cut3_10_z_7s r 10 h11)
    (cut3_9_10_us r 3 h8)
    (cut9_0_z_up r 3 9 h17)
    (cut9_7_z_up r 3 0 h18)
    (cut9_10_z_up r 3 7)
    (cut9_3_z_10p r 3)

theorem seed24756 (r : Model) : Yes (asgn r) (seeds 24756) :=
  moveClause r 24756 (sparseMask 0xdd018f042304c5052707cb0807097909cd09e90b410c0b30cb30cd31873265329b329d32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 7 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h16)
    (cut0_10_z_7s r 3 h11)
    (cut0_4_z_10s r 3 h13)
    (cut0_3_z_us r 3 4 h18)
    (cut7_0_z_us r 0 3 h19)
    (cut7_10_z_us r 0 7 h14)
    (cut7_4_z_10s r 0 h5)
    (cut7_3_z_us r 0 4 h17)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_4_z_up r 7 10)
    (cut10_3_z_up r 7 4)
    (cut4_0_10_us r 3 h12)
    (cut4_7_10_us r 0 h6)
    (cut4_10_z_7s r 10 h7)
    (cut4_3_10_us r 4 h8)
    (cut3_0_z_us r 4 3 h20)
    (cut3_7_z_us r 4 0 h15)
    (cut3_10_z_7s r 4 h10)
    (cut3_4_z_10s r 4 h9)

theorem seed24757 (r : Model) : Yes (asgn r) (seeds 24757) :=
  moveClause r 24757 (sparseMask 0x5101ab052705d8084b087d08ef097909cd09d00b6b0c0b3171317932d132fb32fd32ff3457346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6999 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h13)
    (cut0_10_8_7s r h7)
    (cut0_4_8_10s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut7_0_z_8s r 0 h12)
    (cut7_10_z_us r 0 7 h14)
    (cut7_4_z_10s r 0 h9)
    (cut7_8_z_us r 0 4 h15)
    (cut10_0_z_up r 7 8)
    (cut10_7_z_up r 7 0)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut4_0_10_8s r h5)
    (cut4_7_10_us r 0 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_0_z_us r 4 8 h18)
    (cut8_7_z_us r 4 0 h17)
    (cut8_10_z_up r 4 7 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed24758 (r : Model) : Yes (asgn r) (seeds 24758) :=
  moveClause r 24758 (sparseMask 0x5b01c00527085609130969097909cd0b710c0b317b318332d132fb32fd3301345934933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq7000 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_10_9_7s r h7)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut7_0_z_9s r 0 h12)
    (cut7_10_z_us r 0 7 h14)
    (cut7_4_z_10s r 0 h9)
    (cut7_9_z_us r 0 4 h15)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut4_0_10_9s r h5)
    (cut4_7_10_us r 0 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_0_z_up r 4 9 h17)
    (cut9_7_z_up r 4 0 h18)
    (cut9_10_z_up r 4 7)
    (cut9_4_z_10p r 4)

theorem seed24759 (r : Model) : Yes (asgn r) (seeds 24759) :=
  moveClause r 24759 (sparseMask 0x18f01df02af062107cb097909cd0a4f0c0b306f307530ed3107310f3187320b320f335f339133933505) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7086 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 10 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_10_z_7s r 1 h11)
    (cut0_5_z_10s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut7_0_z_us r 0 1 h20)
    (cut7_10_z_us r 0 7 h17)
    (cut7_5_z_10s r 0 h6)
    (cut7_1_z_us r 0 5 h19)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_5_z_up r 7 10)
    (cut10_1_z_up r 7 5)
    (cut5_0_10_us r 1 h12)
    (cut5_7_10_us r 0 h7)
    (cut5_10_z_7s r 10 h8)
    (cut5_1_10_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_7_5_us r 0 h14)
    (cut1_10_5_7s r h5)
    (cut1_5_z_10s r 5 h10)

theorem seed24760 (r : Model) : Yes (asgn r) (seeds 24760) :=
  moveClause r 24760 (sparseMask 0x18f040104c5062107cb097909cd09e90c0b307330793107310f31873235329f32a1335f3391339335a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_10_z_7s r 3 h12)
    (cut0_5_z_10s r 3 h14)
    (cut0_3_z_5s r 3 h16)
    (cut7_0_z_us r 0 3 h20)
    (cut7_10_z_us r 0 7 h17)
    (cut7_5_z_10s r 0 h6)
    (cut7_3_z_us r 0 5 h19)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_5_z_up r 7 10)
    (cut10_3_z_up r 7 5)
    (cut5_0_10_us r 3 h13)
    (cut5_7_10_us r 0 h7)
    (cut5_10_z_7s r 10 h8)
    (cut5_3_10_us r 5 h9)
    (cut3_0_5_us r 3 h15)
    (cut3_7_5_us r 0 h11)
    (cut3_10_5_7s r h5)
    (cut3_5_z_10s r 5 h10)

theorem seed24761 (r : Model) : Yes (asgn r) (seeds 24761) :=
  moveClause r 24761 (sparseMask 0x5101ab062106be084b086508ef097909cd09d00c0b30f531713179335f339133933397345734773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6999 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h13)
    (cut0_10_8_7s r h7)
    (cut0_5_8_10s r h6)
    (cut0_8_z_5s r 8 h14)
    (cut7_0_z_8s r 0 h12)
    (cut7_10_z_us r 0 7 h15)
    (cut7_5_z_10s r 0 h9)
    (cut7_8_z_us r 0 5 h16)
    (cut10_0_z_up r 7 8)
    (cut10_7_z_up r 7 0)
    (cut10_5_z_up r 7 10)
    (cut10_8_z_up r 7 5)
    (cut5_0_10_8s r h5)
    (cut5_7_10_us r 0 h10)
    (cut5_10_z_7s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_0_z_us r 5 8 h18)
    (cut8_7_z_us r 5 0 h17)
    (cut8_10_z_up r 5 7 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed24762 (r : Model) : Yes (asgn r) (seeds 24762) :=
  moveClause r 24762 (sparseMask 0x5b01c00621085608fd0969097909cd0c0b30ff317b3183335f33913393339b345934973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq7000 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 7 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h13)
    (cut0_10_9_7s r h7)
    (cut0_5_9_10s r h6)
    (cut0_9_z_5s r 9 h14)
    (cut7_0_z_9s r 0 h12)
    (cut7_10_z_us r 0 7 h15)
    (cut7_5_z_10s r 0 h9)
    (cut7_9_z_us r 0 5 h16)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut5_0_10_9s r h5)
    (cut5_7_10_us r 0 h10)
    (cut5_10_z_7s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h17)
    (cut9_7_z_up r 5 0 h18)
    (cut9_10_z_up r 5 7)
    (cut9_5_z_10p r 5)

theorem seed24763 (r : Model) : Yes (asgn r) (seeds 24763) :=
  moveClause r 24763 (sparseMask 0x18f01e502af06ff07cb097909cd0a4f0c0b307b3081312d3147314f31873213321733e734073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 10 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h18)
    (cut0_10_z_7s r 1 h11)
    (cut0_6_z_10s r 1 h13)
    (cut0_1_z_6s r 1 h16)
    (cut7_0_z_us r 0 1 h20)
    (cut7_10_z_us r 0 7 h17)
    (cut7_6_z_10s r 0 h6)
    (cut7_1_z_us r 0 6 h19)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_6_z_up r 7 10)
    (cut10_1_z_up r 7 6)
    (cut6_0_10_us r 1 h12)
    (cut6_7_10_us r 0 h7)
    (cut6_10_z_7s r 10 h8)
    (cut6_1_10_us r 6 h9)
    (cut1_0_6_us r 1 h15)
    (cut1_7_6_us r 0 h14)
    (cut1_10_6_7s r h5)
    (cut1_6_z_10s r 6 h10)

theorem seed24764 (r : Model) : Yes (asgn r) (seeds 24764) :=
  moveClause r 24764 (sparseMask 0x18f01a601f102c007cb0848087908ec097909cd09d00a4f0c0b30933099318731af31b331bf32233725) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 1 0 h14)
    (cut0_10_z_7s r 1 h10)
    (cut0_8_z_10s r 1 h7)
    (cut0_1_z_8s r 1 h12)
    (cut7_0_z_us r 0 1 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_8_z_10p r 0 h19)
    (cut7_1_z_8s r 0 h8)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_1_z_up r 7 8)
    (cut8_0_10_up r 1 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_1_10_up r 8 h17)
    (cut1_0_8_us r 1 h11)
    (cut1_7_8_us r 0 h9)
    (cut1_10_8_7s r h5)
    (cut1_8_z_10s r 8 h6)

theorem seed24765 (r : Model) : Yes (asgn r) (seeds 24765) :=
  moveClause r 24765 (sparseMask 0x18f01a6030503ce07cb0848087908ec097909cd09d009d10c0b3095309b318731b131b531bf32253769) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 2 0 h14)
    (cut0_10_z_7s r 2 h10)
    (cut0_8_z_10s r 2 h7)
    (cut0_2_z_8s r 2 h12)
    (cut7_0_z_us r 0 2 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_8_z_10p r 0 h19)
    (cut7_2_z_8s r 0 h8)
    (cut10_0_z_up r 7 2)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_2_z_up r 7 8)
    (cut8_0_10_up r 2 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_2_10_up r 8 h17)
    (cut2_0_8_us r 2 h11)
    (cut2_7_8_us r 0 h9)
    (cut2_10_8_7s r h5)
    (cut2_8_z_10s r 8 h6)

theorem seed24766 (r : Model) : Yes (asgn r) (seeds 24766) :=
  moveClause r 24766 (sparseMask 0x18f01a6041304d607cb0848087908ec097909cd09d009e90c0b3097309d318731bf3277327932ab37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h14)
    (cut0_10_z_7s r 3 h10)
    (cut0_8_z_10s r 3 h9)
    (cut0_3_z_8s r 3 h12)
    (cut7_0_z_us r 0 3 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_8_z_10p r 0 h19)
    (cut7_3_z_8s r 0 h7)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_3_z_up r 7 8)
    (cut8_0_10_up r 3 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_3_10_up r 8 h17)
    (cut3_0_8_us r 3 h11)
    (cut3_7_8_us r 0 h8)
    (cut3_10_8_7s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed24767 (r : Model) : Yes (asgn r) (seeds 24767) :=
  moveClause r 24767 (sparseMask 0x18f01a6051b05d807cb0848087908ec097909cd09d009fd0c0b30c330c5318731bf32db32dd32ff37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h14)
    (cut0_10_z_7s r 4 h10)
    (cut0_8_z_10s r 4 h9)
    (cut0_4_z_8s r 4 h12)
    (cut7_0_z_us r 0 4 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_8_z_10p r 0 h19)
    (cut7_4_z_8s r 0 h7)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_4_z_up r 7 8)
    (cut8_0_10_up r 4 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_4_10_up r 8 h17)
    (cut4_0_8_us r 4 h11)
    (cut4_7_8_us r 0 h8)
    (cut4_10_8_7s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed24768 (r : Model) : Yes (asgn r) (seeds 24768) :=
  moveClause r 24768 (sparseMask 0x33018f01a6061506be0848087908ec097909cd09d00c0b30eb30f330fb3369336b3371338f339737ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h13)
    (cut0_10_5_7s r h7)
    (cut0_8_5_10s r h8)
    (cut0_5_z_8s r 5 h12)
    (cut7_0_z_us r 0 5 h15)
    (cut7_10_z_us r 0 7 h14)
    (cut7_8_z_10p r 0 h19)
    (cut7_5_z_8s r 0 h9)
    (cut10_0_z_up r 7 5)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_5_z_up r 7 8)
    (cut8_0_10_up r 5 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_5_10_up r 8 h17)
    (cut5_0_8_us r 5 h11)
    (cut5_7_8_us r 0 h10)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h6)

theorem seed24769 (r : Model) : Yes (asgn r) (seeds 24769) :=
  moveClause r 24769 (sparseMask 0x3d018f01a606f3078e0848087908ec097909c609cd09d00c0b312b3133313b33eb33ed33f33405340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6958 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq201 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_6_us r 0 h12)
    (cut0_10_6_7s r h6)
    (cut0_8_6_10s r h7)
    (cut0_6_z_8s r 6 h11)
    (cut7_0_z_us r 0 6 h14)
    (cut7_10_z_us r 0 7 h13)
    (cut7_8_z_10p r 0 h18)
    (cut7_6_z_8s r 0 h8)
    (cut10_0_z_up r 7 6)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_6_z_up r 7 8)
    (cut8_0_10_up r 6 h15)
    (cut8_7_10_up r 0 h17)
    (cut8_10_z_up r 10 7 h20)
    (cut8_6_10_up r 8 h16)
    (cut6_0_8_us r 6 h10)
    (cut6_7_8_us r 0 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h5)

theorem seed24770 (r : Model) : Yes (asgn r) (seeds 24770) :=
  moveClause r 24770 (sparseMask 0x5b01c008480856087908ec09090968097909cd09d00c0b317b318331b9345934a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7000 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_10_9_7s r h6)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h7)
    (cut7_0_z_9s r 0 h8)
    (cut7_10_z_us r 0 7 h10)
    (cut7_8_z_10p r 0 h14)
    (cut7_9_z_8p r 0 h15)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_0_10_9p r )
    (cut8_7_10_up r 0 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h11)
    (cut9_7_z_up r 8 0 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed24771 (r : Model) : Yes (asgn r) (seeds 24771) :=
  moveClause r 24771 (sparseMask 0x18f041907cb090f0966097909cd09e90c0b30a330a9318731f3328f329132ad37b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h14)
    (cut0_10_z_7s r 3 h10)
    (cut0_9_z_10s r 3 h9)
    (cut0_3_z_9s r 3 h12)
    (cut7_0_z_us r 0 3 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_9_z_10p r 0 h16)
    (cut7_3_z_9s r 0 h7)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_9_z_up r 7 10)
    (cut10_3_z_up r 7 9)
    (cut9_0_10_up r 3)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut9_3_10_up r 9)
    (cut3_0_9_us r 3 h11)
    (cut3_7_9_us r 0 h8)
    (cut3_10_9_7s r h5)
    (cut3_9_z_10s r 9 h6)

theorem seed24772 (r : Model) : Yes (asgn r) (seeds 24772) :=
  moveClause r 24772 (sparseMask 0x18f052107cb090f0966097909cd09fd0c0b30c730c9318731f332eb32ed330137d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 4 0 h14)
    (cut0_10_z_7s r 4 h10)
    (cut0_9_z_10s r 4 h9)
    (cut0_4_z_9s r 4 h12)
    (cut7_0_z_us r 0 4 h15)
    (cut7_10_z_us r 0 7 h13)
    (cut7_9_z_10p r 0 h16)
    (cut7_4_z_9s r 0 h7)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_9_z_up r 7 10)
    (cut10_4_z_up r 7 9)
    (cut9_0_10_up r 4)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h11)
    (cut4_7_9_us r 0 h8)
    (cut4_10_9_7s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed24773 (r : Model) : Yes (asgn r) (seeds 24773) :=
  moveClause r 24773 (sparseMask 0x5101aa084a087308ee090f0966097909cd0c0b3171317931b734573487) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7023 r) rfl
  let h6 := neg h (eq6999 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq214 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTest r.q 0 7 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h9)
    (cut0_10_8_7s r h6)
    (cut0_9_8_10s r h5)
    (cut0_8_z_9s r 8 h7)
    (cut7_0_z_8s r 0 h8)
    (cut7_10_z_us r 0 7 h10)
    (cut7_9_z_10p r 0 h14)
    (cut7_8_z_9p r 0 h13)
    (cut10_0_z_up r 7 8)
    (cut10_7_z_up r 7 0)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut9_0_10_up r 8)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)
    (cut9_8_10_up r 9)
    (cut8_0_9_up r 8 h11)
    (cut8_7_9_up r 0 h12)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)

theorem seed24774 (r : Model) : Yes (asgn r) (seeds 24774) :=
  moveClause r 24774 (sparseMask 0x1f004b01aa01c002c302d403d103e2088f08a108f60913092f096e09e30aaf0c4d30a130a731b731bb3267326934d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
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
  fiveTestAlt r.q 0 8 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_1_9_8s r h6)
    (cut0_2_9_us r 1 h12)
    (cut0_9_z_us r 9 2 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_2_z_us r 0 1 h17)
    (cut8_9_z_up r 0 2 h24)
    (cut1_0_8_9s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_2_8_us r 1 h8)
    (cut1_9_8_us r 2 h9)
    (cut2_0_z_9s r 1 h11)
    (cut2_8_z_us r 1 0 h15)
    (cut2_1_z_8s r 1 h7)
    (cut2_9_z_us r 1 2 h13)
    (cut9_0_z_up r 2 9 h20)
    (cut9_8_z_up r 2 0 h23)
    (cut9_1_z_up r 2 8 h21)
    (cut9_2_z_up r 2 1 h22)

theorem seed24775 (r : Model) : Yes (asgn r) (seeds 24775) :=
  moveClause r 24775 (sparseMask 0x25004b01a602c303d1088f08a10985099d09d009e30ab30c4d30ad30b331bf31c33267326934d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 0 8 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_1_10_8s r h6)
    (cut0_2_10_us r 1 h12)
    (cut0_10_z_us r 10 2 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_2_z_us r 0 1 h17)
    (cut8_10_z_up r 0 2 h20)
    (cut1_0_8_10s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_2_8_us r 1 h8)
    (cut1_10_8_us r 2 h9)
    (cut2_0_z_10s r 1 h11)
    (cut2_8_z_us r 1 0 h15)
    (cut2_1_z_8s r 1 h7)
    (cut2_10_z_us r 1 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)

theorem seed24776 (r : Model) : Yes (asgn r) (seeds 24776) :=
  moveClause r 24776 (sparseMask 0x1f004b01aa01c002c302d404d904ea088f08b308f60913093d096e09f90b110c4d30a330a9318f319331b731bb34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_1_9_8s r h6)
    (cut0_3_9_us r 1 h12)
    (cut0_9_z_us r 9 3 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_3_z_us r 0 1 h17)
    (cut8_9_z_up r 0 3 h24)
    (cut1_0_8_9s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_3_8_us r 1 h10)
    (cut1_9_8_us r 3 h7)
    (cut3_0_z_9s r 1 h11)
    (cut3_8_z_us r 1 0 h15)
    (cut3_1_z_8s r 1 h9)
    (cut3_9_z_us r 1 3 h13)
    (cut9_0_z_up r 3 9 h20)
    (cut9_8_z_up r 3 0 h23)
    (cut9_1_z_up r 3 8 h21)
    (cut9_3_z_up r 3 1 h22)

theorem seed24777 (r : Model) : Yes (asgn r) (seeds 24777) :=
  moveClause r 24777 (sparseMask 0x25004b01a602c304d9088f08b3098509a909d009f90b150c4d30af30b5318f319331bf31c334d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTestAlt r.q 0 8 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h6)
    (cut0_3_10_us r 1 h12)
    (cut0_10_z_us r 10 3 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_3_z_us r 0 1 h17)
    (cut8_10_z_up r 0 3 h20)
    (cut1_0_8_10s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_3_8_us r 1 h10)
    (cut1_10_8_us r 3 h7)
    (cut3_0_z_10s r 1 h11)
    (cut3_8_z_us r 1 0 h15)
    (cut3_1_z_8s r 1 h9)
    (cut3_10_z_us r 1 3 h13)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)

theorem seed24778 (r : Model) : Yes (asgn r) (seeds 24778) :=
  moveClause r 24778 (sparseMask 0x1f004b01aa01c002c302d405db05ec088f08c508f60913094b096e0a0d0b710c4d30c730c93197319b31b731bb34d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_1_9_8s r h6)
    (cut0_4_9_us r 1 h12)
    (cut0_9_z_us r 9 4 h14)
    (cut8_0_z_9p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_4_z_us r 0 1 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut1_0_8_9s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_4_8_us r 1 h10)
    (cut1_9_8_us r 4 h7)
    (cut4_0_z_9s r 1 h11)
    (cut4_8_z_us r 1 0 h15)
    (cut4_1_z_8s r 1 h9)
    (cut4_9_z_us r 1 4 h13)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_1_z_up r 4 8 h21)
    (cut9_4_z_up r 4 1 h22)

theorem seed24779 (r : Model) : Yes (asgn r) (seeds 24779) :=
  moveClause r 24779 (sparseMask 0x25004b01a602c305db088f08c5098509b509d00a0d0b750c4d30cb30cd3197319b31bf31c334d734d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 0 8 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h6)
    (cut0_4_10_us r 1 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_4_z_us r 0 1 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut1_0_8_10s r h5)
    (cut1_8_z_us r 8 0 h16)
    (cut1_4_8_us r 1 h10)
    (cut1_10_8_us r 4 h7)
    (cut4_0_z_10s r 1 h11)
    (cut4_8_z_us r 1 0 h15)
    (cut4_1_z_8s r 1 h9)
    (cut4_10_z_us r 1 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)

theorem seed24780 (r : Model) : Yes (asgn r) (seeds 24780) :=
  moveClause r 24780 (sparseMask 0x25004b01a602c306c1088f08d5097109bf09d00a1d0c4d31073109310f319f31a331bf34d734d93519) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7096 r) rfl
  let h6 := neg h (eq7064 r) rfl
  let h7 := neg h (eq7063 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h7)
    (cut0_5_10_us r 1 h13)
    (cut0_10_z_5s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_5_z_us r 0 1 h17)
    (cut8_10_z_up r 0 5 h20)
    (cut1_0_8_10s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_5_8_us r 1 h10)
    (cut1_10_8_5s r h5)
    (cut5_0_z_10s r 1 h11)
    (cut5_8_z_us r 1 0 h15)
    (cut5_1_z_8s r 1 h9)
    (cut5_10_z_us r 1 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)

theorem seed24781 (r : Model) : Yes (asgn r) (seeds 24781) :=
  moveClause r 24781 (sparseMask 0x1f004b01aa01c002c302d40791079e088f08e308f609010961096e0a2b0c4d313d313f314531a731ab31b734d334d5361f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7227 r) rfl
  let h6 := neg h (eq7062 r) rfl
  let h7 := neg h (eq7061 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 1 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_1_9_8s r h7)
    (cut0_6_9_us r 1 h13)
    (cut0_9_z_6s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_6_z_us r 0 1 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut1_0_8_9s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_6_8_us r 1 h10)
    (cut1_9_8_6s r h5)
    (cut6_0_z_9s r 1 h11)
    (cut6_8_z_us r 1 0 h15)
    (cut6_1_z_8s r 1 h9)
    (cut6_9_z_us r 1 6 h14)
    (cut9_0_z_up r 6 9 h20)
    (cut9_8_z_up r 6 0 h23)
    (cut9_1_z_up r 6 8 h21)
    (cut9_6_z_up r 6 1 h22)

theorem seed24782 (r : Model) : Yes (asgn r) (seeds 24782) :=
  moveClause r 24782 (sparseMask 0x25004b01a602c30791088f08e3097509c709d00a2b0c4d31473149314f31a731ab31bf34d734d93621) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq7064 r) rfl
  let h7 := neg h (eq7063 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h7)
    (cut0_6_10_us r 1 h13)
    (cut0_10_z_6s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_6_z_us r 0 1 h17)
    (cut8_10_z_up r 0 6 h20)
    (cut1_0_8_10s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_6_8_us r 1 h10)
    (cut1_10_8_6s r h5)
    (cut6_0_z_10s r 1 h11)
    (cut6_8_z_us r 1 0 h15)
    (cut6_1_z_8s r 1 h9)
    (cut6_10_z_us r 1 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)

theorem seed24783 (r : Model) : Yes (asgn r) (seeds 24783) :=
  moveClause r 24783 (sparseMask 0x33018f01ab01f102c3060f06af06c1082d084b088f08ef0a370c4d30e930eb30f130f531af31b3335734ab34ad371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7042 r) rfl
  let h8 := neg h (eq7041 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 1 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_1_5_8s r h8)
    (cut0_7_5_us r 1 h14)
    (cut0_5_z_7s r 5 h15)
    (cut8_0_z_us r 0 5 h23)
    (cut8_1_z_us r 0 8 h22)
    (cut8_7_z_us r 0 1 h18)
    (cut8_5_z_us r 0 7 h20)
    (cut1_0_8_5s r h7)
    (cut1_8_z_us r 8 0 h17)
    (cut1_7_8_us r 1 h11)
    (cut1_5_8_7s r h6)
    (cut7_0_z_us r 1 5 h24)
    (cut7_8_z_us r 1 0 h16)
    (cut7_1_z_8s r 1 h10)
    (cut7_5_z_us r 1 7 h21)
    (cut5_0_7_us r 5 h13)
    (cut5_8_7_us r 0 h9)
    (cut5_1_7_8s r h5)
    (cut5_7_z_us r 7 1 h19)

theorem seed24784 (r : Model) : Yes (asgn r) (seeds 24784) :=
  moveClause r 24784 (sparseMask 0x1f004b01aa01c002c302d4084b0856088f08ef08f609050969096e0a370c4d317b317d318331af31b331b734d334d53723) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq7062 r) rfl
  let h7 := neg h (eq7061 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 1 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_1_9_8s r h7)
    (cut0_7_9_us r 1 h13)
    (cut0_9_z_7s r 9 h12)
    (cut8_0_z_9p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_7_z_us r 0 1 h17)
    (cut8_9_z_up r 0 7 h24)
    (cut1_0_8_9s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_7_8_us r 1 h10)
    (cut1_9_8_7s r h5)
    (cut7_0_z_9s r 1 h11)
    (cut7_8_z_us r 1 0 h15)
    (cut7_1_z_8s r 1 h9)
    (cut7_9_z_us r 1 7 h14)
    (cut9_0_z_up r 7 9 h20)
    (cut9_8_z_up r 7 0 h23)
    (cut9_1_z_up r 7 8 h21)
    (cut9_7_z_up r 7 1 h22)

theorem seed24785 (r : Model) : Yes (asgn r) (seeds 24785) :=
  moveClause r 24785 (sparseMask 0x6501a601f102c3084b088f08ef097909cd09d00a370c4d31853187318d31af31b331bf34d734d93725) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7064 r) rfl
  let h7 := neg h (eq7063 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h7)
    (cut0_7_10_us r 1 h13)
    (cut0_10_z_7s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_7_z_us r 0 1 h17)
    (cut8_10_z_up r 0 7 h20)
    (cut1_0_8_10s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_7_8_us r 1 h10)
    (cut1_10_8_7s r h5)
    (cut7_0_z_10s r 1 h11)
    (cut7_8_z_us r 1 0 h15)
    (cut7_1_z_8s r 1 h9)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)

theorem seed24786 (r : Model) : Yes (asgn r) (seeds 24786) :=
  moveClause r 24786 (sparseMask 0x25004b01a602c3084b088f08ef097909cd09d00a370c4d31853187318d31af31b331bf34d734d93725) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7064 r) rfl
  let h7 := neg h (eq7063 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_1_10_8s r h7)
    (cut0_7_10_us r 1 h13)
    (cut0_10_z_7s r 10 h12)
    (cut8_0_z_10p r 0 h19)
    (cut8_1_z_us r 0 8 h18)
    (cut8_7_z_us r 0 1 h17)
    (cut8_10_z_up r 0 7 h20)
    (cut1_0_8_10s r h6)
    (cut1_8_z_us r 8 0 h16)
    (cut1_7_8_us r 1 h10)
    (cut1_10_8_7s r h5)
    (cut7_0_z_10s r 1 h11)
    (cut7_8_z_us r 1 0 h15)
    (cut7_1_z_8s r 1 h9)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)

end ElevenFiveSAT
